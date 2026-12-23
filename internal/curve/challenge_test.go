package curve

import (
	"crypto/sha256"
	"encoding/binary"
	"testing"
)

func TestChallengeWidth(t *testing.T) {
	var pk, r [66]byte
	pk[65], r[65] = 1, 2
	msg := []byte("challenge")
	tag := sha256.Sum256([]byte("secp521r1-schnorr/challenge"))
	input := append(tag[:], tag[:]...)
	input = append(input, r[:]...)
	input = append(input, pk[:]...)
	buf := sha256.Sum256(append(input, msg...))
	var want [66]byte
	copy(want[34:], buf[:])
	if challenge(r, pk, msg).bytes() != want {
		t.Fatal("challenge must use all 32 bytes in big-endian order")
	}

	p := basePoint()
	for i := 0; i < 100; i++ {
		h := sha256.Sum256([]byte{byte(i)})
		switch i {
		case 0:
			h = [32]byte{}
		case 1:
			h = [32]byte{31: 1}
		case 2:
			h = [32]byte{0: 128}
		case 3:
			for j := range h {
				h[j] = 255
			}
		}
		e := decodeChallenge(h)
		for j := 0; j < 4; j++ {
			if e[j] != binary.BigEndian.Uint64(h[24-8*j:]) {
				t.Fatal("wrong limb order")
			}
		}
		for _, v := range e[4:] {
			if v != 0 {
				t.Fatal("challenge exceeds 256 bits")
			}
		}
		if !p.mul(e).equal(p.mulChallenge(e)) {
			t.Fatalf("short multiplication mismatch at %d", i)
		}
		p = p.add(basePoint())
	}
}

// BenchmarkChallengeVerify keeps the signing key, message and encoding
// fixed. The control runs the short challenge through the full point loop.
// Separate nonce domains keep the two signing equations independent.
func BenchmarkChallengeVerify(b *testing.B) {
	profile := ShakeProfile()
	msg := sha256.Sum256([]byte("libp521 verification benchmark"))
	d := profile.hashScalar("benchmark/key", msg[:])
	pk := signingKey(d)
	short, ok := NonceXOF(nil).Sign(d.bytes(), msg[:], [32]byte{})
	if !ok {
		b.Fatal("sign")
	}
	k := profile.hashScalar("benchmark/wide-nonce", msg[:])
	r := signingKey(k)
	// The wide control uses the earlier v6 framing and all 528 bits.
	wideChallenge := func(r [66]byte, m []byte) scalar {
		buf := profile.Expand(wideSize, "schnorr/challenge", r[:], pk[:], m)
		return reduceWide([wideSize]byte(buf))
	}
	e := wideChallenge(r, msg[:])
	wide := signature(r, k.add(e.mul(d)))

	control := func(sig [132]byte, m []byte, full bool) bool {
		p, ok := parsePacked(pk)
		if !ok {
			return false
		}
		r := [66]byte(sig[:66])
		z, ok := parseScalar([66]byte(sig[66:]))
		if !ok {
			return false
		}
		var c scalar
		if full {
			c = wideChallenge(r, m)
		} else {
			c = challenge(r, pk, m)
		}
		q := mulBase(z).add(p.mul(c).neg())
		got, finite := q.packed()
		return finite && got == r
	}
	for _, test := range []struct {
		name   string
		verify func([]byte) bool
	}{
		{"Wide", func(m []byte) bool { return control(wide, m, true) }},
		{"ShortFullLoop", func(m []byte) bool { return control(short, m, false) }},
		{"Short", func(m []byte) bool { return Verify(pk, m, short) }},
	} {
		b.Run(test.name, func(b *testing.B) {
			if !test.verify(msg[:]) || test.verify(msg[1:]) {
				b.Fatal("invalid verification control")
			}
			for b.Loop() {
				if !test.verify(msg[:]) {
					b.Fatal("verification failed")
				}
			}
		})
	}
}
