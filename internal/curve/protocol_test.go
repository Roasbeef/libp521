package curve

import (
	"bytes"
	"testing"
)

func TestTranscript(t *testing.T) {
	s := ShakeProfile()
	a := s.Expand(32, "ab", []byte("c"))
	for _, candidate := range [][]byte{
		s.Expand(32, "a", []byte("bc")),
		s.Expand(32, "ab", nil, []byte("c")),
		s.Expand(64, "ab", []byte("c"))[:32],
		(Profile{"other", s.expand}).Expand(32, "ab", []byte("c")),
	} {
		if bytes.Equal(a, candidate) {
			t.Fatal("ambiguous transcript")
		}
	}
	var buf [66]byte
	n := order().bytes()
	copy(buf[:], n[:])
	if reduceWide(buf) != (scalar{}) {
		t.Fatal("order reduction")
	}
	buf[65]++
	if reduceWide(buf) != (scalar{1}) {
		t.Fatal("order plus one")
	}
}

// TestMaskedScalar checks every discarded prefix at the subtraction
// boundary and at both ends of the 521-bit range.
func TestMaskedScalar(t *testing.T) {
	n := order().bytes()
	before, after := n, n
	before[65]--
	after[65]++
	for _, low := range [][66]byte{
		{}, {65: 1}, {0: 1}, before, n, after, prime().bytes(),
	} {
		want := reduceBits(low)
		for high := 0; high < 128; high++ {
			draw := low
			draw[0] |= byte(high << 1)
			if got := maskedScalar(draw); got != want {
				t.Fatalf("maskedScalar(%x) = %x, want %x", draw, got, want)
			}
			if got := MaskedScalar(draw); got != want.bytes() || !ValidScalar(got) {
				t.Fatalf("noncanonical or incorrect scalar for %x", draw)
			}
		}
	}
}

// TestMaskedNonceZero keeps all auxiliary bytes in the XOR but drops
// seven bits of the nonce draw. A zero nonce aborts without another draw.
func TestMaskedNonceZero(t *testing.T) {
	secret := scalar{3}.bytes()
	masked := secret
	masked[0] ^= 0xfe
	calls := 0
	s := NonceXOF(func(tag string, parts ...[]byte) [66]byte {
		calls++
		if calls > 2 {
			t.Fatalf("unexpected expansion %d", calls)
		}
		if calls == 1 {
			aux := [66]byte{0xfe}
			return aux
		}
		if tag != "nonce" || !bytes.Equal(parts[0], masked[:]) {
			t.Fatal("auxiliary XOR lost the high bits")
		}
		return [66]byte{0xfe}
	})
	if _, ok := s.Sign(secret, nil, [32]byte{}); ok || calls != 2 {
		t.Fatal("zero nonce must abort signing after the first draw")
	}
}

func TestSchnorr(t *testing.T) {
	var s NonceXOF
	for _, d := range []scalar{{1}, {3}, {1, 8: 257}} {
		pk := signingKey(d)
		msg := []byte("test")
		sig, ok := s.Sign(d.bytes(), msg, [32]byte{1})
		if !ok || !Verify(pk, msg, sig) || Verify(pk, nil, sig) {
			t.Fatal("sign or verify")
		}
		for _, i := range []int{0, 32, 65, 66, 131} {
			changed := sig
			changed[i] ^= 1
			if Verify(pk, msg, changed) {
				t.Fatalf("changed byte %d", i)
			}
		}
		if Verify(pk, msg, signature(prime().bytes(), d)) || Verify(pk, msg, signature([66]byte(sig[:66]), order())) {
			t.Fatal("noncanonical signature")
		}
	}
	for _, bad := range [][66]byte{{}, order().bytes(), prime().bytes()} {
		if _, ok := s.Sign(bad, nil, [32]byte{}); ok {
			t.Fatal("bad secret")
		}
	}
}

func TestMuSig(t *testing.T) {
	s := ShakeProfile()
	for _, count := range []int{2, 3} {
		keys := make([][66]byte, count)
		for i := range keys {
			keys[i], _ = basePoint().mul(scalar{uint64(i + 1)}).packed()
		}
		if _, ok := s.Group([][66]byte{keys[0], keys[0]}, nil); ok {
			t.Fatal("duplicate keys")
		}
		g, ok := s.Group(keys, []byte("test"))
		if !ok {
			t.Fatal("roster")
		}
		nonces := make([]PublicNonce, count)
		finish := make([]func([]PublicNonce, []byte) ([66]byte, bool), count)
		shares := make([][66]byte, count)
		for i := range keys {
			nonces[i], finish[i], ok = g.Start(i, scalar{uint64(i + 1)}.bytes(), [32]byte{byte(i + 1)}, false)
			if !ok {
				t.Fatal("nonce")
			}
		}
		for i := range keys {
			shares[i], ok = finish[i](nonces, g.message)
			if !ok {
				t.Fatal("partial")
			}
			if _, ok := finish[i](nonces, g.message); ok {
				t.Fatal("nonce reused")
			}
		}
		sig, ok := g.Combine(nonces, shares)
		if !ok || !Verify(g.pk, g.message, sig) {
			t.Fatal("aggregate")
		}
		shares[0][65] ^= 1
		if _, ok := g.Combine(nonces, shares); ok {
			t.Fatal("invalid share")
		}
		replacement, once, ok := g.Start(0, scalar{1}.bytes(), [32]byte{9}, false)
		if !ok {
			t.Fatal("replacement")
		}
		if _, ok := once(nonces, g.message); ok {
			t.Fatal("accepted replaced nonce")
		}
		nonces[0] = replacement
		if _, ok := once(nonces, g.message); ok {
			t.Fatal("reused after abort")
		}
	}
}

// TestNonceMessagePresence isolates the two NonceGen domains using the
// same test input. A known empty message still has a framed field.
func TestNonceMessagePresence(t *testing.T) {
	secret := scalar{3}.bytes()
	a, _ := PublicKey(secret)
	b, _ := PublicKey(scalar{5}.bytes())
	g, ok := ShakeProfile().Group([][66]byte{EncodePoint(a), EncodePoint(b)}, nil)
	if !ok {
		t.Fatal("roster")
	}

	fresh := [32]byte{1}
	empty, _, ok := g.Start(0, secret, fresh, false)
	if !ok {
		t.Fatal("empty message")
	}
	early, _, ok := g.Start(0, secret, fresh, true)
	if !ok || early.First == empty.First || early.Second == empty.Second {
		t.Fatal("missing message must have a separate nonce domain")
	}
}

// TestAggregateParity computes the first weight independently of Group.
// Its sign must stay unchanged even when the aggregate point is odd.
func TestAggregateParity(t *testing.T) {
	s := ShakeProfile()
	seen := [2]bool{}
	for i := uint64(2); i <= 32 && !(seen[0] && seen[1]); i++ {
		a, b := signingKey(scalar{1}), signingKey(scalar{i})
		l := s.Expand(64, "musig/list", append(a[:], b[:]...))
		w := s.hashScalar("musig/weight", l, a[:])
		want := signingKey(w.add(scalar{i}))
		g, ok := s.Group([][66]byte{a, b}, nil)
		if !ok || g.Key() != want || g.weights[0] != w || g.weights[1] != (scalar{1}) {
			t.Fatal("aggregate key or weight changed sign")
		}
		seen[(want[0]>>1)&1] = true
	}
	if !seen[0] || !seen[1] {
		t.Fatal("missing aggregate parity")
	}
}

// TestNonceRange checks that discarded bits do not change acceptance.
// A candidate above the order would give a different answer if reduced.
func TestNonceRange(t *testing.T) {
	n := order().bytes()
	before, after := n, n
	before[65]--
	after[65]++
	for _, test := range []struct {
		low   [66]byte
		valid bool
	}{
		{[66]byte{}, false}, {scalar{1}.bytes(), true}, {before, true},
		{n, false}, {after, false}, {prime().bytes(), false},
	} {
		for high := range 128 {
			draw := test.low
			draw[0] |= byte(high << 1)
			calls := 0
			expand := NonceXOF(func(tag string, _ ...[]byte) [66]byte {
				calls++
				if tag == "aux" {
					return [66]byte{}
				}
				return draw
			})
			k, ok := expand.nonce(scalar{3}.bytes(), [66]byte{8}, [32]byte{}, nil, nil)
			if calls != 2 || ok != test.valid || (ok && k.bytes() != test.low) {
				t.Fatalf("unexpected nonce for draw %x", draw)
			}
		}
	}
}
