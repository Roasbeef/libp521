package p521

import (
	"bytes"
	"testing"
)

func TestTranscript(t *testing.T) {
	s := shakeProfile()
	a := s.derive(32, "ab", []byte("c"))
	for _, candidate := range [][]byte{
		s.derive(32, "a", []byte("bc")),
		s.derive(32, "ab", nil, []byte("c")),
		s.derive(64, "ab", []byte("c"))[:32],
		(profile{"other", s.expand}).derive(32, "ab", []byte("c")),
	} {
		if bytes.Equal(a, candidate) {
			t.Fatal("ambiguous transcript")
		}
	}
	var buf [98]byte
	n := order().bytes()
	copy(buf[32:], n[:])
	if reduceWide(buf) != (scalar{}) {
		t.Fatal("order reduction")
	}
	buf[97]++
	if reduceWide(buf) != (scalar{1}) {
		t.Fatal("order plus one")
	}
}

func TestSchnorr(t *testing.T) {
	s := shakeProfile()
	for _, d := range []scalar{{1}, {3}, {1, 8: 257}} {
		_, pk := evenKey(d)
		msg := []byte("test")
		sig, ok := s.sign(d.bytes(), msg, [32]byte{1})
		if !ok || !s.verify(pk, msg, sig) || s.verify(pk, nil, sig) {
			t.Fatal("sign or verify")
		}
		for _, i := range []int{0, 32, 65, 66, 131} {
			changed := sig
			changed[i] ^= 1
			if s.verify(pk, msg, changed) {
				t.Fatalf("changed byte %d", i)
			}
		}
		if s.verify(pk, msg, signature(prime().bytes(), d)) || s.verify(pk, msg, signature([66]byte(sig[:66]), order())) {
			t.Fatal("noncanonical signature")
		}
	}
	for _, bad := range [][66]byte{{}, order().bytes(), prime().bytes()} {
		if _, ok := s.sign(bad, nil, [32]byte{}); ok {
			t.Fatal("bad secret")
		}
	}
}

func TestHD(t *testing.T) {
	s := shakeProfile()
	if _, ok := s.master(make([]byte, 31)); ok {
		t.Fatal("short seed")
	}
	n, ok := s.master(make([]byte, 64))
	if !ok {
		t.Fatal("master")
	}
	if _, ok := s.publicChild(n.public(), hardened); ok {
		t.Fatal("hardened xpub")
	}
	n, ok = s.privateChild(n, hardened+7)
	if !ok {
		t.Fatal("hardened")
	}
	pub := n.public()
	for _, i := range []uint32{0, 1, hardened - 1} {
		d, a := s.privateChild(n, i)
		p, b := s.publicChild(pub, i)
		if !a || !b || d.chain != p.chain || !p.key.equal(d.public().key) {
			t.Fatalf("child %d", i)
		}
		n, pub = d, p
	}
}

func TestMuSig(t *testing.T) {
	s := shakeProfile()
	for _, count := range []int{2, 3} {
		keys := make([][67]byte, count)
		for i := range keys {
			keys[i], _ = basePoint().mul(scalar{uint64(i + 1)}).compressed()
		}
		if _, ok := s.group([][67]byte{keys[0], keys[0]}, nil); ok {
			t.Fatal("duplicate keys")
		}
		g, ok := s.group(keys, []byte("test"))
		if !ok {
			t.Fatal("roster")
		}
		nonces := make([]publicNonce, count)
		finish := make([]func([]publicNonce) ([66]byte, bool), count)
		shares := make([][66]byte, count)
		for i := range keys {
			nonces[i], finish[i], ok = g.start(i, scalar{uint64(i + 1)}.bytes(), [32]byte{byte(i + 1)})
			if !ok {
				t.Fatal("nonce")
			}
		}
		for i := range keys {
			shares[i], ok = finish[i](nonces)
			if !ok {
				t.Fatal("partial")
			}
			if _, ok := finish[i](nonces); ok {
				t.Fatal("nonce reused")
			}
		}
		sig, ok := g.combine(nonces, shares)
		if !ok || !s.verify(g.pk, g.message, sig) {
			t.Fatal("aggregate")
		}
		shares[0][65] ^= 1
		if _, ok := g.combine(nonces, shares); ok {
			t.Fatal("invalid share")
		}
		replacement, once, ok := g.start(0, scalar{1}.bytes(), [32]byte{9})
		if !ok {
			t.Fatal("replacement")
		}
		if _, ok := once(nonces); ok {
			t.Fatal("accepted replaced nonce")
		}
		nonces[0] = replacement
		if _, ok := once(nonces); ok {
			t.Fatal("reused after abort")
		}
	}
}
