package curve

import (
	"encoding/hex"
	"os"
	"strings"
	"testing"
)

// TestLeanVectors checks each intermediate value emitted by lean/Vectors.lean.
func TestLeanVectors(t *testing.T) {
	buf, err := os.ReadFile("../../testdata/shake256.txt")
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(strings.TrimSpace(string(buf)), "\n")
	check := func(name string, b []byte, ok bool) {
		t.Helper()
		if !ok || len(lines) == 0 || lines[0] != name+" "+hex.EncodeToString(b) {
			t.Fatalf("%s: %x", name, b)
		}
		lines = lines[1:]
	}
	node := func(name string, n PrivateNode, ok bool) {
		key := n.key.bytes()
		check(name, append(key[:], n.chain[:]...), ok)
	}
	s := ShakeProfile()
	var seed [64]byte
	for i := range seed {
		seed[i] = byte(i)
	}
	master, ok := s.Master(seed[:])
	node("master", master, ok)
	hard, ok := s.PrivateChild(master, hardened+7)
	node("hardened", hard, ok)
	normal, ok := s.PrivateChild(hard, 42)
	node("normal", normal, ok)
	pub, ok := s.PublicChild(hard.Public(), 42)
	pk, valid := pub.key.compressed()
	check("normalPub", pk[:], ok && valid && pub.chain == normal.chain)
	msg := []byte("libp521")
	a, b := scalar{3}, scalar{5}
	_, x := evenKey(a)
	check("public", x[:], true)
	sig, ok := s.Sign(a.bytes(), msg, [32]byte{31: 4})
	check("signature", sig[:], ok)
	pa, _ := basePoint().mul(a).compressed()
	pb, _ := basePoint().mul(b).compressed()
	g, ok := s.Group([][67]byte{pa, pb}, msg)
	check("aggregate", g.pk[:], ok)
	ra, fa, ok := g.Start(0, a.bytes(), [32]byte{31: 6})
	check("nonceA", append(ra.First[:], ra.Second[:]...), ok)
	rb, fb, ok := g.Start(1, b.bytes(), [32]byte{31: 7})
	check("nonceB", append(rb.First[:], rb.Second[:]...), ok)
	nonces := []PublicNonce{ra, rb}
	za, ok := fa(nonces)
	check("shareA", za[:], ok)
	zb, ok := fb(nonces)
	check("shareB", zb[:], ok)
	sig, ok = g.Combine(nonces, [][66]byte{za, zb})
	check("combined", sig[:], ok && s.Verify(g.pk, msg, sig))
	if len(lines) != 0 {
		t.Fatal("unconsumed vectors")
	}
}
