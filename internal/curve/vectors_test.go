package curve

import (
	"encoding/hex"
	"os"
	"strings"
	"testing"
)

// TestLeanVectors checks the signing records emitted by lean/WaystoneVectors.lean.
func TestLeanVectors(t *testing.T) {
	buf, err := os.ReadFile("../../testdata/waystone/expanded.txt")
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
	// The bip32 package checks the four derivation records.
	if len(lines) != 12 {
		t.Fatalf("unexpected vector count: %d", len(lines))
	}
	lines = lines[4:]
	s := ShakeProfile()
	msg := []byte("libp521")
	a, b := scalar{3}, scalar{5}
	x := signingKey(a)
	check("public", x[:], true)
	sig, ok := NonceXOF(nil).Sign(a.bytes(), msg, [32]byte{31: 4})
	check("signature", sig[:], ok)
	pa, _ := basePoint().mul(a).packed()
	pb, _ := basePoint().mul(b).packed()
	g, ok := s.Group([][66]byte{pa, pb}, msg)
	check("aggregate", g.pk[:], ok)
	ra, fa, ok := g.Start(0, a.bytes(), [32]byte{31: 6}, false)
	check("nonceA", append(ra.First[:], ra.Second[:]...), ok)
	rb, fb, ok := g.Start(1, b.bytes(), [32]byte{31: 7}, false)
	check("nonceB", append(rb.First[:], rb.Second[:]...), ok)
	nonces := []PublicNonce{ra, rb}
	za, ok := fa(nonces, g.message)
	check("shareA", za[:], ok)
	zb, ok := fb(nonces, g.message)
	check("shareB", zb[:], ok)
	sig, ok = g.Combine(nonces, [][66]byte{za, zb})
	check("combined", sig[:], ok && Verify(g.pk, msg, sig))
	if len(lines) != 0 {
		t.Fatal("unconsumed vectors")
	}
}
