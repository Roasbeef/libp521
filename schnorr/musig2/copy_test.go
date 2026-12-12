package musig2

import (
	"testing"

	p521 "github.com/roasbeef/libp521"
)

// BenchmarkNewContext includes roster copying, sorting and aggregation.
func BenchmarkNewContext(b *testing.B) {
	var key *p521.PrivateKey
	var pubs []*p521.PublicKey
	for i := byte(1); i <= 3; i++ {
		var enc [66]byte
		enc[65] = i

		k, err := p521.ParsePrivateKey(enc[:])
		if err != nil {
			b.Fatal(err)
		}

		key = k
		pubs = append(pubs, k.PubKey())
	}

	opt := WithKnownSigners(pubs)
	b.ReportAllocs()
	for b.Loop() {
		if _, err := NewContext(key, true, opt); err != nil {
			b.Fatal(err)
		}
	}
}

// BenchmarkCombineSigIntermediate isolates the first peer's response.
// With three signers the next response triggers group verification.
func BenchmarkCombineSigIntermediate(b *testing.B) {
	s := &Session{&round{
		index:  1,
		shares: make([][66]byte, 3),
	}}

	var p PartialSignature
	p.z[65] = 7

	b.ReportAllocs()
	for b.Loop() {
		s.numShares = 1
		if ok, err := s.CombineSig(&p); ok || err != nil {
			b.Fatalf("unexpected result (%v, %v)", ok, err)
		}
	}

	if s.shares[0] != p.z {
		b.Fatal("first peer response missing")
	}
}
