package bip32

import "testing"

// BenchmarkHD measures a complete derivation from the same starting
// seed. Each child starts at the master so the depth stays fixed.
func BenchmarkHD(b *testing.B) {
	var seed [64]byte
	for i := range seed {
		seed[i] = byte(i)
	}
	root, err := NewMaster(seed[:])
	if err != nil {
		b.Fatal(err)
	}

	b.Run("Master", func(b *testing.B) {
		for b.Loop() {
			if _, err := NewMaster(seed[:]); err != nil {
				b.Fatal(err)
			}
		}
	})

	for _, test := range []struct {
		name  string
		index uint32
	}{
		{"Hardened", HardenedKeyStart + 7},
		{"Normal", 42},
	} {
		b.Run(test.name, func(b *testing.B) {
			for b.Loop() {
				if _, err := root.Derive(test.index); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
