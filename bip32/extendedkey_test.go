package bip32

import (
	"bytes"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"os"
	"strings"
	"testing"

	"github.com/roasbeef/libp521/internal/curve"
)

func check(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

// TestHD follows the same path with a private node and its neutered copy.
func TestHD(t *testing.T) {
	for _, size := range []int{0, 31, 65} {
		if _, err := NewMaster(make([]byte, size)); err == nil {
			t.Fatalf("accepted seed length %d", size)
		}
	}

	for _, size := range []int{32, 64} {
		n, err := NewMaster(make([]byte, size))
		check(t, err)
		pub, err := n.Neuter()
		check(t, err)
		if _, err := pub.Derive(HardenedKeyStart); err == nil {
			t.Fatal("hardened public child")
		}

		n, err = n.Derive(HardenedKeyStart + 7)
		check(t, err)
		pub, err = n.Neuter()
		check(t, err)
		for _, i := range []uint32{0, 1, HardenedKeyStart - 1} {
			n, err = n.Derive(i)
			check(t, err)
			pub, err = pub.Derive(i)
			check(t, err)
			want, err := n.Neuter()
			check(t, err)
			if *pub != *want || pub.IsPrivate() {
				t.Fatalf("child %d", i)
			}
		}

		if _, err := n.Derive(^uint32(0)); err != nil {
			t.Fatal(err)
		}
	}
}

// TestLeanVectors checks the four HD records in the original shared file.
func TestLeanVectors(t *testing.T) {
	data, err := os.ReadFile("../testdata/masked521/shake256.txt")
	check(t, err)
	lines := strings.Split(strings.TrimSpace(string(data)), "\n")
	if len(lines) != 12 {
		t.Fatalf("unexpected vector count: %d", len(lines))
	}

	var seed [64]byte
	for i := range seed {
		seed[i] = byte(i)
	}
	root, err := NewMaster(seed[:])
	check(t, err)
	hard, err := root.Derive(HardenedKeyStart + 7)
	check(t, err)
	normal, err := hard.Derive(42)
	check(t, err)

	for i, node := range []*ExtendedKey{root, hard, normal} {
		name := []string{"master", "hardened", "normal"}[i]
		key, err := node.ECPrivKey()
		check(t, err)
		b := append(key.Serialize(), node.chain[:]...)
		if lines[i] != name+" "+hex.EncodeToString(b) {
			t.Fatal(name)
		}
	}

	parent, err := hard.Neuter()
	check(t, err)
	pub, err := parent.Derive(42)
	check(t, err)
	packed := curve.Pack(pub.key)
	if lines[3] != "normalPub "+hex.EncodeToString(packed[:]) ||
		pub.chain != normal.chain {
		t.Fatal("normal public child")
	}
}

// TestHDTranscript independently frames the four derivations and writes
// the proposal's provisional envelope. No wallet export API is implied.
func TestHDTranscript(t *testing.T) {
	want, err := os.ReadFile("../testdata/masked521/hd.txt")
	check(t, err)

	var got bytes.Buffer
	record := func(name string, b []byte) {
		got.WriteString(name + " " + hex.EncodeToString(b) + "\n")
	}
	frame := func(dst, b []byte) []byte {
		dst = binary.BigEndian.AppendUint64(dst, uint64(len(b)))
		return append(dst, b...)
	}

	var seed [64]byte
	for i := range seed {
		seed[i] = byte(i)
	}

	var node, watch *ExtendedKey
	var parent [4]byte
	for depth, index := range []uint32{0, HardenedKeyStart + 7, 42, 17} {
		var tag string
		var fields [][]byte
		i := binary.BigEndian.AppendUint32(nil, index)
		switch depth {
		case 0:
			tag = "hd/master"
			fields = [][]byte{seed[:]}
			node, err = NewMaster(seed[:])

		case 1:
			tag = "hd/hardened"
			fields = [][]byte{node.chain[:], node.key[1:], i}
			node, err = node.Derive(index)

		case 2, 3:
			// Keep the watch-only branch independent after m/7'.
			// In particular, derive 17 from the public result of 42.
			if depth == 2 {
				watch, err = node.Neuter()
				check(t, err)
			}

			tag = "hd/normal"
			packed := curve.Pack(watch.key)
			fields = [][]byte{watch.chain[:], packed[:], i}
			watch, err = watch.Derive(index)
			check(t, err)
			node, err = node.Derive(index)
		}
		check(t, err)

		input := frame(nil, []byte("libp521/v6"))
		input = frame(input, []byte("SHAKE256"))
		input = frame(input, []byte(tag))
		input = binary.BigEndian.AppendUint64(input, 130)
		for _, field := range fields {
			input = frame(input, field)
		}

		stream := sha3.SumSHAKE256(input, 130)
		tweak, chain := split(curve.ShakeProfile(), tag, fields...)
		if chain != node.chain || !bytes.Equal(chain[:], stream[66:]) {
			t.Fatal("wrong chain code")
		}

		pub, err := node.Neuter()
		check(t, err)
		packed := curve.Pack(pub.key)
		if watch != nil && (watch.key != pub.key || watch.chain != pub.chain) {
			t.Fatalf("watch-only derivation differs at depth %d", depth)
		}

		id := curve.ShakeProfile().Expand(32, "hd/id", packed[:])
		record(tag+".input", input)
		record(tag+".stream", stream)
		record(tag+".scalar", tweak[:])
		record(tag+".id", id)

		for kind, key := range []*ExtendedKey{node, pub} {
			var out [146]byte
			copy(out[:4], "P521")
			out[4], out[5] = 6, 1
			out[6], out[7] = byte(kind), byte(depth)
			copy(out[8:12], parent[:])
			copy(out[12:16], i)
			copy(out[16:80], key.chain[:])
			if kind == 0 {
				copy(out[80:], key.key[1:])
			} else {
				copy(out[80:], packed[:])
			}
			record(tag+[]string{".private", ".public"}[kind], out[:])
		}
		copy(parent[:], id[:4])
	}

	if !bytes.Equal(got.Bytes(), want) {
		t.Fatal("HD transcript differs from Lean")
	}
}
