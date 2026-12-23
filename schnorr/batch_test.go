package schnorr

import (
	"bytes"
	"encoding/hex"
	"io"
	"os"
	"strconv"
	"strings"
	"testing"

	"github.com/roasbeef/libp521"
)

func signedItem(t testing.TB, id byte, msg []byte) BatchItem {
	t.Helper()

	d := [66]byte{65: id}
	priv, pub := p521.PrivKeyFromBytes(d[:])
	sig, err := Sign(priv, msg)
	if err != nil {
		t.Fatal(err)
	}

	return BatchItem{PubKey: pub, Message: msg, Signature: sig}
}

func checkBatch(t *testing.T, items []BatchItem, r io.Reader, want bool) {
	t.Helper()

	ok, err := BatchVerify(items, r)
	if err != nil || ok != want {
		t.Fatalf("BatchVerify = %v, %v, want %v, nil", ok, err, want)
	}
}

// TestBatchLeanVectors mixes a single signer with the final MuSig2 output.
func TestBatchLeanVectors(t *testing.T) {
	data, err := os.ReadFile("../testdata/waystone/signing.txt")
	if err != nil {
		t.Fatal(err)
	}

	values := make(map[string][]byte)
	for _, line := range strings.Split(strings.TrimSpace(string(data)), "\n") {
		name, value, _ := strings.Cut(line, " ")
		values[name], err = hex.DecodeString(value)
		if err != nil {
			t.Fatal(err)
		}
	}

	var items []BatchItem
	for _, pair := range [][2]string{{"public", "signature"}, {"aggregate", "combined"}} {
		pub, err := ParsePubKey(values[pair[0]])
		if err != nil {
			t.Fatal(err)
		}
		sig, err := ParseSignature(values[pair[1]])
		if err != nil {
			t.Fatal(err)
		}

		items = append(items, BatchItem{pub, []byte("libp521"), sig})
	}

	draw := [66]byte{0: 1, 65: 2}
	checkBatch(t, items, bytes.NewReader(draw[:]), true)
	checkBatch(t, items, nil, true)
	for i := range items {
		items[i].Message[0] ^= 1
		checkBatch(t, items, nil, false)
		checkBatch(t, items, bytes.NewReader(draw[:]), false)
		items[i].Message[0] ^= 1
	}
}

func TestBatchValidation(t *testing.T) {
	a := signedItem(t, 3, nil)
	b := signedItem(t, 5, []byte("second"))
	items := []BatchItem{a, b}

	checkBatch(t, nil, nil, false)
	checkBatch(t, items[:1], nil, true)
	checkBatch(t, []BatchItem{{}}, nil, false)

	// An empty reader would return EOF if validation got as far as sampling.
	bad := *a.Signature
	bad.data[66] = 2
	for _, item := range []BatchItem{
		{Signature: a.Signature},
		{PubKey: a.PubKey},
		{PubKey: &p521.PublicKey{}, Signature: a.Signature},
		{PubKey: a.PubKey, Signature: &bad},
	} {
		checkBatch(t, []BatchItem{a, b, item}, bytes.NewReader(nil), false)
	}

	checkBatch(t, items, nil, true)
	for _, r := range []io.Reader{
		bytes.NewReader(make([]byte, 66)),
		bytes.NewReader(bytes.Repeat([]byte{255}, 66)),
	} {
		if ok, err := BatchVerify(items, r); ok || err == nil {
			t.Fatalf("invalid source returned %v, %v", ok, err)
		}
	}

	short := bytes.NewReader(bytes.Repeat([]byte{3}, 131))
	ok, err := BatchVerify(append(items, a), short)
	if ok || err != io.ErrUnexpectedEOF {
		t.Fatalf("short second draw returned %v, %v", ok, err)
	}

	draw := [66]byte{0: 254, 65: 2}
	checkBatch(t, items, bytes.NewReader(draw[:]), true)
	checkBatch(t, items, changingReader{b.Message}, true)
	checkBatch(t, items, bytes.NewReader(draw[:]), false)
}

// TestBatchReadFailure checks the bytes consumed before a later
// draw fails. An invalid coefficient must leave the next draw unread.
func TestBatchReadFailure(t *testing.T) {
	items := make([]BatchItem, 4)
	for i := range items {
		items[i] = signedItem(t, byte(i+1), nil)
	}
	first := [66]byte{65: 1}

	for _, n := range []int{0, 1, 65} {
		buf := append(first[:], make([]byte, n)...)
		r := bytes.NewReader(buf)
		want := io.ErrUnexpectedEOF
		if n == 0 {
			want = io.EOF
		}

		ok, err := BatchVerify(items, r)
		if ok || err != want || r.Len() != 0 {
			t.Fatalf("read %d bytes, got %v, %v, %d unread",
				n, ok, err, r.Len())
		}
	}

	// Masking the second draw removes every set bit.
	buf := [3 * 66]byte{65: 1, 66: 0xfe, 197: 3}
	r := bytes.NewReader(buf[:])
	ok, err := BatchVerify(items, r)
	if ok || err == nil || r.Len() != 66 {
		t.Fatalf("rejected draw returned %v, %v, %d unread",
			ok, err, r.Len())
	}
}

type changingReader struct{ msg []byte }

func (r changingReader) Read(p []byte) (int, error) {
	r.msg[0] ^= 1
	clear(p)
	p[len(p)-1] = 2
	return len(p), nil
}

// TestBatchSingleFailure keeps the public key and nonce fixed so that
// every row parses. Only the response in the selected slot changes.
func TestBatchSingleFailure(t *testing.T) {
	item := signedItem(t, 3, []byte("libp521"))
	bad := *item.Signature
	bad.data[len(bad.data)-1] ^= 1

	items := []BatchItem{item, item, item, item}
	draws := [3 * 66]byte{65: 1, 66: 0xfe, 131: 2, 132: 1, 197: 3}
	checkBatch(t, items, bytes.NewReader(draws[:]), true)

	for i := range items {
		items[i].Signature = &bad
		checkBatch(t, items[i:i+1], nil, false)

		// A parse failure would reject before reading any coefficients.
		r := bytes.NewReader(draws[:])
		checkBatch(t, items, r, false)
		if r.Len() != 0 {
			t.Fatalf("slot %d left %d coefficient bytes unread", i, r.Len())
		}

		items[i] = item
	}
}

// TestBatchCancellation shows why a fixed all-ones stream is unsafe.
func TestBatchCancellation(t *testing.T) {
	item := signedItem(t, 3, []byte("libp521"))
	plus, minus := *item.Signature, *item.Signature
	const last = len(plus.data) - 1
	if plus.data[last] == 255 || minus.data[last] == 0 {
		t.Fatal("fixture requires a carry or borrow")
	}
	plus.data[last]++
	minus.data[last]--

	items := []BatchItem{item, item}
	items[0].Signature, items[1].Signature = &plus, &minus
	checkBatch(t, items, nil, false)
	for _, row := range items {
		checkBatch(t, []BatchItem{row}, nil, false)
	}

	draw := [66]byte{65: 1}
	checkBatch(t, items, bytes.NewReader(draw[:]), true)
	draw[65] = 2
	checkBatch(t, items, bytes.NewReader(draw[:]), false)

	// All 128 encodings of one must cancel. Setting bit 520
	// changes the coefficient even though the low byte stays one.
	draw[65] = 1
	for high := range 128 {
		draw[0] = byte(high << 1)
		checkBatch(t, items, bytes.NewReader(draw[:]), true)
	}
	draw[0] = 1
	checkBatch(t, items, bytes.NewReader(draw[:]), false)
}

func BenchmarkBatch(b *testing.B) {
	for _, n := range []int{2, 8, 32, 128} {
		items := make([]BatchItem, n)
		for i := range items {
			items[i] = signedItem(b, byte(i+1), []byte{byte(i)})
		}

		// Use full-width deterministic inputs only for benchmarking.
		draws := make([]byte, 66*(n-1))
		for i := range draws {
			draws[i] = byte(i*73 + 17)
		}

		size := strconv.Itoa(n)
		b.Run("weighted/"+size, func(b *testing.B) {
			var r bytes.Reader
			for b.Loop() {
				r.Reset(draws)
				if ok, err := BatchVerify(items, &r); !ok || err != nil {
					b.Fatalf("batch returned %v, %v", ok, err)
				}
			}
		})
		b.Run("individual/"+size, func(b *testing.B) {
			for b.Loop() {
				for _, item := range items {
					if !item.Signature.Verify(item.Message, item.PubKey) {
						b.Fatal("verification failed")
					}
				}
			}
		})
	}
}
