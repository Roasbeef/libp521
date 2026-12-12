package musig2

import (
	"bytes"
	"io"
	"testing"
)

// partialWriter records the complete argument before reporting the
// count and error chosen by the caller.
type partialWriter struct {
	bytes.Buffer
	calls int
	count int
	err   error
}

func (w *partialWriter) Write(p []byte) (int, error) {
	w.calls++
	w.Buffer.Write(p)

	return w.count, w.err
}

// TestPartialEncode checks the single Write call modeled by WriteOnce.
// Include impossible io.Writer counts because the proof permits any int.
func TestPartialEncode(t *testing.T) {
	var p PartialSignature
	for i := range p.z {
		p.z[i] = byte(i)
	}
	want := p.z

	tests := []struct {
		name  string
		count int
		err   error
		want  error
	}{
		{"complete", 66, nil, nil},
		{"empty", 0, nil, io.ErrShortWrite},
		{"short", 65, nil, io.ErrShortWrite},
		{"negative", -1, nil, io.ErrShortWrite},
		{"excess", 67, nil, io.ErrShortWrite},
		{"short error", 65, io.ErrClosedPipe, io.ErrClosedPipe},
		{"full error", 66, io.ErrClosedPipe, io.ErrClosedPipe},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			w := &partialWriter{count: tc.count, err: tc.err}
			if err := p.Encode(w); err != tc.want {
				t.Fatalf("Encode returned %v, want %v", err, tc.want)
			}

			if w.calls != 1 || !bytes.Equal(w.Bytes(), want[:]) {
				t.Fatalf("got %d writes containing %x", w.calls, w.Bytes())
			}
			if p.z != want {
				t.Fatal("Encode changed the partial signature")
			}
		})
	}
}

// TestPartialDecode checks that an incomplete or noncanonical response
// leaves the previous value intact. A zero response is canonical.
func TestPartialDecode(t *testing.T) {
	var p PartialSignature
	p.z[65] = 7
	want := p.z

	for n := 0; n < len(p.z); n++ {
		expected := io.ErrUnexpectedEOF
		if n == 0 {
			expected = io.EOF
		}

		err := p.Decode(bytes.NewReader(bytes.Repeat([]byte{0x42}, n)))
		if err != expected || p.z != want {
			t.Fatalf("read %d bytes, got %v and %x", n, err, p.z)
		}
	}

	invalid := bytes.Repeat([]byte{0xff}, len(p.z))
	if err := p.Decode(bytes.NewReader(invalid)); err == nil || p.z != want {
		t.Fatalf("noncanonical response returned %v and %x", err, p.z)
	}

	var zero [66]byte
	stream := bytes.NewReader(append(zero[:], want[:]...))
	for _, z := range [][66]byte{zero, want} {
		if err := p.Decode(stream); err != nil || p.z != z {
			t.Fatalf("Decode returned %v and %x, want %x", err, p.z, z)
		}
	}
}
