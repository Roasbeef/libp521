package musig2

import (
	"errors"
	"io"
	"slices"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/internal/curve"
	"github.com/roasbeef/libp521/schnorr"
)

// PubNonceSize accounts for two packed points.
const PubNonceSize = 132

// PartialSignature carries one canonical response scalar.
type PartialSignature struct {
	z [66]byte
}

// Encode writes a fixed-width response.
func (p *PartialSignature) Encode(w io.Writer) error {
	n, err := w.Write(p.z[:])
	if err == nil && n != len(p.z) {
		return io.ErrShortWrite
	}

	return err
}

// Decode reads exactly one response and checks its range.
func (p *PartialSignature) Decode(r io.Reader) error {
	var z [66]byte
	if _, err := io.ReadFull(r, z[:]); err != nil {
		return err
	}
	if !curve.ValidScalar(z) {
		return errors.New("noncanonical response")
	}

	p.z = z
	return nil
}

type sessionOptions struct {
	msg  *[32]byte
	r    io.Reader
	pair *Nonces
}

// SessionOption configures a single nonce pair.
type SessionOption func(*sessionOptions)

// Nonces is an opaque reservation for a single session. Copies share the
// reservation. Discard it after an abort. Never regenerate it from a seed.
type Nonces struct {
	pair *curve.Reservation
}

// GenNonces reserves two nonces before the roster or message is known.
// Supply a cryptographic reader with 32 fresh unpredictable bytes per call.
func GenNonces(key *p521.PrivateKey, rand io.Reader) (*Nonces, error) {
	if key == nil || rand == nil {
		return nil, errors.New("signing key and nonce reader required")
	}

	var fresh [32]byte
	if _, err := io.ReadFull(rand, fresh[:]); err != nil {
		return nil, err
	}

	d := [66]byte(key.Serialize())
	pair, ok := curve.ShakeProfile().Reserve(d, fresh)
	if !ok {
		return nil, errors.New("nonce generation failed")
	}

	return &Nonces{pair: pair}, nil
}

// PublicNonce returns the pair that can be sent before NewContext.
func (n *Nonces) PublicNonce() [PubNonceSize]byte {
	pair := n.pair.Public()
	var buf [PubNonceSize]byte
	copy(buf[:66], pair.First[:])
	copy(buf[66:], pair.Second[:])
	return buf
}

// WithPreGeneratedNonce transfers a reservation to a single session.
// Supply this option instead of WithNonceReader.
func WithPreGeneratedNonce(pair *Nonces) SessionOption {
	return func(o *sessionOptions) {
		if pair == nil || o.pair != nil {
			o.pair = &Nonces{}
			return
		}
		o.pair = pair
	}
}

// WithMessage fixes the signing message. Only newly generated pairs
// include it in nonce derivation. Omit it to
// exchange public nonces before the signing message is known.
func WithMessage(msg [32]byte) SessionOption {
	return func(o *sessionOptions) { o.msg = &msg }
}

// WithNonceReader supplies a cryptographic random stream. Each session
// requires 32 fresh unpredictable bytes, even for a repeated message.
func WithNonceReader(r io.Reader) SessionOption {
	return func(o *sessionOptions) { o.r = r }
}

// Session coordinates one signing attempt. Copies share the entire round.
// Callers must serialize access to session methods.
type Session struct {
	*round
}

type round struct {
	group     curve.SigningGroup
	index     int
	finish    func([]curve.PublicNonce, []byte) ([66]byte, bool)
	nonces    []curve.PublicNonce
	shares    [][66]byte
	numNonces int
	numShares int
	final     *schnorr.Signature
}

// NewSession takes either a nonce reader or a reserved pair. Without WithMessage, the first
// Sign attempt fixes the message. The local nonce already occupies its
// roster slot when the session is returned.
func (c *Context) NewSession(opts ...SessionOption) (*Session, error) {
	var o sessionOptions
	for _, opt := range opts {
		opt(&o)
	}
	if o.pair == nil && o.r == nil {
		return nil, errors.New("nonce reader required")
	}

	g := c.group
	if o.msg != nil {
		g = g.Bind(o.msg[:])
	}

	d := [66]byte(c.key.Serialize())
	var own curve.PublicNonce
	var finish func([]curve.PublicNonce, []byte) ([66]byte, bool)
	var ok bool
	if o.pair != nil {
		if o.r != nil {
			return nil, errors.New("multiple nonce sources")
		}
		own, finish, ok = o.pair.pair.Claim(g, c.index, d, o.msg == nil)
	} else {
		var fresh [32]byte
		if _, err := io.ReadFull(o.r, fresh[:]); err != nil {
			return nil, err
		}
		own, finish, ok = g.Start(c.index, d, fresh, o.msg == nil)
	}
	if !ok {
		return nil, errors.New("nonce generation failed")
	}

	r := &round{
		group: g, index: c.index, finish: finish,
		nonces:    make([]curve.PublicNonce, len(c.keys)),
		shares:    make([][66]byte, len(c.keys)),
		numNonces: 1,
	}
	r.nonces[c.index] = own

	return &Session{r}, nil
}

// PublicNonce returns the two local commitments in wire order.
func (s *Session) PublicNonce() [PubNonceSize]byte {
	n := s.nonces[s.index]
	var buf [PubNonceSize]byte
	copy(buf[:66], n.First[:])
	copy(buf[66:], n.Second[:])
	return buf
}

// NumRegisteredNonces includes the local pair.
func (s *Session) NumRegisteredNonces() int {
	return s.numNonces
}

// peer skips the local slot, which is counted before the first peer.
func (s *Session) peer(count int) int {
	if count <= s.index {
		return count - 1
	}

	return count
}

// RegisterPubNonce accepts peers in SigningKeys order, skipping ourselves.
// The return value reports whether all nonces are present.
func (s *Session) RegisterPubNonce(buf [PubNonceSize]byte) (bool, error) {
	if s.numNonces == len(s.nonces) {
		return false, errors.New("all nonces already registered")
	}

	n := curve.PublicNonce{
		First:  [66]byte(buf[:66]),
		Second: [66]byte(buf[66:]),
	}

	// An all-zero pair encodes two finite points. Only the slots before
	// the next peer and our own slot have received a pair.
	next := s.peer(s.numNonces)
	if !curve.ValidPacked(n.First) || !curve.ValidPacked(n.Second) ||
		s.nonces[s.index] == n || slices.Contains(s.nonces[:next], n) {

		return false, errors.New("invalid or duplicate nonce pair")
	}

	s.nonces[next] = n
	s.numNonces++
	return s.numNonces == len(s.nonces), nil
}

// Sign consumes the nonce pair on the first attempt, including failures.
func (s *Session) Sign(msg [32]byte) (*PartialSignature, error) {
	finish := s.finish
	s.finish = nil
	if finish == nil {
		return nil, errors.New("nonce pair already consumed")
	}
	if s.numNonces != len(s.nonces) {
		return nil, errors.New("incomplete nonce set")
	}

	z, ok := finish(s.nonces, msg[:])
	if !ok {
		return nil, errors.New("partial signing failed")
	}

	// CombineSig must verify against the same message used by Sign.
	s.group = s.group.Bind(msg[:])
	s.shares[s.index] = z
	s.numShares = 1
	return &PartialSignature{z: z}, nil
}

// CombineSig takes peer shares in the same order as RegisterPubNonce.
// Once all shares arrive, verify each one and the resulting signature.
func (s *Session) CombineSig(p *PartialSignature) (bool, error) {
	if p == nil || s.numShares == 0 || s.numShares == len(s.shares) {
		return false, errors.New("unexpected partial signature")
	}

	response := p.z
	s.shares[s.peer(s.numShares)] = response
	s.numShares++
	if s.numShares < len(s.shares) {
		return false, nil
	}

	sig, ok := s.group.Combine(s.nonces, s.shares)
	if !ok {
		return false, errors.New("invalid partial signatures")
	}

	wire := curve.Compact(sig)
	final, err := schnorr.ParseSignature(wire[:])
	if err != nil {
		return false, err
	}

	s.final = final
	return true, nil
}

// FinalSig returns nil until combination succeeds.
func (s *Session) FinalSig() *schnorr.Signature {
	return s.final
}
