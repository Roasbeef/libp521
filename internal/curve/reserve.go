package curve

import "sync/atomic"

// Reservation holds a nonce pair until the caller knows the aggregate key.
// Only the public handle points here. Copies of that handle share used.
type Reservation struct {
	used   atomic.Bool
	key    [66]byte
	own    PublicNonce
	k1, k2 scalar
}

// Reserve binds the pair to one signing key before the roster is known.
// The separate labels distinguish this mode from both Start transcripts.
func (s Profile) Reserve(secret [66]byte, fresh [32]byte) (*Reservation, bool) {
	key, valid := PublicKey(secret)
	if !valid {
		return nil, false
	}

	pk := EncodePoint(key)
	k1 := s.hashScalar("musig/early/nonce1", fresh[:], secret[:], pk[:])
	k2 := s.hashScalar("musig/early/nonce2", fresh[:], secret[:], pk[:])
	u, first := mulBase(k1).packed()
	v, second := mulBase(k2).packed()
	if !first || !second {
		return nil, false
	}

	return &Reservation{
		key: pk, own: PublicNonce{u, v}, k1: k1, k2: k2,
	}, true
}

// Public returns only the two public points.
func (r *Reservation) Public() PublicNonce {
	return r.own
}

// Claim spends the reservation before checking the context. Even a failed
// handoff must not let the caller bind the same pair to another roster.
func (r *Reservation) Claim(g SigningGroup, i int, secret [66]byte,
	preprocess bool) (PublicNonce, func([]PublicNonce, []byte) ([66]byte, bool), bool) {

	if r == nil || r.used.Swap(true) {
		return PublicNonce{}, nil, false
	}

	k1, k2 := r.k1, r.k2
	r.k1 = scalar{}
	r.k2 = scalar{}

	d, valid := parseScalar(secret)
	if !valid || d == (scalar{}) || i < 0 || i >= len(g.keys) ||
		g.keys[i] != r.key {

		return PublicNonce{}, nil, false
	}

	return r.own, g.signOnce(i, d, k1, k2, r.own, preprocess), true
}
