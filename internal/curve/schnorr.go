package curve

import "encoding/binary"

// signingKey encodes dG for a nonzero scalar without changing d.
func signingKey(d scalar) [66]byte {
	pk, _ := mulBase(d).packed()
	return pk
}

// decodeChallenge reads a big-endian 256-bit challenge. All values fit
// below n. The upper five limbs stay zero.
func decodeChallenge(buf [32]byte) scalar {
	var lo scalar
	for i := 0; i < 4; i++ {
		lo[i] = binary.BigEndian.Uint64(buf[24-8*i:])
	}

	return lo
}

func (s Profile) challenge(r, pk [66]byte, msg []byte) scalar {
	return decodeChallenge([32]byte(s.Expand(32, "schnorr/challenge", r[:], pk[:], msg)))
}

func signature(r [66]byte, z scalar) (sig [132]byte) {
	copy(sig[:66], r[:])
	b := z.bytes()
	copy(sig[66:], b[:])
	return sig
}

// Sign masks the secret before deriving the nonce. Verify the
// result against the same full key before releasing the signature.
func (s Profile) Sign(secret [66]byte, msg []byte, aux [32]byte) ([132]byte, bool) {
	d, ok := parseScalar(secret)
	if !ok || d == (scalar{}) {
		return [132]byte{}, false
	}

	pk := signingKey(d)
	db := d.bytes()
	mask := s.Expand(66, "schnorr/aux", aux[:])
	for i := range db {
		db[i] ^= mask[i]
	}

	k := s.hashScalar("schnorr/nonce", db[:], pk[:], msg)
	if k == (scalar{}) {
		return [132]byte{}, false
	}

	r := signingKey(k)
	sig := signature(r, k.add(s.challenge(r, pk, msg).mul(d)))
	if !s.Verify(pk, msg, sig) {
		return [132]byte{}, false
	}

	return sig, true
}

func (s Profile) Verify(pk [66]byte, msg []byte, sig [132]byte) bool {
	p, ok := parsePacked(pk)
	if !ok {
		return false
	}

	r := [66]byte(sig[:66])
	z, ok := parseScalar([66]byte(sig[66:]))
	if !ok {
		return false
	}

	q := mulBase(z).add(p.mulChallenge(s.challenge(r, pk, msg)).neg())

	// Comparing the canonical encoding also rejects noncanonical or
	// off-curve R without a second square root.
	got, finite := q.packed()
	return finite && got == r
}
