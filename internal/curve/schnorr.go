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

// challenge hashes both typed points in full, with no counter or length
// prefix. The 256-bit result always fits below the group order.
func challenge(r, pk [66]byte, msg []byte) scalar {
	h := taggedHash("challenge")
	h.Write(r[:])
	h.Write(pk[:])
	h.Write(msg)
	var digest [32]byte
	h.Sum(digest[:0])
	return decodeChallenge(digest)
}

func signature(r [66]byte, z scalar) (sig [132]byte) {
	copy(sig[:66], r[:])
	b := z.bytes()
	copy(sig[66:], b[:])
	return sig
}

// Sign masks the secret before deriving the nonce. Verify the
// result against the same full key before releasing the signature.
func (expand NonceXOF) Sign(secret [66]byte, msg []byte, aux [32]byte) ([132]byte, bool) {
	d, ok := parseScalar(secret)
	if !ok || d == (scalar{}) {
		return [132]byte{}, false
	}

	pk := signingKey(d)
	k, ok := expand.nonce(secret, pk, aux, msg, nil)
	if !ok {
		return [132]byte{}, false
	}

	r := signingKey(k)
	sig := signature(r, k.add(challenge(r, pk, msg).mul(d)))
	if !Verify(pk, msg, sig) {
		return [132]byte{}, false
	}

	return sig, true
}

// Verify reconstructs the typed nonce point from the verification equation.
func Verify(pk [66]byte, msg []byte, sig [132]byte) bool {
	p, ok := parsePacked(pk)
	if !ok {
		return false
	}

	r := [66]byte(sig[:66])
	z, ok := parseScalar([66]byte(sig[66:]))
	if !ok {
		return false
	}

	q := mulBase(z).add(p.mulChallenge(challenge(r, pk, msg)).neg())

	// Comparing the canonical encoding also rejects noncanonical or
	// off-curve R without a second square root.
	got, finite := q.packed()
	return finite && got == r
}
