package curve

// ValidScalar checks the canonical encoding. A signature share may be zero.
func ValidScalar(buf [66]byte) bool {
	_, ok := parseScalar(buf)
	return ok
}

// ValidPoint requires a finite point with a compressed SEC prefix.
func ValidPoint(buf [67]byte) bool {
	_, ok := parsePoint(buf)
	return ok
}

// ValidSignature checks both integer ranges before verification.
func ValidSignature(buf [132]byte) bool {
	_, ok := decode([66]byte(buf[:66]))
	return ok && ValidScalar([66]byte(buf[66:]))
}

// PublicKey derives the compressed point for a nonzero scalar.
func PublicKey(secret [66]byte) ([67]byte, bool) {
	d, ok := parseScalar(secret)
	if !ok || d == (scalar{}) {
		return [67]byte{}, false
	}

	return basePoint().mul(d).compressed()
}

// Key returns the normalized aggregate x coordinate.
func (g SigningGroup) Key() [66]byte {
	return g.pk
}

// Bytes returns the private scalar and its chain code.
func (n PrivateNode) Bytes() ([66]byte, [64]byte) {
	return n.key.bytes(), n.chain
}

// Bytes preserves the parent parity needed for normal derivation.
func (n PublicNode) Bytes() ([67]byte, [64]byte) {
	k, _ := n.key.compressed()
	return k, n.chain
}

// Bind keeps the aggregate weights and fixes the message for one session.
func (g SigningGroup) Bind(msg []byte) SigningGroup {
	g.message = append([]byte(nil), msg...)
	return g
}
