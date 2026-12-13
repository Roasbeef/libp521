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

	return mulBase(d).compressed()
}

// Key returns the normalized aggregate x coordinate.
func (g SigningGroup) Key() [66]byte {
	return g.pk
}

// Bind keeps the aggregate weights and fixes the message for one session.
func (g SigningGroup) Bind(msg []byte) SigningGroup {
	g.message = append([]byte(nil), msg...)
	return g
}

// ReduceWide returns the canonical encoding of a 528-bit integer modulo n.
func ReduceWide(buf [66]byte) [66]byte {
	return reduceWide(buf).bytes()
}

// AddScalars adds two canonical scalars modulo n. Zero is a valid result.
func AddScalars(a, b [66]byte) ([66]byte, bool) {
	x, ok := parseScalar(a)
	y, valid := parseScalar(b)
	if !ok || !valid {
		return [66]byte{}, false
	}

	return x.add(y).bytes(), true
}

// AddGenerator returns P + tG in compressed form. Infinity has no encoding.
func AddGenerator(p [67]byte, t [66]byte) ([67]byte, bool) {
	q, ok := parsePoint(p)
	k, valid := parseScalar(t)
	if !ok || !valid {
		return [67]byte{}, false
	}

	return q.add(mulBase(k)).compressed()
}
