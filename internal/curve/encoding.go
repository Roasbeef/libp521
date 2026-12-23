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

// Pack embeds the parity of an already validated SEC point in bit 527.
func Pack(sec [67]byte) [66]byte {
	buf := [66]byte(sec[1:])
	buf[0] |= (sec[0] & 1) << 7
	return buf
}

// Unpack restores the SEC prefix. Preserve the reserved bits so the field
// decoder rejects any noncanonical x instead of silently masking it.
func Unpack(buf [66]byte) (sec [67]byte) {
	sec[0] = 2 + (buf[0] >> 7)
	buf[0] &= 0x7f
	copy(sec[1:], buf[:])
	return sec
}

// EncodePoint converts a validated SEC compressed point to the Schnorr
// encoding. Keep the root package's Pack format separate for HD and ECDH.
func EncodePoint(sec [67]byte) [66]byte {
	buf := [66]byte(sec[1:])
	buf[0] |= 0x08 | (sec[0]&1)<<1
	return buf
}

// DecodePoint restores the SEC prefix after checking the type bits.
// The caller must validate the resulting point on the curve.
func DecodePoint(buf [66]byte) ([67]byte, bool) {
	if buf[0] < 8 || buf[0] > 11 {
		return [67]byte{}, false
	}

	var sec [67]byte
	sec[0] = 2 | (buf[0]>>1)&1
	buf[0] &= 1
	copy(sec[1:], buf[:])
	return sec, true
}

func parsePacked(buf [66]byte) (point, bool) {
	sec, ok := DecodePoint(buf)
	if !ok {
		return point{}, false
	}
	return parsePoint(sec)
}

func (p point) packed() ([66]byte, bool) {
	sec, ok := p.compressed()
	return EncodePoint(sec), ok
}

// ValidPacked requires a canonical, finite point.
func ValidPacked(buf [66]byte) bool {
	_, ok := parsePacked(buf)
	return ok
}

// ValidSignature checks the full nonce point and the response scalar.
func ValidSignature(buf [132]byte) bool {
	return ValidPacked([66]byte(buf[:66])) && ValidScalar([66]byte(buf[66:]))
}

// PublicKey derives the compressed point for a nonzero scalar.
func PublicKey(secret [66]byte) ([67]byte, bool) {
	d, ok := parseScalar(secret)
	if !ok || d == (scalar{}) {
		return [67]byte{}, false
	}

	return mulBase(d).compressed()
}

// Key returns the packed aggregate point.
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

// MaskedScalar returns the canonical residue of the low 521 bits of buf.
func MaskedScalar(buf [66]byte) [66]byte {
	return maskedScalar(buf).bytes()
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
