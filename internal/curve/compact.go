package curve

// Compact merges encpoint(R) and the high bit of s into one header.
// The internal response is a raw integer, with its high bit in sig[66].
func Compact(sig [132]byte) (wire [131]byte) {
	copy(wire[:66], sig[:66])
	wire[0] |= 0x10 | sig[66]<<2
	copy(wire[66:], sig[67:])

	return wire
}

// ExpandSignature checks the complete header before splitting it.
// The challenge uses the point header, even when the high bit of s is zero.
func ExpandSignature(wire [131]byte) ([132]byte, bool) {
	if wire[0] < 0x18 || wire[0] > 0x1f {
		return [132]byte{}, false
	}

	var sig [132]byte
	copy(sig[:66], wire[:66])
	sig[0] &= 0x0b
	sig[66] = (wire[0] >> 2) & 1
	copy(sig[67:], wire[66:])

	return sig, ValidSignature(sig)
}
