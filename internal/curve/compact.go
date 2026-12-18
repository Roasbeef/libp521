package curve

// Compact encodes the final signature from Sign or Combine. The packed
// nonce starts with y000000x. Bit 1 carries the high bit of s, leaving
// both 65-byte tails aligned and the point in the transcript unchanged.
func Compact(sig [132]byte) (wire [131]byte) {
	sig[0] |= sig[66] << 1
	copy(wire[:66], sig[:66])
	copy(wire[66:], sig[67:])

	return wire
}

// ExpandSignature restores the two 66-byte inputs to ValidSignature.
// Clear only the response bit. Any nonzero reserved bit stays in the
// packed nonce so that the field decoder rejects the encoding.
func ExpandSignature(wire [131]byte) (sig [132]byte) {
	sig[66] = (wire[0] >> 1) & 1
	wire[0] &= 0xfd
	copy(sig[:66], wire[:66])
	copy(sig[67:], wire[66:])

	return sig
}
