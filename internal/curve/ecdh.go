package curve

// SharedPoint returns the packed form of secret times the compressed point pub.
// The group has prime order, so a nonzero scalar and a finite point never
// give infinity. The loop is the same one that signing uses for secrets.
func SharedPoint(secret [66]byte, pub [67]byte) ([66]byte, bool) {
	d, ok := parseScalar(secret)
	if !ok || d == (scalar{}) {
		return [66]byte{}, false
	}

	p, ok := parsePoint(pub)
	if !ok {
		return [66]byte{}, false
	}

	sec, finite := p.mul(d).compressed()
	return Pack(sec), finite
}
