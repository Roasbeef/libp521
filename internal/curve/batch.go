package curve

// Equation holds the public terms of zG = R + eP by value.
type Equation struct {
	key, nonce          point
	response, challenge scalar
}

// PrepareEquation decodes both packed points. Individual
// verification can reconstruct R, but the batch needs R as an input.
func PrepareEquation(pk [66]byte, msg []byte, sig [132]byte) (Equation, bool) {
	z, ok := parseScalar([66]byte(sig[66:]))
	if !ok {
		return Equation{}, false
	}

	p, ok := parsePacked(pk)
	if !ok {
		return Equation{}, false
	}

	r := [66]byte(sig[:66])
	nonce, ok := parsePacked(r)
	if !ok {
		return Equation{}, false
	}

	return Equation{
		key: p, nonce: nonce, response: z,
		challenge: challenge(r, pk, msg),
	}, true
}

type term struct {
	p point
	k scalar
}

// CheckBatchNonConst collects the generator terms on the left and checks
// the weighted nonce and key terms on the right in a single pass.
func CheckBatchNonConst(rows []Equation, weights [][66]byte) bool {
	// Only the trailing weights may be zero in the deterministic mode.
	if len(rows) == 0 || len(rows) != len(weights) || weights[0] != ([66]byte{65: 1}) {
		return false
	}

	var sum scalar
	terms := make([]term, 0, 2*len(rows))
	for i, row := range rows {
		a, ok := parseScalar(weights[i])
		if !ok {
			return false
		}

		sum = sum.add(a.mul(row.response))
		terms = append(terms, term{row.nonce, a})
		terms = append(terms, term{row.key, a.mul(row.challenge)})
	}

	return mulBase(sum).equal(multiScalarNonConst(terms))
}

// multiScalarNonConst uses four-bit Pippenger buckets. The bucket indices
// reveal scalar digits, so callers must only supply public terms.
func multiScalarNonConst(terms []term) point {
	result := infinity()
	for bit := 520; bit >= 0; bit -= 4 {
		if bit != 520 {
			result = result.double().double().double().double()
		}

		// Each digit lies in one limb. Only bit 520 can be set in
		// the first window of a canonical scalar.
		var buckets [16]point
		var used [16]bool
		for _, t := range terms {
			d := (t.k[bit/64] >> uint(bit%64)) & 15
			if d == 0 {
				continue
			}

			if used[d] {
				buckets[d] = buckets[d].add(t.p)
			} else {
				p := t.p
				buckets[d] = p
				used[d] = true
			}
		}

		// Bucket d enters the running sum at d and contributes to
		// result exactly d times as we descend to one.
		running := infinity()
		for d := 15; d > 0; d-- {
			if used[d] {
				running = running.add(buckets[d])
			}
			if !running.isInfinity() {
				result = result.add(running)
			}
		}
	}

	return result
}
