package curve

// A projective point represents (X/Z,Y/Z). Infinity is (0:1:0).
type point struct{ x, y, z field }

func infinity() point {
	return point{y: field{1}}
}

func basePoint() point {
	return point{
		field{
			0xf97e7e31c2e5bd66, 0x3348b3c1856a429b, 0xfe1dc127a2ffa8de,
			0xa14b5e77efe75928, 0xf828af606b4d3dba, 0x9c648139053fb521,
			0x9e3ecb662395b442, 0x858e06b70404e9cd, 0x00c6,
		}, field{
			0x88be94769fd16650, 0x353c7086a272c240, 0xc550b9013fad0761,
			0x97ee72995ef42640, 0x17afbd17273e662c, 0x98f54449579b4468,
			0x5c8a5fb42c7d1bd9, 0x39296a789a3bc004, 0x0118,
		},
		field{1},
	}
}

func curveB() field {
	return field{
		0xef451fd46b503f00, 0x3573df883d2c34f1, 0x1652c0bd3bb1bf07,
		0x56193951ec7e937b, 0xb8b489918ef109e1, 0xa2da725b99b315f3,
		0x929a21a0b68540ee, 0x953eb9618e1c9a1f, 0x0051,
	}
}

func (p point) isInfinity() bool {
	return p.z == field{}
}

func (p point) neg() point {
	return point{p.x, field{}.sub(p.y), p.z}
}

func (p point) choose(q point, bit uint64) (r point) {
	for i := 0; i < 9; i++ {
		r.x[i] = chooseWord(p.x[i], q.x[i], bit)
		r.y[i] = chooseWord(p.y[i], q.y[i], bit)
		r.z[i] = chooseWord(p.z[i], q.z[i], bit)
	}

	return r
}

func (a field) triple() field {
	return a.add(a).add(a)
}

// add uses the complete a=-3 formulas of Renes, Costello and Batina,
// Appendix A.2. The mixed terms also work for equal and opposite inputs.
func (p point) add(q point) point {
	xx, yy, zz := p.x.mul(q.x), p.y.mul(q.y), p.z.mul(q.z)
	xy := p.x.add(p.y).mul(q.x.add(q.y)).sub(xx.add(yy))
	yz := p.y.add(p.z).mul(q.y.add(q.z)).sub(yy.add(zz))
	xz := p.x.add(p.z).mul(q.x.add(q.z)).sub(xx.add(zz))

	// Group the shared products before forming the three coordinates.
	u := xz.sub(curveB().mul(zz)).triple()
	v := curveB().mul(xz).sub(zz.triple()).sub(xx).triple()
	w := xx.sub(zz).triple()
	plus, minus := yy.add(u), yy.sub(u)
	return point{
		xy.mul(plus).sub(yz.mul(v)),
		plus.mul(minus).add(w.mul(v)),
		yz.mul(minus).add(xy.mul(w)),
	}
}

// double specializes complete addition to equal inputs. The mixed
// terms become twice a product. On the curve, the two terms of the
// output Z coordinate collapse to 8Y³Z, including at infinity.
func (p point) double() point {
	xx, yy, zz := p.x.square(), p.y.square(), p.z.square()
	xy := p.x.mul(p.y)
	yz := p.y.mul(p.z)
	xz := p.x.mul(p.z)
	xy, yz, xz = xy.add(xy), yz.add(yz), xz.add(xz)

	u := xz.sub(curveB().mul(zz)).triple()
	v := curveB().mul(xz).sub(zz.triple()).sub(xx).triple()
	w := xx.sub(zz).triple()
	plus, minus := yy.add(u), yy.sub(u)

	z := yz.mul(yy)
	z = z.add(z)
	return point{
		xy.mul(plus).sub(yz.mul(v)),
		plus.mul(minus).add(w.mul(v)),
		z.add(z),
	}
}

// lookup scans all nonzero multiples. An unmatched digit leaves the
// identity in place. For digits in [0,15], only zero has no match.
func lookup(table *[16]point, digit uint64) point {
	r := infinity()
	for i := 1; i < 16; i++ {
		// The XOR fits in four bits, so only zero underflows.
		match := ((digit ^ uint64(i)) - 1) >> 63
		for j := 0; j < 9; j++ {
			r.x[j] = chooseWord(r.x[j], table[i].x[j], match)
			r.y[j] = chooseWord(r.y[j], table[i].y[j], match)
			r.z[j] = chooseWord(r.z[j], table[i].z[j], match)
		}
	}

	return r
}

// mul consumes the top bit followed by 130 four-bit windows. Each
// window stays within one word since four divides the limb width.
func (p point) mul(k scalar) point {
	var table [16]point
	table[1] = p
	for i := 1; i < 8; i++ {
		table[2*i] = table[i].double()
		table[2*i+1] = table[2*i].add(p)
	}

	r := infinity().choose(p, k.bit(520))
	for i := 516; i >= 0; i -= 4 {
		digit := (k[i/64] >> uint(i%64)) & 15
		r = r.double().double().double().double()
		r = r.add(lookup(&table, digit))
	}

	return r
}

// affine maps infinity to (0,0). Callers reject infinity before encoding.
func (p point) affine() (field, field) {
	inv := p.z.inverse()
	return p.x.mul(inv), p.y.mul(inv)
}

func (p point) equal(q point) bool {
	return p.x.mul(q.z) == q.x.mul(p.z) && p.y.mul(q.z) == q.y.mul(p.z)
}

// lift selects the requested square root using (p+1)/4 = 2^519.
func lift(buf [66]byte, parity byte) (point, bool) {
	x, ok := decode(buf)
	if !ok || parity > 1 {
		return point{}, false
	}

	rhs := x.square().sub(field{3}).mul(x).add(curveB())
	y := rhs.squares(519)
	if y.square() != rhs {
		return point{}, false
	}

	if byte(y[0]&1) != parity {
		y = field{}.sub(y)
	}

	return point{x, y, field{1}}, true
}

func (p point) compressed() (out [67]byte, ok bool) {
	if p.isInfinity() {
		return out, false
	}

	x, y := p.affine()
	out[0] = 2 + byte(y[0]&1)
	buf := x.bytes()
	copy(out[1:], buf[:])
	return out, true
}

func parsePoint(buf [67]byte) (point, bool) {
	return lift([66]byte(buf[1:]), buf[0]-2)
}
