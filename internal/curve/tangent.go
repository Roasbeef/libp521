package curve

// fourDoubles computes 16P for one window of the public challenge.
// Keeping the tangent between doublings saves us from computing the
// slope from scratch for each of the four steps.
func (p point) fourDoubles() (r point) {
	var x, n, l, z, z2, a, b, d, g, v, l2, d2 field

	// For affine (x, y) at scale Z, carry X = xZ², N = 2yZ³ and
	// L = (3x² - 3)Z⁴. The input uses ordinary homogeneous coordinates.
	z = p.z
	z2.squareTo(&z)
	x.mulTo(&p.x, &z)
	n.mulTo(&p.y, &z2)
	n.addTo(&n, &n)
	a.squareTo(&p.x)
	a.subTo(&a, &z2)
	a.mulTo(&a, &z2)
	l.addTo(&a, &a)
	l.addTo(&l, &a)

	for i := range 4 {
		z.mulTo(&z, &n)
		g.squareTo(&n)
		v.mulTo(&g, &x)
		l2.squareTo(&l)
		a.addTo(&v, &v)
		x.subTo(&l2, &a)
		d.subTo(&v, &x)

		// On the last step we only need the ordinate. Otherwise,
		// compute the next tangent using the change in X.
		if i == 3 {
			a.mulTo(&l, &d)
			b.squareTo(&g)
			a.addTo(&a, &a)
			n.subTo(&a, &b)
			break
		}

		d2.squareTo(&d)
		a.addTo(&l, &d)
		b.subTo(&a, &g)
		a.addTo(&a, &g)
		n.mulTo(&a, &b)
		n.subTo(&n, &l2)
		n.subTo(&n, &d2)
		a.mulTo(&l, &n)
		l.subTo(&d2, &a)
	}

	// Return to homogeneous coordinates with denominator 2Z³.
	z2.squareTo(&z)
	z.addTo(&z, &z)
	r.x.mulTo(&x, &z)
	r.z.mulTo(&z2, &z)
	r.y = n

	// An input at infinity gives (0, 0, 0) above. Restore (0, 1, 0)
	// by setting the low bit of Y exactly when every limb of Z was zero.
	var nz uint64
	for _, w := range p.z {
		nz |= w
	}
	r.y[0] |= 1 ^ ((nz | -nz) >> 63)
	return r
}
