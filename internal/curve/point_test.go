package curve

import "testing"

func TestGroup(t *testing.T) {
	g := basePoint()
	x, y, b := generator(t)
	if x != g.x || y != g.y || b != curveB() {
		t.Fatal("wrong parameters")
	}
	o := infinity()
	if !g.add(o).equal(g) || !o.add(g).equal(g) || !g.add(g.neg()).isInfinity() || !o.add(o).isInfinity() {
		t.Fatal("identity or inverse")
	}
	if !g.mul(order()).isInfinity() || !g.mul(scalar{}).isInfinity() || !g.mul(scalar{1}).equal(g) {
		t.Fatal("order")
	}
	a := scalar{7, 8: 257}
	c := scalar{12, 4: 1, 8: 509}
	if !g.mul(a.add(c)).equal(g.mul(a).add(g.mul(c))) || !g.mul(a.mul(c)).equal(g.mul(a).mul(c)) {
		t.Fatal("scalar laws")
	}
	if a.add(a.neg()) != (scalar{}) || (scalar{}).neg() != (scalar{}) {
		t.Fatal("negation")
	}
	if _, ok := parseScalar(order().bytes()); ok {
		t.Fatal("accepted order")
	}
	if _, ok := parseScalar(prime().bytes()); ok {
		t.Fatal("accepted p")
	}
	if v, ok := parseScalar(a.bytes()); !ok || v != a {
		t.Fatal("scalar round trip")
	}
	for _, p := range []point{g, g.neg(), g.mul(a)} {
		buf, ok := p.compressed()
		q, valid := parsePoint(buf)
		if !ok || !valid || !q.equal(p) {
			t.Fatal("round trip")
		}
		buf[0] = 4
		if _, ok := parsePoint(buf); ok {
			t.Fatal("accepted uncompressed tag")
		}
	}
	if _, ok := o.compressed(); ok {
		t.Fatal("encoded infinity")
	}
	if _, ok := lift(prime().bytes(), 0); ok {
		t.Fatal("lifted p")
	}
}
