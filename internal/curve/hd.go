package curve

import "encoding/binary"

type PrivateNode struct {
	key   scalar
	chain [64]byte
}

type PublicNode struct {
	key   point
	chain [64]byte
}

const hardened uint32 = 1 << 31

func (s profile) split(purpose string, parts ...[]byte) (scalar, [64]byte) {
	buf := s.derive(wideSize+64, purpose, parts...)
	return reduceWide([wideSize]byte(buf[:wideSize])), [64]byte(buf[wideSize:])
}

func (s profile) Master(seed []byte) (PrivateNode, bool) {
	if len(seed) < 32 || len(seed) > 64 {
		return PrivateNode{}, false
	}

	d, c := s.split("hd/master", seed)
	if d == (scalar{}) {
		return PrivateNode{}, false
	}

	return PrivateNode{d, c}, true
}

func (n PrivateNode) Public() PublicNode {
	return PublicNode{basePoint().mul(n.key), n.chain}
}

// Both normal derivation paths commit to the same compressed parent.
// Dropping its parity here would change the entire child tree.
func (s profile) childTweak(n PublicNode, i uint32) (scalar, [64]byte, bool) {
	pk, ok := n.key.compressed()
	if !ok || i >= hardened {
		return scalar{}, [64]byte{}, false
	}

	t, c := s.split("hd/normal", n.chain[:], pk[:], binary.BigEndian.AppendUint32(nil, i))
	return t, c, true
}

func (s profile) PrivateChild(n PrivateNode, i uint32) (PrivateNode, bool) {
	if n.key == (scalar{}) {
		return PrivateNode{}, false
	}

	var t scalar
	var c [64]byte
	if i >= hardened {
		key := n.key.bytes()
		t, c = s.split("hd/hardened", n.chain[:], key[:], binary.BigEndian.AppendUint32(nil, i))
	} else {
		var ok bool
		t, c, ok = s.childTweak(n.Public(), i)
		if !ok {
			return PrivateNode{}, false
		}
	}

	d := n.key.add(t)
	if d == (scalar{}) {
		return PrivateNode{}, false
	}

	return PrivateNode{d, c}, true
}

func (s profile) PublicChild(n PublicNode, i uint32) (PublicNode, bool) {
	t, c, ok := s.childTweak(n, i)
	if !ok {
		return PublicNode{}, false
	}

	p := n.key.add(basePoint().mul(t))
	if p.isInfinity() {
		return PublicNode{}, false
	}

	return PublicNode{p, c}, true
}
