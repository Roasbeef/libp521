package p521

import "encoding/binary"

type privateNode struct {
	key   scalar
	chain [64]byte
}

type publicNode struct {
	key   point
	chain [64]byte
}

const hardened uint32 = 1 << 31

func (s profile) split(purpose string, parts ...[]byte) (scalar, [64]byte) {
	buf := s.derive(wideSize+64, purpose, parts...)
	return reduceWide([wideSize]byte(buf[:wideSize])), [64]byte(buf[wideSize:])
}

func (s profile) master(seed []byte) (privateNode, bool) {
	if len(seed) < 32 || len(seed) > 64 {
		return privateNode{}, false
	}
	d, c := s.split("hd/master", seed)
	if d == (scalar{}) {
		return privateNode{}, false
	}
	return privateNode{d, c}, true
}

func (n privateNode) public() publicNode { return publicNode{basePoint().mul(n.key), n.chain} }

func (s profile) childTweak(n publicNode, i uint32) (scalar, [64]byte, bool) {
	pk, ok := n.key.compressed()
	if !ok || i >= hardened {
		return scalar{}, [64]byte{}, false
	}
	t, c := s.split("hd/normal", n.chain[:], pk[:], binary.BigEndian.AppendUint32(nil, i))
	return t, c, true
}

func (s profile) privateChild(n privateNode, i uint32) (privateNode, bool) {
	if n.key == (scalar{}) {
		return privateNode{}, false
	}
	var t scalar
	var c [64]byte
	if i >= hardened {
		key := n.key.bytes()
		t, c = s.split("hd/hardened", n.chain[:], key[:], binary.BigEndian.AppendUint32(nil, i))
	} else {
		var ok bool
		t, c, ok = s.childTweak(n.public(), i)
		if !ok {
			return privateNode{}, false
		}
	}
	d := n.key.add(t)
	if d == (scalar{}) {
		return privateNode{}, false
	}
	return privateNode{d, c}, true
}

func (s profile) publicChild(n publicNode, i uint32) (publicNode, bool) {
	t, c, ok := s.childTweak(n, i)
	if !ok {
		return publicNode{}, false
	}
	p := n.key.add(basePoint().mul(t))
	if p.isInfinity() {
		return publicNode{}, false
	}
	return publicNode{p, c}, true
}
