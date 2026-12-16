package curve

import "testing"

// TestTweakBoundaries uses known discrete logs to exercise the point at
// infinity and modular wraparound without variable-width arithmetic.
func TestTweakBoundaries(t *testing.T) {
	group := SigningGroup{pk: signingKey(scalar{3})}
	if _, ok := group.ApplyTweak(order().bytes()); ok {
		t.Fatal("accepted the group order")
	}
	if _, ok := group.ApplyTweak(scalar{3}.neg().bytes()); ok {
		t.Fatal("accepted infinity")
	}

	first, ok := group.ApplyTweak(scalar{1}.neg().bytes())
	if !ok || first.Key() != signingKey(scalar{2}) {
		t.Fatal("failed to apply n-1")
	}
	last, ok := first.ApplyTweak(scalar{1}.bytes())
	if !ok || last.Key() != group.Key() || last.tweak != (scalar{}) {
		t.Fatal("tweak sum did not wrap")
	}
}
