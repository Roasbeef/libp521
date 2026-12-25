-- The same straight-line operations run over residues in the Go model
-- and field elements in the group proof. The last step omits the next slope.
namespace P521.Spec.Triple.Tangent

structure State (F : Type) where
  x : F
  n : F
  l : F
  z : F

section
variable {F : Type} (plus sub times : F → F → F)

def start (x y z : F) : State F :=
  let z2 := times z z
  let n := times y z2
  let a := times (sub (times x x) z2) z2
  ⟨times x z, plus n n, plus (plus a a) a, z⟩

-- The fourth round omits the slope update and computes n directly.
def step (last : Bool) (s : State F) : State F :=
  let z := times s.z s.n
  let g := times s.n s.n
  let v := times g s.x
  let l2 := times s.l s.l
  let x := sub l2 (plus v v)
  let d := sub v x
  if last then
    let a := times s.l d
    ⟨x, sub (plus a a) (times g g), s.l, z⟩
  else
    let d2 := times d d
    let a := plus s.l d
    let b := sub a g
    let n := sub (sub (times (plus a g) b) l2) d2
    ⟨x, n, sub d2 (times s.l n), z⟩

def finish {R : Type} (make : F → F → F → R) (s : State F) : R :=
  let z2 := times s.z s.z
  let z := plus s.z s.z
  make (times s.x z) s.n (times z2 z)

end

end P521.Spec.Triple.Tangent
