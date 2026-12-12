import PointModel

namespace P521.Spec.Batch

structure RawRow where
  key : Triple
  nonce : Triple
  response : Nat
  challenge : Nat

def liftable (bs : Bytes) :=
  let x := num bs
  let rhs := (((x*x%p + p - 3)%p*x)%p + coeffB)%p
  let y := rhs^(2^519)%p
  x < p ∧ y*y%p = rhs

instance (bs : Bytes) : Decidable (liftable bs) := by
  unfold liftable
  dsimp only
  infer_instance

def evenTriple (bs : Bytes) : Triple :=
  let x := num bs
  let rhs := (((x*x%p + p - 3)%p*x)%p + coeffB)%p
  let y := rhs^(2^519)%p
  ⟨x,if y%2 = 0 then y else (p-y)%p,1⟩

-- The challenge covers the original byte strings. Only the response
-- and the two lift checks can prevent a row from being prepared.
def prepare (sp : Profile) (pk m r s : Bytes) : Option RawRow :=
  if num s < n ∧ liftable pk ∧ liftable r then
    some ⟨evenTriple pk,evenTriple r,num s,hash sp "schnorr/challenge" [r,pk,m]⟩
  else none

end P521.Spec.Batch
