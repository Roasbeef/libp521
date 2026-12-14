import PointModel

namespace P521.Spec.Batch

set_option exponentiation.threshold 2048

structure RawRow where
  key : Triple
  nonce : Triple
  response : Nat
  challenge : Nat

def liftable (bs : Bytes) :=
  let x := num bs % 2^527
  let parity := num bs / 2^527
  let rhs := (((x*x%p + p - 3)%p*x)%p + coeffB)%p
  let y := rhs^(2^519)%p
  x < p ∧ parity ≤ 1 ∧ y*y%p = rhs

instance (bs : Bytes) : Decidable (liftable bs) := by
  unfold liftable
  dsimp only
  infer_instance

def packedTriple (bs : Bytes) : Triple :=
  let x := num bs % 2^527
  let parity := num bs / 2^527
  let rhs := (((x*x%p + p - 3)%p*x)%p + coeffB)%p
  let y := rhs^(2^519)%p
  ⟨x,if y%2 = parity then y else (p-y)%p,1⟩

-- The challenge covers the original byte strings. Only the response
-- and the two lift checks can prevent a row from being prepared.
def prepare (sp : Profile) (pk m r s : Bytes) : Option RawRow :=
  if num s < n ∧ liftable pk ∧ liftable r then
    some ⟨packedTriple pk,packedTriple r,num s,hash sp "schnorr/challenge" [r,pk,m]⟩
  else none

end P521.Spec.Batch
