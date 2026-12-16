import ShareModel

namespace P521.Spec.Triple

-- Each nonce column is summed independently before the binding
-- coefficient is known. Neither column may encode infinity.
def packedBytes (q : Triple) (bs : Bytes) : Prop :=
  q.z ≠ 0 ∧ bs = pack ⟨q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p,1⟩

def roundTrace (sp : Profile) (pk m : Bytes) (a c : Triple)
    (b e : Nat) (rx : Bytes) : Prop :=
  ∃ aa cc, packedBytes a aa ∧ packedBytes c cc ∧
    b = hash sp "musig/binding" [aa,cc,pk,m] ∧
    let q := a.sum (c.scanDigits b 130)
    q.z ≠ 0 ∧ rx = pack ⟨q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p,1⟩ ∧
      e = hash sp "schnorr/challenge" [rx,pk,m]

-- The index in the ordered roster determines the weight used in the share equation.
structure RawSigner where
  key : Triple
  first : Triple
  second : Triple
  weight : Nat
  z : Nat

def parsed (q : Triple) := ∃ bs, decoded bs q

def RawSigner.ready (s : RawSigner) (b e : Nat) :=
  parsed s.key ∧ parsed s.first ∧ parsed s.second ∧
  s.weight < n ∧ s.z < n ∧ shareCheck s.key s.first s.second s.z b e s.weight

def rawSum (xs : List RawSigner) (term : RawSigner → Triple) :=
  xs.foldl (fun q s => q.sum (term s)) (⟨0,1,0⟩ : Triple)

def checkedRound (sp : Profile) (pk m rx : Bytes) (xs : List RawSigner)
    (b e total : Nat) :=
  let q := rawSum xs fun s => s.key.scanDigits s.weight 130
  q.z ≠ 0 ∧ pk = pack ⟨q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p,1⟩ ∧
    roundTrace sp pk m (rawSum xs RawSigner.first) (rawSum xs RawSigner.second) b e rx ∧
    (∀ s ∈ xs, s.ready b e) ∧
    total = xs.foldl (fun z s => (z+s.z)%n) 0

end P521.Spec.Triple
