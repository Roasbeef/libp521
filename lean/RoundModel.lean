import ShareModel

namespace P521.Spec.Triple

-- Each nonce column is summed independently before the binding
-- coefficient is known. Neither column may encode infinity.
def secBytes (q : Triple) (bs : Bytes) : Prop :=
  q.z ≠ 0 ∧ bs = #[UInt8.ofNat (2 + q.y*q.z^(p-2)%p%2)] ++ be 66 (q.x*q.z^(p-2)%p)

def roundTrace (sp : Profile) (pk m : Bytes) (a c : Triple)
    (b e odd : Nat) (rx : Bytes) : Prop :=
  ∃ aa cc, secBytes a aa ∧ secBytes c cc ∧
    b = hash sp "musig/binding" [aa,cc,pk,m] ∧
    let q := a.sum (c.scanDigits b 130)
    q.z ≠ 0 ∧ rx = be 66 (q.x*q.z^(p-2)%p) ∧
      odd = q.y*q.z^(p-2)%p%2 ∧ e = hash sp "schnorr/challenge" [rx,pk,m]

-- The index in the ordered roster determines both the original
-- coefficient and the adjusted weight used in the share equation.
structure RawSigner where
  key : Triple
  first : Triple
  second : Triple
  coefficient : Nat
  weight : Nat
  z : Nat

def parsed (q : Triple) := ∃ tag bs, decoded tag bs q

def RawSigner.ready (s : RawSigner) (parity b e odd : Nat) :=
  parsed s.key ∧ parsed s.first ∧ parsed s.second ∧
  s.coefficient < n ∧ s.weight = signed s.coefficient parity ∧
  s.z < n ∧ shareCheck s.key s.first s.second s.z b e s.weight odd

def rawSum (xs : List RawSigner) (term : RawSigner → Triple) :=
  xs.foldl (fun q s => q.sum (term s)) (⟨0,1,0⟩ : Triple)

def checkedRound (sp : Profile) (pk m rx : Bytes) (xs : List RawSigner)
    (b e odd total : Nat) :=
  let q := rawSum xs fun s => s.key.scanDigits s.coefficient 130
  q.z ≠ 0 ∧ pk = be 66 (q.x*q.z^(p-2)%p) ∧
    roundTrace sp pk m (rawSum xs RawSigner.first) (rawSum xs RawSigner.second) b e odd rx ∧
    (∀ s ∈ xs, s.ready (q.y*q.z^(p-2)%p) b e odd) ∧
    total = xs.foldl (fun z s => (z+s.z)%n) 0

end P521.Spec.Triple
