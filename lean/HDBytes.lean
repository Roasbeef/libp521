import HDPoint
import PackedBytes

namespace P521.Spec
open Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

-- The split serializes its reduced tweak in 66 bytes. AddScalars
-- decodes those bytes before it adds the tweak to the parent scalar.
theorem split_tweak (sp : Profile) (label : String) (parts : List Bytes) (t : Bytes)
    (wire : t = be 66 (split sp label parts).1) :
    num t = (split sp label parts).1 ∧ num t < n := by
  have small : (split sp label parts).1 < n := Nat.mod_lt _ prime_n.pos
  rw [wire,num_be _ _ (lt_trans small (by decide))]
  exact ⟨rfl,small⟩

theorem zero_encoding (x : Nat) (small : x < n) :
    be 66 x = Array.replicate 66 (0 : UInt8) ↔ x = 0 := by
  have zero : be 66 0 = Array.replicate 66 (0 : UInt8) := by
    apply Array.ext <;> simp [be]
  rw [← zero]
  constructor
  · intro eq
    have h := congrArg num eq
    rw [num_be _ _ (lt_trans small (by decide)),num_be _ _ (by decide)] at h
    exact h
  · rintro rfl
    rfl

-- Hardened derivation hashes the parent's original bytes. Their
-- fixed width makes this the same input as re-encoding the scalar.
theorem hardened_child (sp : Profile) (bs cc t chain : Bytes) (i : Nat)
    (width : bs.size = 66) (hard : 2^31 ≤ i)
    (wire : t = be 66 (split sp "hd/hardened" [cc,bs,be 4 i]).1)
    (tail : chain = (split sp "hd/hardened" [cc,bs,be 4 i]).2) :
    let result := child sp (num bs,cc) i
    num t < n ∧ ((num bs + num t)%n, chain) = result ∧
      (be 66 ((num bs + num t)%n) = Array.replicate 66 (0 : UInt8) ↔ result.1 = 0) := by
  have raw : be 66 (num bs) = bs := width ▸ be_num bs
  have tweak := split_tweak _ _ _ _ wire
  have matchChild : ((num bs + num t)%n,chain) = child sp (num bs,cc) i := by
    simp only [child,ge_iff_le,hard,ite_true,raw,tweak.1,tail]
  exact ⟨tweak.2,matchChild,by rw [← matchChild]; exact zero_encoding _ (Nat.mod_lt _ prime_n.pos)⟩

-- On the normal path the public parent bytes enter the transcript,
-- even when Go holds a private parent. Use the serialized tweak and
-- the returned chain code from that one split on both paths.
theorem normal_child (sp : Profile) (d : Nat) (cc pk t chain : Bytes) (i : Nat)
    (small : d < n) (nz : d ≠ 0) (normal : i < 2^31)
    (parent : compressedBytes (accumulate d 105) = some pk)
    (wire : t = be 66 (split sp "hd/normal" [cc,packSEC pk,be 4 i]).1)
    (tail : chain = (split sp "hd/normal" [cc,packSEC pk,be 4 i]).2) :
    let q := accumulate d 105
    let u := num (be 66 (q.x*q.z^(p-2)%p))
    let bit := q.y*q.z^(p-2)%p%2
    let rhs := (((u*u%p + p - 3)%p*u)%p + coeffB)%p
    let root := rhs^(2^519)%p
    let a : Triple := ⟨u,if root%2 = bit then root else (p-root)%p,1⟩
    let pub := compressedBytes (a.sum (accumulate (num t) 105))
    let scalar := (d+num t)%n
    (u < p ∧ bit ≤ 1 ∧ root*root%p = rhs) ∧
    (pub,chain) = (compressedBytes (accumulate scalar 105),
      (split sp "hd/normal" [cc,packSEC pk,be 4 i]).2) ∧
    (pub = none ↔ be 66 scalar = Array.replicate 66 (0 : UInt8)) ∧
    (packSEC pk = pack (base d) → child sp (d,cc) i = (scalar,chain)) ∧
    pk = #[UInt8.ofNat (2+bit)] ++ be 66 (q.x*q.z^(p-2)%p) := by
  intro q u bit rhs root a pub scalar
  obtain ⟨eq,lt⟩ := split_tweak _ _ _ _ wire
  obtain ⟨valid,same,zero⟩ := child_agreement d (num t) small nz lt
  refine ⟨valid,Prod.ext same tail,zero.trans (zero_encoding _ (Nat.mod_lt _ prime_n.pos)).symm,?_,?_⟩
  · intro oracle
    have low := Nat.not_le_of_lt normal
    simp only [child,ge_iff_le,low,ite_false,← oracle,scalar,eq,tail]
  · rw [compressedBytes,ite_eq_right (publicKey_correct d small nz).1] at parent
    exact (Option.some.inj parent).symm

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.hardened_child, ``P521.Spec.normal_child] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
