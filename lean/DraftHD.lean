import DraftVerify
import HDTotal

namespace P521.Spec
open WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem unpack_sec (x y : K) (h : curve.Nonsingular x y) :
    let q := affinePoint (.some x y h)
    unpackSEC (sec q) = some q := by
  let tag : UInt8 := 2+(y.val%2).toUInt8
  let bs := be 66 x.val
  have bit : y.val%2 = 0 ∨ y.val%2 = 1 := by omega
  have tagOK : (tag.toNat = 2 ∨ tag.toNat = 3) ∧ tag.toNat%2 = y.val%2 := by
    unfold tag
    rcases bit with e | e <;> rw [e] <;> decide
  have width : bs.size = 66 := by simp [bs,be]
  have bytes : (#[tag] ++ bs).size = 67 := by simp [width]
  have firstByte : (#[tag] ++ bs)[0]! = tag := by simp
  have tail : (#[tag] ++ bs).extract 1 67 = bs := by
    rw [show 67 = (#[tag] : Bytes).size+bs.size by simp [width]]
    exact (Array.extract_append_right (as := #[tag]) (bs := bs) (i := bs.size)).trans (by simp)
  have bound : x.val < p := modulus_eq ▸ x.val_lt
  have lift := liftX_recovers bs x y h width (Triple.num_be _ _ (lt_trans bound (by decide)))
  change unpackSEC (#[tag] ++ bs) = _
  simp only [unpackSEC,bytes,firstByte,tagOK.1,tagOK.2,tail,guard_true,pure_bind,lift]
  rfl

theorem unpack_compressed (d : Nat) (small : d < n) (nz : d ≠ 0) :
    unpackSEC (compressed d) = some (base d) := by
  obtain ⟨_,x,y,h,eq,_⟩ := Triple.publicKey_correct d small nz
  rw [compressed,base_affine _ small,eq]
  exact unpack_sec x y h

theorem unpack_base (d : Nat) (small : d < n) (nz : d ≠ 0) :
    unpack (pack (base d)) = some (base d) := by
  obtain ⟨_,x,y,h,eq,_⟩ := Triple.publicKey_correct d small nz
  rw [base_affine _ small,eq]
  exact unpack_pack x y h

theorem normal_sum (d t : Nat) (hd : d < n) (ht : t < n) :
    plus [base d,base t] = base ((d+t)%n) := by
  rw [base_affine _ hd,base_affine _ ht,base_affine _ (Nat.mod_lt _ prime_n.pos),
    public_derivation]
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
    plus_correct [d • generator,t • generator]

theorem normal_child_exact (sp : Profile) (d : Nat) (cc : Bytes) (i : Nat)
    (small : d < n) (nz : d ≠ 0) (low : i < 2^31) :
    publicChild sp (neuter (d,cc)) i = (privateChild sp (d,cc) i).map neuter := by
  let node := split sp "hd/normal" [cc,pack (base d),be 4 i]
  let k := (d+node.1)%n
  have bound : node.1 < n := Nat.mod_lt _ prime_n.pos
  have high : i < 2^32 := lt_trans low (by decide)
  have next : child sp (d,cc) i = (k,node.2) := by
    simp only [child,ite_eq_right (Nat.not_le.mpr low)]
    rfl
  simp only [neuter,publicChild,privateChild,low,high,next,guard_true,pure_bind,
    unpack_compressed d small nz]
  change (do
    guard ((plus [base d,base node.1]).z ≠ 0)
    return (sec (plus [base d,base node.1]),node.2)) =
    (do
      guard (k ≠ 0)
      return (k,node.2) : Option HD.Node).map neuter
  rw [normal_sum _ _ small bound]
  have finite : (base k).z ≠ 0 ↔ k ≠ 0 := by
    by_cases zero : k = 0
    · rw [zero,base_infinity 0 (by decide) (zero_nsmul _)]
    obtain ⟨_,x,y,h,eq,_⟩ := Triple.publicKey_correct k (Nat.mod_lt _ prime_n.pos) zero
    rw [base_affine _ (Nat.mod_lt _ prime_n.pos),eq]
    simp [affinePoint,zero]
  unfold guard
  by_cases zero : k = 0
  · rw [ite_eq_right (mt finite.mp (not_not.mpr zero)),ite_eq_right (not_not.mpr zero)]
    rfl
  rw [ite_eq_left (finite.mpr zero),ite_eq_left zero]
  rfl

-- The executable walk retains the index at which the first child
-- fails. Mapping neuter over Except preserves precisely that error.
theorem normal_walk_exact (sp : Profile) (parent : HD.Node) (path : List Nat)
    (good : HD.valid parent) (normal : ∀ i ∈ path, i < 2^31) :
    walk (publicChild sp) (neuter parent) path =
      (walk (privateChild sp) parent path).map neuter := by
  induction path generalizing parent with
  | nil => rfl
  | cons i tail ih =>
    have low := normal i (by simp)
    rw [walk,walk,normal_child_exact sp parent.1 parent.2 i good.1 good.2 low]
    cases step : privateChild sp parent i with
    | none => rfl
    | some next =>
      have valid : HD.valid next := by
        have width : i < 2^32 := lt_trans low (by decide)
        simp only [privateChild,width,guard_true,pure_bind] at step
        unfold guard at step
        split at step
        · rename_i nz
          have eq : child sp parent i = next := Option.some.inj step
          rw [← eq]
          exact ⟨Nat.mod_lt _ prime_n.pos,nz⟩
        contradiction
      exact ih next valid (fun j hj => normal j (by simp [hj]))

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.unpack_sec, ``P521.Spec.unpack_compressed, ``P521.Spec.normal_sum,
      ``P521.Spec.normal_child_exact, ``P521.Spec.normal_walk_exact] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
