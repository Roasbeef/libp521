import DraftHD
import HDTrace

namespace P521.Spec.HD

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

-- Compare the byte test in NewMaster with the scalar test in
-- the draft, including both ways the constructor can fail.
theorem master_exact (sp : Profile) (seed : Bytes) (out : Option Wire)
    (trace : Triple.masterTrace sp seed out) :
    out = (master sp seed).map (wire (be 66)) ∧
      ∀ node, master sp seed = some node → valid node := by
  unfold Triple.masterTrace at trace
  by_cases size : 32 ≤ seed.size ∧ seed.size ≤ 64
  · rw [ite_eq_left size] at trace
    obtain ⟨d,chain,first,last,result⟩ := trace
    obtain ⟨eq,test⟩ := master_valid sp seed d chain first last
    obtain ⟨scalar,small⟩ := split_tweak _ _ _ _ first
    have enc : be 66 (num d) = d := (congrArg (be 66) scalar).trans first.symm
    have derive : master sp seed = (if num d = 0 then none else some (num d,chain)) := by
      by_cases z : num d = 0 <;> simp [master,guard,size,← eq,z]
    rw [derive,result]
    by_cases zero : d = Array.replicate 66 (0 : UInt8)
    · have z : num d = 0 := by
        by_contra nz
        exact test.mp ⟨small,nz⟩ zero
      rw [ite_eq_left zero,ite_eq_left z]
      simp
    have good := test.mpr zero
    simp [zero,good.2,wire,enc,good]
  rw [ite_eq_right size] at trace
  simp [trace,master,guard,size]

-- Feed the exact bytes returned by the constructor into the first
-- private child call. An empty path returns those same bytes.
theorem master_path (sp : Profile) (seed : Bytes) (root : Wire) (path : List Nat)
    (out : Option Wire) (trace : Triple.masterTrace sp seed (some root))
    (indices : ∀ i ∈ path, i < 2^32) (steps : walk (privateStep sp) root path out) :
    out = ((master sp seed).bind fun node => derivePath sp node path).map (wire (be 66)) := by
  obtain ⟨eq,good⟩ := master_exact _ _ _ trace
  cases h : master sp seed with
  | none => simp [h] at eq
  | some parent =>
    rw [h] at eq
    cases Option.some.inj eq
    exact private_path _ _ _ _ (good _ h) indices steps

end P521.Spec.HD

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.HD.master_exact, ``P521.Spec.HD.master_path] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
