import HDTrace
import OracleLoop

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

-- The executable child function keeps a zero scalar. Derive rejects
-- that result before publishing either the key or the chain code.
theorem privateTrace_exact (sp : Profile) (bs cc : Bytes) (i : Nat)
    (out : Option (Bytes × Bytes)) (width : bs.size = 66)
    (small : num bs < n) (nz : num bs ≠ 0) (trace : privateTrace sp bs cc i out) :
    let result := child sp (num bs,cc) i
    out = if result.1 = 0 then none else some (be 66 result.1,result.2) := by
  obtain ⟨label,input,path,t,chain,wire,tail,h⟩ := trace
  have valid := split_tweak sp label [cc,if 2^31 ≤ i then input else packSEC input,be 4 i] t wire
  rw [ite_eq_left (And.intro small valid.2)] at h
  obtain ⟨d,rfl,output⟩ := h
  have eq : child sp (num bs,cc) i = ((num bs+num t)%n,chain) := by
    unfold privateInput at path
    split at path
    · rename_i hard
      obtain ⟨rfl,eq⟩ := path
      subst input
      simp only [ite_eq_left hard] at wire tail
      exact (hardened_child sp bs cc t chain i width hard wire tail).2.1.symm
    · rename_i low
      obtain ⟨rfl,finite,bytes⟩ := path
      simp only [ite_eq_right low] at wire tail
      apply normal_agreement sp (num bs) cc input t chain i small nz
        (Nat.lt_of_not_ge low) _ wire tail
      rw [compressedBytes,ite_eq_right finite,bytes]
  dsimp only
  rw [eq]
  simpa only [zero_encoding _ (Nat.mod_lt _ prime_n.pos)] using output

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.privateTrace_exact] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
