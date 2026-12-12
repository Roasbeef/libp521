import FinishModel
import RoundExact

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private theorem prefix_parity (y : Nat) : (UInt8.ofNat (2+y%2) - 2).toNat = y%2 := by
  have bit : y%2 = 0 ∨ y%2 = 1 := by omega
  rcases bit with h | h <;> rw [h] <;> decide

-- Successful compression already excludes a scalar whose multiple
-- is infinity. The encoded prefix then recovers the original sign.
theorem Encoded.recovers (k : Encoded) (d : Nat) (small : d < n) (h : k.fromScalar d) :
    ∃ q, k.reads q ∧ represents q.coords (d • generator) := by
  have reduced : (accumulate d 105).z < p := by
    rw [accumulate]
    exact Nat.mod_lt _ (by decide)
  have bytes := (compressed_correct _ _ reduced
    (mulBase_correct d (lt_trans small (by decide)))).symm.trans ((secBytes_iff _ _).mp h)
  cases eq : d • generator with
  | zero =>
    rw [eq,pointBytes] at bytes
    contradiction
  | some x y ns =>
    rw [eq,pointBytes,Option.some.injEq] at bytes
    have parts := congrArg Array.toList bytes
    simp only [Array.toList_append,List.cons_append,List.nil_append,
      List.cons.injEq,Array.toList_inj] at parts
    obtain ⟨valid,rep⟩ := parent_lift x y ns
    unfold Encoded.reads decoded
    rw [← parts.1,← parts.2,prefix_parity]
    simp only [valid,true_and,rep,exists_eq_left]

theorem finish_exact (d k1 k2 b e w odd : Nat) (out : Option Bytes)
    (secret : d < n) (first : k1 < n) (second : k2 < n)
    (binding : b < n) (bit : odd ≤ 1) (trace : finishTrace d k1 k2 b e w odd out) :
    out = some (be 66 (response (signed ((k1+b*k2)%n) odd) e (w*d))) := by
  obtain ⟨key,u,v,hk,hu,hv,result⟩ := trace
  obtain ⟨q,keyBytes,k⟩ := key.recovers d secret hk
  obtain ⟨a,firstBytes,left⟩ := u.recovers k1 first hu
  obtain ⟨c,secondBytes,right⟩ := v.recovers k2 second hv
  rcases result with ⟨_,ok⟩ | ⟨bad,_⟩
  · exact ok
  · exact False.elim (bad ⟨q,a,c,keyBytes,firstBytes,secondBytes,
      share_accepted _ _ _ _ _ _ _ _ _ _ k left right binding bit⟩)

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.finish_exact] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
