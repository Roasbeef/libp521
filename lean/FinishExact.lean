import FinishModel
import RoundExact

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem finite_nonce (a : Nat) (small : a < n) :
    (accumulate a 105).z = 0 ↔ a = 0 := by
  constructor
  · intro zero
    by_contra nz
    obtain ⟨live,_⟩ := publicKey_correct a small nz
    exact live zero
  · rintro rfl
    have reduced : (accumulate 0 105).z < p := by
      rw [accumulate]
      exact Nat.mod_lt _ (by decide)
    have rep := mulBase_correct 0 (by decide)
    rw [zero_nsmul] at rep
    have zero : ((accumulate 0 105).z : K) = 0 := (infinity_test rep).mpr rfl
    simpa only [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt reduced,ZMod.val_zero]
      using congrArg ZMod.val zero

-- The packed key and both commitments recover the original scalar multiples.
theorem recovers (bs : Bytes) (d : Nat) (small : d < n)
    (h : packedBytes (accumulate d 105) bs) :
    ∃ q, decoded bs q ∧ represents q.coords (d • generator) := by
  have nz := mt (finite_nonce d small).mpr h.1
  obtain ⟨x,y,ns,eq,enc⟩ := packed_correct d bs small nz h.2
  have ok : Batch.packedPoint bs (d • generator) := by
    rw [enc]
    exact ⟨x,y,ns,eq,(packed_parts x y).1,(packed_parts x y).2.symm⟩
  exact ⟨Batch.packedTriple bs,⟨(Batch.liftable_iff bs).mpr ⟨_,ok⟩,rfl⟩,
    Batch.packed_represents _ _ ok⟩

theorem finish_exact (d k1 k2 b e w : Nat) (out : Option Bytes)
    (secret : d < n) (first : k1 < n) (second : k2 < n)
    (binding : b < n) (trace : finishTrace d k1 k2 b e w out) :
    out = some (be 66 (response ((k1+b*k2)%n) e (w*d))) := by
  obtain ⟨key,u,v,hk,hu,hv,result⟩ := trace
  obtain ⟨q,keyBytes,k⟩ := recovers key d secret hk
  obtain ⟨a,firstBytes,left⟩ := recovers u k1 first hu
  obtain ⟨c,secondBytes,right⟩ := recovers v k2 second hv
  rcases result with ⟨_,ok⟩ | ⟨bad,_⟩
  · exact ok
  · exact False.elim (bad ⟨q,a,c,keyBytes,firstBytes,secondBytes,
      share_accepted _ _ _ _ _ _ _ _ _ k left right binding⟩)

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.finish_exact] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
