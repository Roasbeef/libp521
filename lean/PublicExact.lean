import PublicTrace
import OracleLoop

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

private theorem prefix_bit (y : Nat) :
    (UInt8.ofNat (2+y%2) - 2).toNat = y%2 := by
  have : y%2 = 0 ∨ y%2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> decide

private theorem finish (q : Triple) (k : Nat) (chain : Bytes) (small : k < n)
    (same : compressedBytes q = compressedBytes (accumulate k 105))
    (zero : compressedBytes q = none ↔ k = 0) :
    withChain q chain = if k = 0 then none else some (compressed k,chain) := by
  by_cases h : k = 0
  · have e := zero.mpr h
    unfold compressedBytes at e
    split at e
    · rename_i inf
      rw [withChain,ite_eq_left inf,ite_eq_left h]
    · contradiction
  · have e := same.trans (compressed_agreement k small h)
    unfold compressedBytes at e
    split at e
    · contradiction
    · rename_i finite
      rw [withChain,ite_eq_right finite,ite_eq_right h,Option.some.inj e]

-- Decode the supplied parent bytes before identifying its tweak.
-- A public child at infinity and a private zero sum fail together.
theorem publicTrace_exact (sp : Profile) (d : Nat) (tag : UInt8) (bs cc : Bytes)
    (i : Nat) (out : Option (Bytes × Bytes)) (small : d < n) (nz : d ≠ 0)
    (lo : i < 2^31) (parent : compressed d = #[tag] ++ bs)
    (trace : publicTrace sp tag bs cc i out) :
    let result := child sp (d,cc) i
    out = if result.1 = 0 then none else some (compressed result.1,result.2) := by
  obtain ⟨t,chain,wire,tail,h⟩ := trace
  have enc := (compressed_agreement d small nz).trans (congrArg some parent)
  have eq := normal_agreement sp d cc _ t chain i small nz lo enc wire tail
  have ht := (split_tweak _ _ _ t wire).2
  have halves := (normal_child sp d cc _ t chain i small nz lo enc wire tail).2.2.2.2
  have parts := congrArg Array.toList halves
  simp only [Array.toList_append,List.cons_append,
    List.nil_append,List.cons.injEq,Array.toList_inj] at parts
  dsimp only at h ⊢
  rw [eq]
  rw [parts.1,parts.2,prefix_bit] at h
  obtain ⟨valid,same,zero⟩ := child_agreement d (num t) small nz ht
  have result := finish _ _ chain (Nat.mod_lt _ prime_n.pos) same zero
  have pass := And.intro valid ht
  simp only [pass,true_and,ite_true] at h
  simp only [result] at h
  exact h

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.publicTrace_exact] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
