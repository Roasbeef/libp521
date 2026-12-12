import DraftRoster
import RoundInputs

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

private theorem recover_point {wire : Bytes} {a : Triple} (h : readsPoint wire a) :
    wire = pack (materialize a) := by
  obtain ⟨tag,bs,rfl,width,parsed⟩ := h
  exact (pack_and_unpack_decoded tag bs a width parsed).1.symm

-- The Go loops keep keys, nonce pairs and shares in separate slices.
-- The draft must assign each coefficient to the same signer.
theorem recover_inputs (sp : Profile) (keys pairs shares : List Bytes) (xs : List RawSigner)
    (inputs : roundInputs sp keys pairs shares xs) :
    keys = keyBytes xs ∧ pairs = xs.map pairBytes ∧ shares = xs.map responseBytes ∧
    coefficients sp keys = xs.map RawSigner.coefficient ∧ (∀ s ∈ xs, s.coefficient ≠ 0) := by
  obtain ⟨kl,pl,sl,slot⟩ := inputs
  have ks : keys = keyBytes xs := by
    apply List.ext_getElem
    · simp [keyBytes,kl]
    intro i hi hx
    obtain ⟨k,_,_,_,hk,_,_,read,_⟩ := slot i (by omega)
    rw [List.getElem?_eq_getElem hi] at hk
    simp only [keyBytes,List.getElem_map,Option.some.inj hk,recover_point read]
  have ps : pairs = xs.map pairBytes := by
    apply List.ext_getElem
    · simp [pl]
    intro i hi hx
    obtain ⟨_,u,v,_,_,hp,_,_,hu,hv,_⟩ := slot i (by omega)
    rw [List.getElem?_eq_getElem hi] at hp
    rw [Option.some.inj hp,recover_point hu,recover_point hv,List.getElem_map,pairBytes]
  have zs : shares = xs.map responseBytes := by
    apply List.ext_getElem
    · simp [sl]
    intro i hi hx
    obtain ⟨_,_,_,z,_,_,hz,_,_,_,width,val,_⟩ := slot i (by omega)
    rw [List.getElem?_eq_getElem hi] at hz
    rw [Option.some.inj hz,List.getElem_map,responseBytes,← val,← width,be_num]
  have coeff : coefficients sp keys = xs.map RawSigner.coefficient := by
    apply List.ext_getElem
    · simp [coefficients,kl]
    intro i hi hx
    have pos : i < keys.length := by simpa [coefficients] using hi
    obtain ⟨k,_,_,_,hk,_,_,_,_,_,_,_,_,eq⟩ := slot i (by omega)
    rw [List.getElem?_eq_getElem pos] at hk
    simp only [coefficients,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,Option.some.inj hk]
    exact eq.symm
  have nz : ∀ s ∈ xs, s.coefficient ≠ 0 := by
    intro s hs
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem hs
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,nonzero,_⟩ := slot i h
    exact nonzero
  exact ⟨ks,ps,zs,coeff,nz⟩

theorem original_combination (sp : Profile) (pk m rx : Bytes) (xs : List RawSigner)
    (keys pairs shares : List Bytes) (b e odd total : Nat)
    (size : 2 ≤ keys.length) (distinct : keys.eraseDups = keys)
    (unique : pairs.eraseDups = pairs)
    (inputs : roundInputs sp keys pairs shares xs)
    (checked : checkedRound sp pk m rx xs b e odd total) :
    (roster sp keys).bind (fun g => combine sp g m pairs shares) =
      some (rx ++ be 66 total) := by
  have kl := inputs.1
  obtain ⟨ks,ps,zs,coeff,nz⟩ := recover_inputs sp keys pairs shares xs inputs
  rw [kl] at size
  subst keys pairs shares
  exact checked_combination sp pk m rx xs b e odd total size distinct coeff nz unique checked

theorem combined_result (sp : Profile) (pk m : Bytes) (keys pairs shares : List Bytes)
    (signature : Bytes) (h : combinedInputs sp pk m keys pairs shares signature) :
    (roster sp keys).bind (fun g => combine sp g m pairs shares) = some signature := by
  obtain ⟨size,distinct,unique,xs,rx,b,e,odd,total,inputs,checked,rfl⟩ := h
  exact original_combination sp pk m rx xs keys pairs shares b e odd total size distinct
    unique inputs checked

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.recover_inputs,
      ``P521.Spec.Triple.original_combination, ``P521.Spec.Triple.combined_result] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
