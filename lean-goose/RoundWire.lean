import RoundModel
import ShareWire

namespace Perennial
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option exponentiation.threshold 2048
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem packed_bytes (q : Triple) (bs : GoArray w8 66) (h : Packed q bs true) :
    Triple.packedBytes q (transcriptBytes bs.arr) := by
  unfold Packed at h
  split at h
  · cases h.1
  exact ⟨by assumption,h.2⟩

variable [GooseExts]

theorem round_trace (sp : Spec.Profile) (g : SigningGroup) (m : List w8)
    (ns : List PublicNonce) (t : round) (h : RoundResult sp g m (sumNonces ns) t true) :
    ∃ a c, sumNonces ns = some (a,c) ∧
      Triple.roundTrace sp (transcriptBytes g.pk'.arr) (transcriptBytes m) a c
        (decodeWords t.b') (decodeWords t.e') (transcriptBytes t.r'.arr) := by
  cases eq : sumNonces ns with
  | none =>
    rw [eq] at h
    cases h.1
  | some pair =>
    obtain ⟨a,c⟩ := pair
    rw [eq] at h
    simp only [RoundResult] at h
    split at h
    · cases h.1
    obtain ⟨aa,cc,first,second,h⟩ := h
    split at h
    · cases h.1
    rename_i finite
    obtain ⟨_,_,binding,rx,_,challenge⟩ := h
    refine ⟨a,c,rfl,_,_,packed_bytes a aa first,packed_bytes c cc second,binding,?_⟩
    rw [binding]
    exact ⟨finite,rx,challenge⟩

-- A failed parse is absorbing. On success both projective sums
-- are folds over the same list of decoded pairs.
theorem nonce_folds (ns : List PublicNonce) (a c : Triple) (h : sumNonces ns = some (a,c)) :
    ∃ pairs : List (Triple × Triple),
      List.Forall₂ (fun p t => readPoint p.First' = some t.1 ∧ readPoint p.Second' = some t.2)
        ns pairs ∧
      a = pairs.foldl (fun q t => q.sum t.1) (⟨0,1,0⟩ : Triple) ∧
      c = pairs.foldl (fun q t => q.sum t.2) (⟨0,1,0⟩ : Triple) := by
  unfold sumNonces at h
  unfold addNonces at h
  generalize readPoint = parse at h ⊢
  let stepNonce := fun (acc : Option (Triple × Triple)) (nonce : PublicNonce) =>
    match acc, parse nonce.First', parse nonce.Second' with
    | some (a,c), some u, some v => some (a.sum u,c.sum v)
    | _, _, _ => none
  generalize (⟨0,1,0⟩ : Triple) = zero at h ⊢
  suffices step : ∀ (xs : List PublicNonce) (l r : Triple),
      xs.foldl stepNonce (some (l,r)) = some (a,c) →
      ∃ pairs : List (Triple × Triple),
        List.Forall₂ (fun p t => parse p.First' = some t.1 ∧ parse p.Second' = some t.2)
          xs pairs ∧ a = pairs.foldl (fun q t => q.sum t.1) l ∧
          c = pairs.foldl (fun q t => q.sum t.2) r by
    exact step ns zero zero h
  have failed : ∀ xs : List PublicNonce, xs.foldl stepNonce none = none := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p xs ih => exact ih
  intro xs
  induction xs with
  | nil =>
    intro l r eq
    simp only [List.foldl_nil,Option.some.injEq,Prod.mk.injEq] at eq
    exact ⟨[],.nil,eq.1.symm,eq.2.symm⟩
  | cons p xs ih =>
    intro l r eq
    rw [List.foldl_cons] at eq
    cases hu : parse p.First' <;> cases hv : parse p.Second' <;>
      simp only [stepNonce,hu,hv,failed,reduceCtorEq] at eq
    rename_i u v
    obtain ⟨pairs,rel,first,second⟩ := ih _ _ eq
    exact ⟨(u,v)::pairs,.cons ⟨hu,hv⟩ rel,first,second⟩

end Perennial
