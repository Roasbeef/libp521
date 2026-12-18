import MuSigShare
import DraftRoster

/-!
Program only the weight inputs of one ordered roster. This intermediate
game supplies scalar coefficients. It does not replace the public raw
oracle by canonical encodings of uniform scalars.
-/
namespace P521.Spec.Security.MuSig.Live.RawChallenge.Reservations

open SchnorrCurve
noncomputable section
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

def weightAddress (sp : Profile) (keys : List Bytes) (i : Fin keys.length) :=
  query sp.id 66 "musig/weight" [Triple.keyDigest sp keys,keys.get i]

theorem weight_injective (sp : Profile) (keys : List Bytes) (distinct : keys.Nodup) :
    Function.Injective (weightAddress sp keys) := by
  intro i j eq
  unfold weightAddress query derive at eq
  dsimp only [List.foldl] at eq
  have frameEq := (Array.append_inj eq rfl).2
  have keyEq := (Array.append_inj frameEq (by simp [be])).2
  exact (List.nodup_iff_injective_get.mp distinct) keyEq

def withWeights (sp : Profile) (keys : List Bytes) (w : Fin keys.length → Scalar) :
    Profile := by
  classical
  exact ⟨sp.id, fun address width =>
    if h : ∃ i, weightAddress sp keys i = address then
      ((be 66 (w h.choose).val).extract 0 width) ++ (sp.expand address width).extract 66 width
    else sp.expand address width⟩

theorem digest_unchanged (sp : Profile) (keys : List Bytes) (w : Fin keys.length → Scalar) :
    Triple.keyDigest (withWeights sp keys w) keys = Triple.keyDigest sp keys := by
  unfold Triple.keyDigest
  rw [derive_eq,derive_eq]
  have miss : ¬∃ i, weightAddress sp keys i =
      query sp.id 64 "musig/list" [keys.foldl (· ++ ·) #[]] := by
    rintro ⟨i,h⟩
    have bad := (domain_inj (by decide) (by decide) (by decide) (by decide) h).2
    contradiction
  simp only [withWeights,dite_eq_right miss]

theorem programmed_weight (sp : Profile) (keys : List Bytes) (distinct : keys.Nodup)
    (w : Fin keys.length → Scalar) (i : Fin keys.length) :
    let s := withWeights sp keys w
    (hash s "musig/weight" [Triple.keyDigest s keys,keys.get i] : Scalar) = w i := by
  intro s
  have hit : ∃ j, weightAddress sp keys j = weightAddress sp keys i := ⟨i,rfl⟩
  have eq := weight_injective sp keys distinct hit.choose_spec
  dsimp only [s,hash]
  rw [digest_unchanged,derive_eq]
  change ((num ((withWeights sp keys w).expand (weightAddress sp keys i) 66) % 2^521 % n : Nat) : Scalar) = _
  simp only [withWeights,dite_eq_left hit,eq,Array.extract_eq_empty_of_le (min_le_left 66 _),
    Array.append_empty,Array.extract_eq_self_of_le (show (be 66 (w i).val).size ≤ 66 by simp [be])]
  rw [Triple.num_be _ _ (lt_trans (w i).val_lt (by decide)),
    Nat.mod_eq_of_lt ((w i).val_lt.trans (by decide : n < 2^521)),
    Nat.mod_eq_of_lt (w i).val_lt,
    ZMod.natCast_zmod_val]

end
end P521.Spec.Security.MuSig.Live.RawChallenge.Reservations
