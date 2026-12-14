import AddGenerator
import Challenge
import PackedPoint
import Partial

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 5000

-- A row holds the two lifted points and both scalars before weighting.
structure BatchRow where
  key : Triple
  nonce : Triple
  response : Nat
  challenge : Nat

def prepareRow (sp : Spec.Profile) (pk msg sig : List w8) : Option BatchRow :=
  let x := wideValue pk
  let r := wideValue (sig.take 66)
  let z := wideValue (sig.drop 66)
  if z < n ∧ CanLift (x % 2^527) (x / 2^527) ∧ CanLift (r % 2^527) (r / 2^527) then
    some ⟨liftTriple (x % 2^527) (x / 2^527),liftTriple (r % 2^527) (r / 2^527),
      z,Spec.hash sp "schnorr/challenge"
      [transcriptBytes (sig.take 66),transcriptBytes pk,transcriptBytes msg]⟩
  else none

def RowEncodes [GooseExts] (e : Equation) (row : BatchRow) : Prop :=
  PointEncodes e.key' row.key ∧ PointEncodes e.nonce' row.nonce ∧
  CanonicalScalar e.response' ∧ CanonicalScalar e.challenge' ∧
  decodeWords e.response' = row.response ∧ decodeWords e.challenge' = row.challenge

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

variable [go.IsStrictlyComparable field.ty field]

theorem wp_prepareEquation (pr : github_com.roasbeef.libp521.internal.curve.Profile) (sp : Spec.Profile)
    (pk sig : List w8) (hp : pk.length = 66) (len : sig.length = 132)
    (msg : GoSlice) (m : List w8)
    (hid : transcriptBytes pr.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 98))
    (convert98 : SliceArraySpec (GF := GF) 98)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ curveReady (GF := GF) ∗ msg ↦* m }}
      (App (App (App (Val (pr @!! github_com.roasbeef.libp521.internal.curve.Profile.ty @!! go!"PrepareEquation"))
        (Val #(array.mk 66 pk))) (Val #msg)) (Val #(array.mk 132 sig)))
    {{ (e : Equation) (ok : Bool), RET (PairV #e #ok); msg ↦* m ∗
      ⌜match prepareRow sp pk m sig with
        | none => ok = false ∧ e = zero_val Equation
        | some row => ok = true ∧ RowEncodes e row⌝ }} := by
  wp_start as ⟨#ready,message⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  -- Borrow the halves separately so the scalar check can fail before either lift.
  let src := slice.mk sig_ptr (W64 132) (W64 132)
  ihave data := slice_array sig_ptr 132 (array.mk 132 sig) (by simp [len]) $$ sig
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  icases (ownSlice_split_all (W64 66) src (DFrac.own 1) sig limit).1 $$ data
    with ⟨left,right⟩
  have ln : (sig.take 66).length = 66 := by simp [len]
  have rn : (sig.drop 66).length = 66 := by simp [len]
  rw [show sint.nat (W64 66) = 66 by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) sig_ptr) (W64 132 - W64 66)
      (W64 132 - W64 66) = slice.slice src w8 (W64 66) (W64 132) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) rn $$ right as right
  wp_apply wp_parseScalar _ rn as %z %ok %response
  unfold Parsed at response
  split at response
  case isFalse badZ =>
    obtain ⟨rfl,_⟩ := response
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp [prepareRow,badZ]
  rename_i goodZ
  obtain ⟨rfl,zlen,zval⟩ := response
  wp_auto
  wp_apply wp_parsePacked pk hp convert66 as %key %ok %lifted
  simp only [Lifted] at lifted
  split at lifted
  case isFalse invalid =>
    obtain ⟨rfl,_⟩ := lifted
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp only [prepareRow]
    rw [ite_eq_right (fun h => invalid h.2.1)]
    simp
  rename_i valid
  obtain ⟨rfl,hkey⟩ := lifted
  wp_auto
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) sig_ptr) (W64 66 - W64 0)
      (W64 132 - W64 0) = slice.slice src w8 (W64 0) (W64 66) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) ln $$ left as left
  wp_apply wp_parsePacked _ ln convert66 as %nonce %ok %lifted
  simp only [Lifted] at lifted
  split at lifted
  case isFalse invalid =>
    obtain ⟨rfl,_⟩ := lifted
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp only [prepareRow]
    rw [ite_eq_right (fun h => invalid h.2.2)]
    simp
  rename_i nr
  obtain ⟨rfl,hnonce⟩ := lifted
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_challenge pr sp _ pk ln hp msg m hid primitive convert98
    $$ [$message] as %e ⟨message,%he⟩
  iapply HΦ
  iframe
  ipureintro
  simp only [prepareRow]
  rw [ite_eq_left ⟨goodZ,valid,nr⟩]
  exact ⟨trivial,hkey,hnonce,⟨zlen,by change decodeWords z < n; rw [zval]; exact goodZ⟩,
    ⟨he.1,by change decodeWords e < n; rw [he.2]; exact Nat.mod_lt _ (by decide)⟩,zval,he.2⟩

end
end Perennial
