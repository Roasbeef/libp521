import DecodeLoop
import PointEqual

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521

set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2048

def rhsValue (x : Nat) := (((x*x%p + p - 3)%p*x)%p + Spec.coeffB)%p

@[irreducible] def rootValue (x : Nat) := (rhsValue x)^(2^519)%p

def Lifted [GooseExts] (x parity : Nat) (q : point) (ok : Bool) : Prop :=
  let y := rootValue x
  if x < p ∧ parity ≤ 1 ∧ y*y%p = rhsValue x then
    ok = true ∧ PointEncodes q ⟨x,if y%2 = parity then y else (p-y)%p,1⟩
  else ok = false ∧ q = zero_val point

private theorem powerEncodes (a : GoArray w64 9) (v k : Nat)
    (h : a.arr.length = 9 ∧ decodeWords a = v^(2^k)%p) :
    Encodes a (v^(2^k)%p) := Encodes.mod _ _ h

private theorem lowBit (ys : List w64) (n : Nat) (h : Encodes (array.mk 9 ys) n) :
    (W8 (uint.Z (ys[0]?.getD (W64 0) &&& W64 1))).toNat = n%2 := by
  have size : ys.length = 9 := h.len
  have eq : Limbs.valOf ys = n := h.eq
  cases ys with
  | nil => simp at size
  | cons y ys =>
    change y.toNat + W*Limbs.valOf ys = n at eq
    change (W8 (uint.Z (y &&& W64 1))).toNat = n%2
    simp only [W8,uint.Z,BitVec.toNat_and,show (W64 1).toNat = 2^1-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofInt]
    unfold W at eq
    omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

theorem wp_lift (bs : List w8) (len : bs.length = 66) (parity : w8) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (Val (@! github_com.roasbeef.libp521.internal.curve.lift))
        (Val #(array.mk 66 bs))) (Val #parity))
    {{ (q : point) (ok : Bool), RET (PairV #q #ok);
      ⌜Lifted (wideValue bs) parity.toNat q ok⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_decode bs len as %x %ok %parsed
  unfold Parsed at parsed
  split at parsed
  · rename_i canonical
    obtain ⟨rfl,size,value⟩ := parsed
    have hx : Encodes x (wideValue bs) := ⟨size,show decodeWords x < p from value.symm ▸ canonical,value⟩
    wp_auto
    wp_if_destruct
    · have bad : ¬parity.toNat ≤ 1 := by word
      iapply HΦ
      ipureintro
      simp [Lifted,bad]
    · have bit : parity.toNat ≤ 1 := by word
      wp_apply wp_curveB
      wp_method_call
      wp_auto
      wp_apply wp_square_encodes hx as %xx %hxx
      have three : Encodes (array.mk 9 ((List.replicate 9 (zero_val w64)).set 0 (W64 3))) 3 :=
        ⟨rfl,by decide,rfl⟩
      wp_apply wp_sub_encodes hxx three as %v %hv
      wp_apply wp_mul_encodes hv hx as %w %hw
      wp_apply wp_add_encodes hw b_encodes as %rhs %hrhs
      change Encodes rhs (rhsValue (wideValue bs)) at hrhs
      wp_method_call
      wp_auto
      obtain ⟨rs⟩ := rhs
      wp_apply wp_field_squares rs 519 hrhs.len hrhs.small (by decide) as %y %hy
      have heq : Limbs.valOf rs = rhsValue (wideValue bs) := hrhs.eq
      rw [heq] at hy
      have root : Encodes y (rootValue (wideValue bs)) := by
        unfold rootValue
        exact powerEncodes y (rhsValue (wideValue bs)) 519 hy
      wp_method_call
      wp_auto
      wp_apply wp_square_encodes root as %yy %hyy
      haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
        (t := field.ty) (V := field) yy (array.mk 9 rs))
      wp_auto
      by_cases matchRoot : yy = array.mk 9 rs
      · rw [decide_eq_true matchRoot]
        wp_auto
        obtain ⟨ys⟩ := y
        wp_apply readWord y_ptr _ ys (by decide) $$ y as y
        have low := lowBit _ _ root
        have square := (hyy.equal hrhs).mp matchRoot
        have one : Encodes (array.mk 9 ((List.replicate 9 (zero_val w64)).set 0 (W64 1))) 1 :=
          ⟨rfl,by decide,rfl⟩
        by_cases same : W8 (uint.Z (ys[0]?.getD (W64 0) &&& W64 1)) = parity
        · rw [decide_eq_true same]
          wp_auto
          rw [show (↑(9 : Nat) : Int) = 9 by rfl]
          wp_auto
          iapply HΦ
          ipureintro
          rw [same] at low
          unfold Lifted
          rw [ite_eq_left ⟨canonical,bit,square⟩,ite_eq_left low.symm]
          refine ⟨rfl,hx,?_,one⟩
          exact root
        · rw [decide_eq_false same]
          wp_auto
          have zero : Encodes (zero_val field) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
          wp_apply wp_sub_encodes zero root as %ny %hne
          have flip : rootValue (wideValue bs)%2 ≠ parity.toNat :=
            fun e => same (BitVec.eq_of_toNat_eq (low.trans e))
          iapply HΦ
          ipureintro
          unfold Lifted
          rw [ite_eq_left ⟨canonical,bit,square⟩,ite_eq_right flip]
          exact ⟨rfl,hx,hne,one⟩
      · rw [decide_eq_false matchRoot]
        wp_auto
        iapply HΦ
        ipureintro
        unfold Lifted
        rw [ite_eq_right (fun h => matchRoot ((hyy.equal hrhs).mpr h.2.2))]
        exact ⟨rfl,rfl⟩
  · rename_i bad
    obtain ⟨rfl,_⟩ := parsed
    wp_auto
    iapply HΦ
    ipureintro
    unfold Lifted
    rw [ite_eq_right (fun h => bad h.1)]
    exact ⟨rfl,rfl⟩

end
end Perennial
