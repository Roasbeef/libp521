import Reduce

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 Limbs

-- Express both results of mac as functions of its inputs. This lets
-- successive stores share the same carry expression.
def wordMac (a b t c : w64) : w64 × w64 :=
  let z := a.toNat*b.toNat+t.toNat+c.toNat
  (BitVec.ofNat 64 (z/W), BitVec.ofNat 64 z)

theorem wordMac_eq (a b t c : w64) :
    (wordMac a b t c).2.toNat + W * (wordMac a b t c).1.toNat =
      a.toNat*b.toNat+t.toNat+c.toNat := by
  have h := mac_bound _ _ _ _ a.isLt b.isLt t.isLt c.isLt
  simp only [wordMac,BitVec.toNat_ofNat,W] at *
  omega

-- Only the nine words starting at the current row can be nonzero
-- above the already emitted prefix. The tenth word receives the carry.
def accumulate (x : w64) : List w64 → List w64 → w64 → List w64
  | y::ys, t::ts, c =>
    let z := wordMac x y t c
    z.2 :: accumulate x ys ts z.1
  | _, _, c => [c]

theorem accumulate_eq (x : w64) (ys ts : List w64) (c : w64)
    (len : ys.length = ts.length) :
    (accumulate x ys ts c).length = ys.length+1 ∧
    valOf (accumulate x ys ts c) = x.toNat*valOf ys + valOf ts + c.toNat := by
  induction ys generalizing ts c with
  | nil => cases ts <;> simp_all [accumulate,valOf,value]
  | cons y ys ih =>
    cases ts with
    | nil => simp at len
    | cons t ts =>
      obtain ⟨width,eq⟩ := ih ts (wordMac x y t c).1 (by simpa using len)
      have step := wordMac_eq x y t c
      simp only [accumulate,List.length_cons,width,valOf,List.map_cons,value] at eq ⊢
      rw [eq]
      grind

def rows : List w64 → List w64 → List w64 → List w64
  | [], _, ts => ts
  | x::xs, ys, ts =>
    let z := accumulate x ys ts 0
    z.headD 0 :: rows xs ys z.tail

theorem rows_eq (xs ys ts : List w64) (len : ys.length = ts.length) :
    valOf (rows xs ys ts) = valOf xs*valOf ys + valOf ts := by
  induction xs generalizing ts with
  | nil => simp [rows,valOf,value]
  | cons x xs ih =>
    obtain ⟨width,eq⟩ := accumulate_eq x ys ts 0 len
    rw [rows]
    cases hz : accumulate x ys ts 0 with
    | nil => rw [hz] at width; simp at width
    | cons v vs =>
      rw [hz] at eq width
      have recEq := ih vs (by simp at width; omega)
      simp only [List.headD_cons,List.tail_cons,valOf,List.map_cons,value]
        at recEq eq ⊢
      rw [recEq]
      grind

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_wordMac (a b t c : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (App (App (Val (@! github_com.roasbeef.libp521.internal.curve.mac))
        (Val #a)) (Val #b)) (Val #t)) (Val #c))
    {{ RET (PairV #(wordMac a b t c).1 #(wordMac a b t c).2); True }} := by
  wp_start_folded
  wp_apply wp_mac as %hi %lo %eq
  have h := wordMac_eq a b t c
  unfold W at h
  rw [show hi = (wordMac a b t c).1 by apply BitVec.eq_of_toNat_eq; omega,
      show lo = (wordMac a b t c).2 by apply BitVec.eq_of_toNat_eq; omega]
  wp_end

end
end Perennial
