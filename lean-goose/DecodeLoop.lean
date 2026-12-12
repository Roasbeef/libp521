import DecodeValue

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open encoding.binary
open github_com.roasbeef.libp521.internal.curve

set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

-- The decoder initializes the high word before filling the low words.
private def partialWords (bs : List w8) (top : w64) (i : Nat) :=
  array.mk 9 (readLimbs bs i ++ (List.replicate (8-i) (zero_val w64) ++ [top]))

private theorem nextWord (bs : List w8) (top : w64) (i : Nat) (hi : i < 8) :
    (partialWords bs top i).arr.set i (leToU64 ((bs.drop (58-8*i)).take 8).reverse) =
      (partialWords bs top (i+1)).arr := by
  simp only [partialWords,readLimbs.eq_2,List.append_assoc,List.singleton_append]
  rw [List.set_append_right i _ (by simp [readLimbs_length]),readLimbs_length,Nat.sub_self,
    show 8-i = (8-(i+1))+1 by omega,List.replicate_succ,List.cons_append,List.set_cons_zero]

def Parsed (v bound : Nat) (r : GoArray w64 9) (ok : Bool) : Prop :=
  if v < bound then ok = true ∧ r.arr.length = 9 ∧ decodeWords r = v
  else ok = false ∧ r = zero_val (GoArray w64 9)

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

private abbrev inputSlice (l : Loc) := slice.mk l (W64 66) (W64 66)

theorem wp_decode (bs : List w8) (len : bs.length = 66)
    [go.IsStrictlyComparable field.ty field] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! decode)) (Val #(array.mk 66 bs)))
    {{ (r : GoArray w64 9) (ok : Bool), RET (PairV #r #ok);
      ⌜Parsed (wideValue bs) P521.p r ok⌝ }} := by
  obtain ⟨a,b,rest,eq⟩ : ∃ a b rest, bs = a :: b :: rest := by
    match bs,len with | a::b::rest,_ => exact ⟨_,_,_,rfl⟩
  wp_start
  wp_auto
  ihave buf := slice_array in_ptr 66 (array.mk 66 bs) (by simp [len]) $$ «in»
  have limit : 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) ≤ 66 := by decide
  icases (ownSlice_split_all (W64 2) (inputSlice in_ptr) (DFrac.own 1) bs limit).1
    $$ buf with ⟨top,tail⟩
  have frontEq : bs.take (sint.nat (W64 2)) = [a,b] := by rw [eq]; rfl
  rw [frontEq]
  let front := slice.slice (inputSlice in_ptr) w8 (W64 0) (W64 2)
  ihave pre : (isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗
      front ↦* [a,b]) $$ [top]
  · isplitr
    · iPkgInit
    iexact top
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) in_ptr) (W64 2 - W64 0)
      (W64 66 - W64 0) = front by rfl]
  wp_apply wp_global_read16 front a b $$ pre as top
  ihave buf : (inputSlice in_ptr ↦* bs : IProp GF) $$ [top tail]
  · iapply (ownSlice_split_all (W64 2) (inputSlice in_ptr) (DFrac.own 1) bs limit).2
    rw [frontEq]
    iframe
  wp_apply writeWord x_ptr (sint.Z (W64 8)) _ _ (by decide) $$ x as x
  let hi := W64 (uint.Z (readShort a b))
  ihave HI : (∃ (i : Nat),
      "%Hi" ∷ ⌜i ≤ 8⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "x" ∷ x_ptr ↦ partialWords bs hi i ∗
      "buf" ∷ inputSlice in_ptr ↦* bs) $$ [i x buf]
  · iexists 0
    iframe
    ipureintro
    decide
  wp_for HI
  wp_if_destruct
  · have lt : i < 8 := by word
    have idx : sint.Z (W64 ↑i) = (i : Int) := by word
    have range : 0 ≤ sint.Z (W64 ↑i) ∧ sint.Z (W64 ↑i) < 9 := by word
    let k := W64 58 - W64 8 * W64 ↑i
    have off : sint.nat k = 58-8*i := by unfold k; word
    have bound : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 66 := by
      unfold k
      word
    rw [ite_eq_left bound]
    wp_auto
    let suffix := bs.drop (58-8*i)
    have size : (suffix.take 8).length = 8 := by simp [suffix,len]; omega
    icases (ownSlice_split_all k (inputSlice in_ptr) (DFrac.own 1) bs
      ⟨bound.1,bound.2.1⟩).1 $$ buf with ⟨L,R⟩
    let dest := slice.slice (inputSlice in_ptr) w8 k (W64 66)
    ihave pre : (isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗
        dest ↦* (suffix.take 8 ++ suffix.drop 8)) $$ [R]
    · isplitr
      · iPkgInit
      rw [List.take_append_drop,← show bs.drop (sint.nat k) = suffix by rw [off]]
      iexact R
    rw [show slice.mk (arrayIndexRef w8 (sint.Z k) in_ptr) (W64 66-k) (W64 66-k) = dest by rfl]
    wp_apply wp_BigEndian_Uint64 dest _ (DFrac.own 1) _ size $$ pre as R
    ihave buf : (inputSlice in_ptr ↦* bs : IProp GF) $$ [L R]
    · iapply (ownSlice_split_all k (inputSlice in_ptr) (DFrac.own 1) bs ⟨bound.1,bound.2.1⟩).2
      rw [List.take_append_drop,← show bs.drop (sint.nat k) = suffix by rw [off]]
      iframe
    rw [ite_eq_left range]
    wp_apply writeWord x_ptr _ (partialWords bs hi i).arr _ range $$ x as x
    have step := nextWord bs hi i lt
    simp only [partialWords] at step
    unfold suffix
    rw [idx,Int.toNat_natCast,step]
    wp_for_post
    iframe
    iexists (i+1)
    rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word]
    iframe
    ipureintro
    omega
  · have done : i = 8 := by word
    subst i
    wp_apply readWord x_ptr _ (partialWords bs hi 8).arr (by decide) $$ x as x
    have length := readLimbs_length bs 8
    have high : (readLimbs bs 8 ++ (List.replicate (8-8) (zero_val w64) ++ [hi]))[8]?.getD
        (W64 0) = hi := by
      rw [List.getElem?_append_right (by omega),length]
      rfl
    have value : Limbs.valOf (readLimbs bs 8 ++ [hi]) = wideValue bs := by
      rw [eq]
      exact read_value a b rest (by simp [eq] at len; omega)
    have good := canonical_words _ hi length
    rw [value] at good
    rw [high]
    wp_if_destruct
    · have invalid : ¬wideValue bs < P521.p := by
        rw [← good]
        intro h
        word
      iapply HΦ
      ipureintro
      rw [Parsed,ite_eq_right invalid]
      exact ⟨rfl,rfl⟩
    · have small : hi.toNat ≤ 511 := by word
      haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
        (t := field.ty) (V := field)
        (array.mk 9 (readLimbs bs 8 ++ (List.replicate (8-8) (zero_val w64) ++ [hi])))
        primeWords)
      wp_apply wp_prime
      wp_if_destruct
      · have invalid : ¬wideValue bs < P521.p := fun h => (good.mpr h).2 Hif
        iapply HΦ
        ipureintro
        rw [Parsed,ite_eq_right invalid]
        exact ⟨rfl,rfl⟩
      · iapply HΦ
        ipureintro
        rw [Parsed,ite_eq_left (good.mp ⟨small,Hif⟩)]
        exact ⟨rfl,by simp [length],value⟩

end
end Perennial
