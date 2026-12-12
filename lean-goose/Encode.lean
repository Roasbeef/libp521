import Wide
import Perennial.Proof.encoding.binary.Results

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open encoding.binary

set_option maxHeartbeats 3000000
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

section
variable [package_sem : encoding.binary.Assumptions]

-- The two high bytes use a 16-bit store. The other eight limbs use
-- the linked 64-bit store from the pinned standard library proofs.
def shortBytes (v : w16) : List w8 := [W8 (uint.Z (v >>> W64 8)),W8 (uint.Z v)]

theorem wp_put16 (be : bigEndian) (b : GoSlice) (x y : w8) (v : w16) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗ b ↦* [x,y] }}
      (App (App (Val (be @!! bigEndian.ty @!! go!"PutUint16")) (Val #b)) (Val #v))
    {{ RET #(); b ↦* shortBytes v }} := by
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ y (by decide) $$ [Hb] with Hb
  · iframe Hb
    ipureintro
    rfl
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb
    ipureintro
    exact (by decide : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < 2)
  wp_auto
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb
    ipureintro
    exact (by decide : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < 2)
  iapply HΦ
  simp only [List.set_cons_succ,List.set_cons_zero,shortBytes]
  iexact Hb

theorem wp_global_put16 (b : GoSlice) (x y : w8) (v : w16) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗ b ↦* [x,y] }}
      (App (App (Val ((globalAddr BigEndian) @!! go.PointerType bigEndian.ty @!! go!"PutUint16"))
        (Val #b)) (Val #v))
    {{ RET #(); b ↦* shortBytes v }} := by
  wp_start as Hb
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hinit := isInit_access $$ Hpkg
  icases Hinit with ⟨-, #Hbe, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hbe
  wp_apply (wp_load_struct_nofields (V := bigEndian) _ Hnn) as -
  wp_apply wp_put16 _ b x y v $$ [$Hb] as Hb
  iapply HΦ $$ Hb
end

open github_com.roasbeef.libp521.internal.curve
variable [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

def bigBytes (xs : List w64) : List w8 :=
  shortBytes (W16 (uint.Z (xs[8]?.getD (W64 0)))) ++
    ((xs.take 8).reverse.flatMap fun w => (u64Le w).reverse)

private abbrev outputSlice (l : Loc) := slice.mk l (W64 66) (W64 66)

omit package_sem in
private theorem joinOutput (l : Loc) (k : w64) (left right : List w8)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ 66) (len : left.length = sint.nat k) :
    (slice.slice (outputSlice l) w8 (W64 0) k ↦* left : IProp GF) ⊢
      slice.slice (outputSlice l) w8 k (W64 66) ↦* right -∗
      outputSlice l ↦* (left ++ right) := by
  iintro L R
  iapply (ownSlice_split_all k (outputSlice l) _ (left ++ right) hk).2
  rw [← len,List.take_left,List.drop_left]
  iframe

private abbrev headBytes (xs : List w64) :=
  shortBytes (W16 (uint.Z (xs[8]?.getD (W64 0))))

private def lowBytes (xs : List w64) (i : Nat) :=
  (xs.take i).reverse.flatMap fun w => (u64Le w).reverse

private def pendingBytes (xs : List w64) (n : Nat) :=
  headBytes xs ++ List.replicate n (zero_val w8)

-- At iteration i the two high bytes and the last 8i bytes are final.
-- The intervening bytes still hold the zero value from allocation.
private def buffer (xs : List w64) (i : Nat) :=
  pendingBytes xs (64-8*i) ++ lowBytes xs i

theorem wp_field_bytes (xs : List w64) (hx : xs.length = 9) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 xs @!! field.ty @!! go!"bytes")) (Val #()))
    {{ RET #(array.mk 66 (bigBytes xs)); True }} := by
  wp_start
  wp_auto
  wp_apply readWord _ _ _ (by decide) $$ x as x
  ihave bs := slice_array out_ptr 66 (zero_val (GoArray w8 66)) (by decide) $$ out
  rw [show (zero_val (GoArray w8 66)).arr = List.replicate 66 (zero_val w8) by rfl]
  icases (ownSlice_split_all (W64 2) (outputSlice out_ptr) (DFrac.own 1)
    (List.replicate 66 (zero_val w8)) (by exact (by decide : 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) ≤ 66))).1 $$ bs with ⟨top,tail⟩
  rw [show List.take (sint.nat (W64 2)) (List.replicate 66 (zero_val w8)) =
      [zero_val w8,zero_val w8] by rfl,
      show List.drop (sint.nat (W64 2)) (List.replicate 66 (zero_val w8)) =
        List.replicate 64 (zero_val w8) by rfl]
  let front := slice.slice (outputSlice out_ptr) w8 (W64 0) (W64 2)
  ihave pre : (isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗
      front ↦* [zero_val w8,zero_val w8]) $$ [top]
  · isplitr
    · iPkgInit
    iexact top
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) out_ptr) (W64 2 - W64 0)
      (W64 66 - W64 0) = front by rfl]
  wp_apply wp_global_put16 front _ _ _ $$ pre as top
  ihave buf := joinOutput out_ptr (W64 2) (headBytes xs) (List.replicate 64 (zero_val w8))
    (by decide) rfl $$ top tail
  ihave HI : (∃ (i : Nat),
      "%Hi" ∷ ⌜i ≤ 8⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "buf" ∷ outputSlice out_ptr ↦* buffer xs i) $$ [i buf]
  · iexists 0
    rw [show buffer xs 0 = headBytes xs ++ List.replicate 64 (zero_val w8) by
      simp [buffer,pendingBytes,lowBytes]]
    iframe
    ipureintro
    decide
  wp_for HI
  wp_if_destruct
  · have idx : sint.Z (W64 ↑i) = (i : Int) := by word
    have range : 0 ≤ sint.Z (W64 ↑i) ∧ sint.Z (W64 ↑i) < 9 := by word
    let k := W64 58 - W64 8 * W64 ↑i
    have off : sint.nat k = 58-8*i := by unfold k; word
    have bound : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 66 := by
      unfold k
      word
    rw [ite_eq_left bound]
    wp_auto
    rw [ite_eq_left range]
    wp_apply readWord _ _ _ range $$ x as x
    -- Borrow the suffix at byte 58-8i. PutUint64 replaces its first
    -- eight bytes and preserves the lower limbs written earlier.
    let left := pendingBytes xs (56-8*i)
    let space := List.replicate 8 (zero_val w8)
    have len : left.length = sint.nat k := by
      rw [off]
      simp only [left,pendingBytes,List.length_append,List.length_replicate,
        show (headBytes xs).length = 2 by rfl]
      word
    have layout : buffer xs i = left ++ (space ++ lowBytes xs i) := by
      unfold buffer left space pendingBytes
      rw [show 64-8*i = (56-8*i)+8 by word,← List.replicate_append_replicate]
      simp only [List.append_assoc]
    rw [layout]
    icases (ownSlice_split_all k (outputSlice out_ptr) (DFrac.own 1)
      (left ++ (space ++ lowBytes xs i)) ⟨bound.1,bound.2.1⟩).1 $$ buf with ⟨L,R⟩
    rw [← len,List.take_left,List.drop_left]
    let dest := slice.slice (outputSlice out_ptr) w8 k (W64 66)
    ihave pre : (isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗
        dest ↦* (space ++ lowBytes xs i)) $$ [R]
    · isplitr
      · iPkgInit
      iexact R
    rw [show slice.mk (arrayIndexRef w8 (sint.Z k) out_ptr) (W64 66-k) (W64 66-k) = dest by rfl,
      idx,Int.toNat_natCast]
    wp_apply wp_BigEndian_PutUint64 dest space (lowBytes xs i) _ rfl $$ pre as R
    ihave buf := joinOutput out_ptr k left _ ⟨bound.1,bound.2.1⟩ len $$ L R
    wp_for_post
    iframe
    iexists (i+1)
    rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word]
    isplit
    · ipureintro
      word
    have inside : i < xs.length := by word
    rw [buffer,show 64-8*(i+1) = 56-8*i by omega,lowBytes.eq_def xs (i+1),
      List.take_succ_eq_append_getElem inside,List.reverse_append,
      List.getElem?_eq_getElem inside,Option.getD_some]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      List.flatMap_cons,lowBytes,left]
    iframe
  · have done : i = 8 := by word
    subst i
    rw [show buffer xs 8 = bigBytes xs by simp [buffer,bigBytes,lowBytes,pendingBytes,headBytes]]
    rw [ownSlice_unseal]
    iunfold ownSliceDef at buf
    icases buf with (h | ⟨out,_⟩)
    · icases h with %h
      have e := congrArg (fun s : GoSlice => s.len) h.1
      exact False.elim ((by decide : W64 66 ≠ W64 0) e)
    wp_auto
    wp_end

theorem wp_scalar_bytes (xs : List w64) (hx : xs.length = 9) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 xs @!! scalar.ty @!! go!"bytes")) (Val #()))
    {{ RET #(array.mk 66 (bigBytes xs)); True }} := by
  wp_start
  wp_auto
  wp_apply wp_field_bytes xs hx
  wp_end

end
end Perennial

namespace Perennial
open P521 Spec
open encoding.binary

set_option exponentiation.threshold 2048

-- Appending the low word to the byte encoding of k gives the encoding
-- of k shifted left by 64 bits plus that word.
private theorem be_chunk (n : Nat) (v : w64) (k : Nat) :
    be (n+8) (v.toNat+2^64*k) = be n k ++ ((u64Le v).reverse.map UInt8.ofBitVec).toArray := by
  have len : (u64Le v).length = 8 := by rw [u64Le_8]; rfl
  apply Array.ext
  · simp [be,len]
  intro i h1 h2
  by_cases hi : i < n
  · rw [Array.getElem_append_left (by simpa [be])]
    simp only [be,Array.getElem_map,Array.getElem_range]
    rw [show 8*(n+8-1-i) = 64 + 8*(n-1-i) by omega,
      Nat.shiftRight_eq_div_pow,Nat.pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt v.isLt,Nat.zero_add,Nat.shiftRight_eq_div_pow]
  · rw [Array.getElem_append_right (by simpa [be] using Nat.le_of_not_lt hi)]
    simp only [be,Array.getElem_map,Array.getElem_range,Array.size_map,Array.size_range,
      List.getElem_toArray,List.getElem_map]
    have h : i < n+8 := by simpa [be] using h1
    have offset : n+8-1-i = 7-(i-n) := by omega
    rw [offset]
    have small : i-n < 8 := by omega
    suffices ∀ j (hj : j < (u64Le v).reverse.length),
        ((v.toNat + 2^64*k) >>> (8*(7-j))).toUInt8 = UInt8.ofBitVec (u64Le v).reverse[j] from
      this (i-n) (by simpa [len])
    intro j hj
    have bound : j < 8 := by simpa [len] using hj
    have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    simp only [u64Le_8,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at *
    rcases cases with h|h|h|h|h|h|h|h <;> subst j <;>
      apply UInt8.toNat_inj.mp <;> simp [uint.Z,W8,Nat.shiftRight_eq_div_pow] <;> omega

-- The expansion transcript encodes every length as one big-endian word.
theorem be_word (v : w64) :
    ((u64Le v).reverse.map UInt8.ofBitVec).toArray = be 8 v.toNat := by
  have h := be_chunk 0 v 0
  rw [show be 0 0 = #[] by simp [be]] at h
  simpa using h.symm

private theorem be_short (v : w64) :
    be 2 v.toNat = ((shortBytes (W16 (uint.Z v))).map UInt8.ofBitVec).toArray := by
  apply Array.ext
  · simp [be,shortBytes]
  intro i h _
  have bound : i < 2 := by simpa [be] using h
  have cases : i=0 ∨ i=1 := by omega
  rcases cases with h|h <;> subst i <;> apply UInt8.toNat_inj.mp <;>
    simp [be,shortBytes,uint.Z,W8,W16,Nat.shiftRight_eq_div_pow] <;> omega

-- All nine words may be arbitrary. Like the Go conversion to uint16,
-- the specification keeps just the low sixteen bits of the top word.
theorem bigBytes_eq (xs : List w64) (hx : xs.length = 9) :
    ((bigBytes xs).map UInt8.ofBitVec).toArray = be 66 (decodeWords (array.mk 9 xs)) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := nine xs hx
  simp only [decodeWords,List.map_cons,List.map_nil,value,W,Nat.mul_zero,Nat.add_zero]
  rw [be_chunk 58,be_chunk 50,be_chunk 42,be_chunk 34,be_chunk 26,be_chunk 18,
    be_chunk 10,be_chunk 2,be_short]
  apply Array.toList_inj.mp
  simp only [bigBytes,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
    List.take_succ_cons,List.take_zero,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
    Array.toList_append,List.append_assoc]

noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- The public wrapper returns the canonical 66-byte residue.
theorem wp_ReduceWide (bs : List w8) (len : bs.length = 98) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! ReduceWide)) (Val #(array.mk 98 bs)))
    {{ (out : GoArray w8 66), RET #out;
        ⌜(out.arr.map UInt8.ofBitVec).toArray = be 66 (wideValue bs % n)⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_reduceWide bs len as %r %h
  obtain ⟨xs⟩ := r
  wp_apply wp_scalar_bytes xs h.1
  iapply HΦ
  ipureintro
  rw [← h.2]
  exact bigBytes_eq xs h.1

end
end Perennial
