import Perennial.Golang.Theory.IfJoin
import CheckPartial
import Compressed

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

variable [GooseExts]


def termPoint (t : term) : Triple :=
  ⟨decodeWords t.p'.x',decodeWords t.p'.y',decodeWords t.p'.z'⟩

def termValid (t : term) := PointEncodes t.p' (termPoint t) ∧ CanonicalScalar t.k'

abbrev Piles := Nat → Option Triple

-- An unused bucket is distinct from a bucket whose sum is infinity.
def deposit (j : Nat) (b : Piles) (t : term) : Piles :=
  let digit := decodeWords t.k' / 16^j % 16
  fun i => if digit = 0 ∨ digit ≠ i then b i else
    some (match b i with
    | none => termPoint t
    | some q => q.sum (termPoint t))

def piles (j : Nat) (xs : List term) : Piles :=
  xs.foldl (deposit j) (fun _ => none)

def bucketRep (flags : List Bool) (pts : List point) (b : Piles) :=
  flags.length = 16 ∧ pts.length = 16 ∧ ∀ d, d < 16 →
    match b d with
    | none => flags[d]? = some false
    | some q => flags[d]? = some true ∧ PointEncodes (pts[d]?.getD identityPoint) q

private theorem deposit_rep {flags : List Bool} {pts : List point} {b : Piles}
    (rep : bucketRep flags pts b) (item : term) (j d : Nat)
    (dig : d = decodeWords item.k' / 16^j % 16) (nz : d ≠ 0) (small : d < 16)
    (q : point) (hq : PointEncodes q (match b d with
      | none => termPoint item
      | some prev => prev.sum (termPoint item))) :
    bucketRep (flags.set d true) (pts.set d q) (deposit j b item) := by
  refine ⟨by simp [rep.1],by simp [rep.2.1],?_⟩
  intro i hi
  by_cases eq : d = i
  · subst i
    simpa [deposit,← dig,nz,List.getElem?_set,rep.1,rep.2.1,small] using hq
  · simpa [deposit,← dig,eq,List.getElem?_set] using rep.2.2 i hi

-- Descend through buckets 15 to 1. The running sum includes each
-- occupied bucket from its own index down through the last addition.
def descend (b : Piles) (start : Triple) : Nat → Triple × Triple
  | 0 => (⟨0,1,0⟩, start)
  | i+1 =>
    let (running,acc) := descend b start i
    let next := match b (15-i) with
      | none => running
      | some q => running.sum q
    (next,if next.z = 0 then acc else acc.sum next)

def windowStart (j : Nat) (q : Triple) :=
  if j = 130 then q else q.twice.twice.twice.twice

def scanTerms (xs : List term) : Nat → Triple
  | 0 => ⟨0,1,0⟩
  | i+1 => (descend (piles (130-i) xs) (windowStart (130-i) (scanTerms xs i)) 15).2

private theorem identityRep : PointEncodes identityPoint ⟨0,1,0⟩ :=
  ⟨⟨rfl,by exact (by decide : 0 < p),rfl⟩,⟨rfl,by exact (by decide : 1 < p),rfl⟩,
    ⟨rfl,by exact (by decide : 0 < p),rfl⟩⟩

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]


theorem wp_multiScalar (buf : GoSlice) (xs : List term) (valid : ∀ t ∈ xs, termValid t) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗ buf ↦* xs }}
      (App (Val (@! multiScalarNonConst)) (Val #buf))
    {{ (q : point), RET #q; buf ↦* xs ∗ ⌜PointEncodes q (scanTerms xs 131)⌝ }} := by
  wp_start as data
  ihave %dims := ownSlice_len _ _ _ $$ data
  wp_auto
  wp_apply wp_infinity
  rw [← identityPoint.eq_def]
  -- With j windows left, bit points to the bottom of the next digit.
  -- The signed index reaches -4 after processing the low nibble.
  ihave HI : iprop(∃ (j : Nat) (v : point),
      "%Hj" ∷ ⌜j ≤ 131 ∧ PointEncodes v (scanTerms xs (131-j))⌝ ∗
      "bit" ∷ bit_ptr ↦ W64 (4*(j : Int)-4) ∗
      "result" ∷ result_ptr ↦ v) $$ [bit result]
  · iexists 131, identityPoint
    iframe
    ipureintro
    exact ⟨by decide,identityRep⟩
  wp_for HI
  obtain ⟨hj,hv⟩ := Hj
  wp_if_destruct
  rotate_left
  · have h : j = 0 := by word
    subst j
    iapply HΦ
    iframe
    ipureintro
    exact hv
  have pos : j > 0 := by word
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [show W64 (4*↑(j+1 : Nat)-4) = W64 ↑(4*j : Nat) by word]
  let start := windowStart j (scanTerms xs (131-(j+1)))
  wp_if_join (fun ret => (iprop(⌜ret = executeVal⌝ ∗ ∃ q : point,
    result_ptr ↦ q ∗ ⌜PointEncodes q start⌝) : IProp GF)) with [result]
  · isplitr
    · ipureintro; trivial
    iexists v
    iframe
    ipureintro
    simpa only [start,windowStart,ite_eq_left (show j = 130 by word)] using hv
  · wp_method_call
    wp_auto
    wp_apply wp_point_double _ _ hv as %v1 %h1
    wp_apply wp_point_double _ _ h1 as %v2 %h2
    wp_apply wp_point_double _ _ h2 as %v3 %h3
    wp_apply wp_point_double _ _ h3 as %v4 %h4
    isplitr
    · ipureintro; trivial
    iexists v4
    iframe
    ipureintro
    simpa only [start,windowStart,ite_eq_right (show j ≠ 130 by word)] using h4
  iintro %ret ⟨%he,%initial,result,%hi⟩
  subst ret
  wp_auto
  -- The flags and points jointly represent the prefix processed so far.
  -- No condition is needed on a point whose flag is clear.
  ihave HT : iprop(∃ (i : w64) (prev : term) (flags : List Bool) (pts : List point),
      "i" ∷ i_ptr ↦ i ∗ "t" ∷ t_ptr ↦ prev ∗
      "used" ∷ used_ptr ↦ array.mk 16 flags ∗ "buckets" ∷ buckets_ptr ↦ array.mk 16 pts ∗
      "%bounds" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ (xs.length : Int)⌝ ∗
      "%rep" ∷ ⌜bucketRep flags pts (piles j (xs.take (sint.nat i)))⌝) $$ [i t used buckets]
  · iexists (W64 0), (zero_val term), (List.replicate 16 false), (List.replicate 16 (zero_val point))
    rw [show zero_val (GoArray point 16) = array.mk 16 (List.replicate 16 (zero_val point)) by rfl,
      show zero_val (GoArray Bool 16) = array.mk 16 (List.replicate 16 false) by rfl]
    iframe
    ipureintro
    refine ⟨by word,rfl,rfl,?_⟩
    intro d hd
    change (List.replicate 16 false)[d]? = some false
    rw [List.getElem?_replicate,ite_eq_left hd]
  wp_for HT
  wp_if_destruct
  · have less : sint.Z i < sint.Z buf.len := by simpa using Hif
    have within : sint.nat i < xs.length := by word
    let item := xs[sint.nat i]
    have atIndex : xs[sint.nat i]? = some item := List.getElem?_eq_getElem within
    obtain ⟨pt,kl,_⟩ := valid item (List.getElem_mem within)
    simp only [ite_eq_left (And.intro bounds.1 less)]
    wp_apply wp_load_slice_index buf _ xs (DFrac.own 1) item bounds.1 $$ [data] as data
    · iframe; ipureintro; exact atIndex
    ihave %nn := typedPointsto_not_null _ _ _ $$ t
    iStructNamed t
    have wi : (W64 ↑(4*j : Nat)).toNat = 4*j := by word
    obtain ⟨div,rem⟩ := word_position (W64 ↑(4*j : Nat)) (by omega)
    rw [wi] at div rem
    rw [div,ite_eq_left (by omega)]
    wp_apply readWord _ _ _ (by omega) $$ k as k
    have inside : 4*j/64 < item.k'.arr.length := by omega
    rw [Int.toNat_natCast,List.getElem?_eq_getElem inside,Option.getD_some,
      BitVec.ushiftRight_eq',rem]
    let digit := item.k'.arr[4*j/64] >>> (4*j%64) &&& W64 15
    have val : digit.toNat = decodeWords item.k' / 16^j % 16 :=
      windowValue _ _ _ (List.getElem?_eq_getElem inside)
    have small : digit.toNat < 16 := by omega
    let b := piles j (xs.take (sint.nat i))
    have step : piles j (xs.take (sint.nat (i + W64 1))) = deposit j b item := by
      rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word,List.take_add_one,atIndex]
      unfold piles
      rw [List.foldl_append]
      rfl
    wp_if_destruct
    · have skip : digit.toNat = 0 := by change digit = W64 0 at Hif; rw [Hif]; rfl
      have unchanged : deposit j b item = b := by
        funext x
        simp [deposit,← val,skip]
      wp_for_post
      iframe
      iexists (i + W64 1),item,flags,pts
      iframe
      isplitl [p k]
      · iapply typedPointsto_combine _ _ _ nn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ipureintro
      rw [step,unchanged]
      exact ⟨by word,rep⟩
    have nz : digit.toNat ≠ 0 := by
      intro zero
      exact Hif (BitVec.eq_of_toNat_eq zero)
    have idx : sint.Z digit = (digit.toNat : Int) := by word
    rw [idx,ite_eq_left (by omega)]
    have fl : digit.toNat < flags.length := by rw [rep.1]; exact small
    have pl : digit.toNat < pts.length := by rw [rep.2.1]; exact small
    icases array_acc (V := Bool) used_ptr (digit.toNat : Int) _ 16 (array.mk 16 flags)
      flags[digit.toNat] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem fl)
      $$ used with ⟨flag,backF⟩
    icases array_acc (V := point) buckets_ptr (digit.toNat : Int) _ 16 (array.mk 16 pts)
      pts[digit.toNat] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem pl)
      $$ buckets with ⟨slot,backP⟩
    wp_auto
    have h := rep.2.2 digit.toNat small
    change (match b digit.toNat with
      | none => flags[digit.toNat]? = some false
      | some q => flags[digit.toNat]? = some true ∧ PointEncodes (pts[digit.toNat]?.getD identityPoint) q) at h
    rw [List.getElem?_eq_getElem fl,List.getElem?_eq_getElem pl] at h
    change bucketRep flags pts b at rep
    cases current : b digit.toNat
    · rw [current] at h
      have clear : flags[digit.toNat] = false := Option.some.inj h
      rw [clear]
      wp_auto
      rw [idx,ite_eq_left (by omega)]
      wp_auto
      rw [idx,ite_eq_left (by omega)]
      wp_auto
      ispecialize backF $$ flag
      ispecialize backP $$ slot
      wp_for_post
      simp only [Int.toNat_natCast]
      iframe
      iexists (i + W64 1),item,(flags.set digit.toNat true),(pts.set digit.toNat item.p')
      iframe
      isplitl [p k]
      · iapply typedPointsto_combine _ _ _ nn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ipureintro
      rw [step]
      refine ⟨by word,deposit_rep rep item j _ val nz small _ ?_⟩
      rw [current]
      exact pt
    rename_i prevQ
    rw [current] at h
    have set : flags[digit.toNat] = true := Option.some.inj h.1
    rw [set]
    wp_auto
    rw [idx,ite_eq_left (by omega)]
    wp_auto
    wp_method_call
    wp_auto
    have hp : PointEncodes pts[digit.toNat] prevQ := h.2
    wp_apply wp_point_add _ _ _ _ hp pt as %next %hn
    rw [idx,ite_eq_left (by omega)]
    wp_auto
    ispecialize backF $$ flag
    ispecialize backP $$ slot
    wp_for_post
    simp only [Int.toNat_natCast]
    iframe
    iexists (i + W64 1),item,(flags.set digit.toNat true),(pts.set digit.toNat next)
    iframe
    isplitl [p k]
    · iapply typedPointsto_combine _ _ _ nn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    rw [step]
    refine ⟨by word,deposit_rep rep item j _ val nz small _ ?_⟩
    rw [current]
    exact hn
  have stop : ¬ sint.Z i < sint.Z buf.len := by simpa using Hif
  have done : sint.nat i = xs.length := by word
  rw [done,List.take_length] at rep
  wp_apply wp_infinity
  rw [← identityPoint.eq_def]
  let table := piles j xs
  -- Both coordinates of descend are needed. The next iteration reads
  -- the running sum even when it just skipped an addition at infinity.
  ihave HD : iprop(∃ (d : Nat) (run acc : point),
      "d" ∷ d_ptr ↦ W64 d ∗ "running" ∷ running_ptr ↦ run ∗ "result" ∷ result_ptr ↦ acc ∗
      "%bd" ∷ ⌜d ≤ 15⌝ ∗ "%hr" ∷ ⌜PointEncodes run (descend table start (15-d)).1⌝ ∗
      "%ha" ∷ ⌜PointEncodes acc (descend table start (15-d)).2⌝) $$ [d running result]
  · iexists 15,identityPoint,initial
    iframe
    ipureintro
    exact ⟨by decide,identityRep,hi⟩
  wp_for HD
  wp_if_destruct
  rotate_left
  · have nonpos : ¬ sint.Z (W64 0) < sint.Z (W64 d) := by simpa using Hif
    have zero : d = 0 := by word
    subst d
    wp_for_post
    iframe
    iexists j,acc
    rw [show W64 ↑(4*j : Nat) - W64 4 = W64 (4*(j : Int)-4) by word]
    iframe
    ipureintro
    refine ⟨by omega,?_⟩
    rw [show 131-j = 131-(j+1)+1 by omega,scanTerms,show 130-(131-(j+1)) = j by omega]
    exact ha
  have posD : sint.Z (W64 0) < sint.Z (W64 d) := by simpa using Hif
  have hd : 0 < d := by word
  have idx : sint.Z (W64 d) = (d : Int) := by word
  rw [idx,ite_eq_left (by omega)]
  have fl : d < flags.length := by rw [rep.1]; omega
  have pl : d < pts.length := by rw [rep.2.1]; omega
  icases array_acc (V := Bool) used_ptr (d : Int) _ 16 (array.mk 16 flags)
    flags[d] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem fl)
    $$ used with ⟨flag,backF⟩
  wp_auto
  ispecialize backF $$ flag
  simp only [Int.toNat_natCast,List.set_getElem_self]
  let next := match table d with
    | none => (descend table start (15-d)).1
    | some q => (descend table start (15-d)).1.sum q
  have h := rep.2.2 d (by omega)
  rw [List.getElem?_eq_getElem fl,List.getElem?_eq_getElem pl] at h
  generalize hf : flags[d] = usedBit at h ⊢
  wp_if_join (fun ret => (iprop(⌜ret = executeVal⌝ ∗ buckets_ptr ↦ array.mk 16 pts ∗ d_ptr ↦ W64 d ∗
      ∃ q : point, running_ptr ↦ q ∗ ⌜PointEncodes q next⌝) : IProp GF)) with [buckets running d]
  · have empty : table d = none := by
      unfold table
      split at h
      · assumption
      · simp at h
    iframe
    ipureintro
    simpa only [next,empty] using hr
  · obtain ⟨q,used,hq⟩ : ∃ q, table d = some q ∧ PointEncodes pts[d] q := by
      unfold table
      split at h
      · simp at h
      · exact ⟨_,by assumption,h.2⟩
    rw [idx,ite_eq_left (by omega)]
    icases array_acc (V := point) buckets_ptr (d : Int) _ 16 (array.mk 16 pts)
      pts[d] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem pl)
      $$ buckets with ⟨slot,backP⟩
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_point_add _ _ _ _ hr hq as %sum %hs
    ispecialize backP $$ slot
    simp only [Int.toNat_natCast,List.set_getElem_self]
    iframe
    ipureintro
    simpa only [next,used] using hs
  iintro %ret ⟨%he,buckets,d,%cur,running,%hc⟩
  subst ret
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_isInfinity cur
  have zero : Encodes (zero_val field) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
  have eq := hc.2.2.equal zero
  have step : descend table start (15-(d-1)) =
      (next,if next.z = 0 then (descend table start (15-d)).2
        else (descend table start (15-d)).2.sum next) := by
    rw [show 15-(d-1) = 15-d+1 by omega,descend,show 15-(15-d) = d by omega]
  wp_if_destruct
  rotate_left
  · wp_method_call
    wp_auto
    wp_apply wp_point_add _ _ _ _ ha hc as %sum %hs
    wp_for_post
    iframe
    iexists (d-1),cur,sum
    rw [show W64 ↑d - W64 1 = W64 ↑(d-1 : Nat) by word]
    iframe
    ipureintro
    rw [step,ite_eq_right (mt eq.mpr Hif)]
    exact ⟨by omega,hc,hs⟩
  wp_for_post
  iframe
  iexists (d-1),cur,acc
  rw [show W64 ↑d - W64 1 = W64 ↑(d-1 : Nat) by word]
  iframe
  ipureintro
  rw [step,ite_eq_left (eq.mp Hif)]
  exact ⟨by omega,hc,ha⟩
end
end Perennial
