import MultiScalar
import Prepare


namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

variable [GooseExts]



abbrev Coefficient := GoArray w8 66

def validRow (row : Equation) := ∃ model, RowEncodes row model

-- Each row contributes its nonce with coefficient a and its public
-- key with coefficient a times the challenge modulo the group order.
def weightedTerms (xs : List (Equation × Coefficient)) :=
  xs.flatMap fun (e,w) =>
    [(e.nonce', wideValue w.arr), (e.key', wideValue w.arr * decodeWords e.challenge' % n)]

def weightedTotal (xs : List (Equation × Coefficient)) :=
  xs.foldl (fun acc (e,w) => (acc + wideValue w.arr * decodeWords e.response' % n) % n) 0

def BatchResult (rs : List Equation) (ws : List Coefficient) (ok : Bool) :=
  if rs = [] ∨ rs.length ≠ ws.length then ok = false
  else if ∀ w ∈ ws, 0 < wideValue w.arr ∧ wideValue w.arr < n then
    ∃ ts : List term, (∀ t ∈ ts, termValid t) ∧
      ts.map (fun t => (t.p',decodeWords t.k')) = weightedTerms (rs.zip ws) ∧
      let a := Triple.accumulate (weightedTotal (rs.zip ws)) 105
      let b := scanTerms ts 131
      ok = decide (Triple.mul a.x b.z = Triple.mul b.x a.z ∧ Triple.mul a.y b.z = Triple.mul b.y a.z)
  else ok = false

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]



variable [go.IsStrictlyComparable scalar.ty scalar]

theorem wp_checkBatch (rows weights : GoSlice) (rs : List Equation) (ws : List Coefficient)
    (valid : ∀ r ∈ rs, validRow r) (width : ∀ w ∈ ws, w.arr.length = 66)
    (room : rs.length < 2^62) :
    {{ curveReady (GF := GF) ∗ rows ↦* rs ∗ weights ↦* ws }}
      (App (App (Val (@! CheckBatchNonConst)) (Val #rows)) (Val #weights))
    {{ (ok : Bool), RET #ok; rows ↦* rs ∗ weights ↦* ws ∗ ⌜BatchResult rs ws ok⌝ }} := by
  wp_start as ⟨#ready,input,coeffs⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  ihave %rd := ownSlice_len _ _ _ $$ input
  ihave %wd := ownSlice_len _ _ _ $$ coeffs
  wp_auto
  wp_if_destruct
  · have empty : rs = [] := List.length_eq_zero_iff.mp (by word)
    iapply HΦ
    iframe
    ipureintro
    simp [BatchResult,empty]
  have ne : rs ≠ [] := by intro empty; subst rs; simp at rd; word
  wp_if_destruct
  rotate_left
  · have diff : rs.length ≠ ws.length := by word
    iapply HΦ
    iframe
    ipureintro
    simp [BatchResult,diff]
  have same : rs.length = ws.length := by word
  wp_apply wp_slice_make3 (V := term) (W64 0) (W64 2 * rows.len) (by word) as %buf ⟨data,cap,-⟩
  rename_i slot
  irename : (slot ↦ zero_val w64 : IProp GF) => cursor
  let zs := rs.zip ws
  -- The scalar accumulator and term list cover the same prefix.
  -- Each accepted coefficient is nonzero and strictly below n.
  ihave HI : iprop(∃ (j k : w64) (prev : Equation) (acc : scalar) (sl : GoSlice) (ts : List term),
      "i" ∷ i_ptr ↦ j ∗ "cursor" ∷ slot ↦ k ∗ "row" ∷ row_ptr ↦ prev ∗
      "sum" ∷ sum_ptr ↦ acc ∗ "terms" ∷ terms_ptr ↦ sl ∗ "data" ∷ sl ↦* ts ∗
      "cap" ∷ ownSliceCap term sl (DFrac.own 1) ∗
      "%bounds" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (rs.length : Int)⌝ ∗
      "%canonical" ∷ ⌜CanonicalScalar acc⌝ ∗
      "%total" ∷ ⌜decodeWords acc = weightedTotal (zs.take (sint.nat j))⌝ ∗
      "%entries" ∷ ⌜∀ t ∈ ts, termValid t⌝ ∗
      "%model" ∷ ⌜ts.map (fun t => (t.p',decodeWords t.k')) = weightedTerms (zs.take (sint.nat j))⌝ ∗
      "%checked" ∷ ⌜∀ i, i < sint.nat j → ∀ w, ws[i]? = some w →
        0 < wideValue w.arr ∧ wideValue w.arr < n⌝)
      $$ [- HΦ input coeffs «$res0» weights]
  · iexists (W64 0),_,_,(zero_val scalar),buf,([] : List term)
    iframe
    ipureintro
    exact ⟨⟨by word,by word⟩,⟨rfl,by change 0 < n; decide⟩,rfl,
      by simp,rfl,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  wp_for HI
  wp_if_destruct
  · have within : sint.nat j < rs.length := by word
    have withinW : sint.nat j < ws.length := by omega
    let e := rs[sint.nat j]
    let w := ws[sint.nat j]
    have er : rs[sint.nat j]? = some e := List.getElem?_eq_getElem within
    have wr : ws[sint.nat j]? = some w := List.getElem?_eq_getElem withinW
    obtain ⟨m,hk,hn,hz,he,_,_⟩ := valid e (List.getElem_mem within)
    simp only [ite_eq_left (And.intro bounds.1 Hif)]
    wp_apply wp_load_slice_index rows _ rs (DFrac.own 1) e bounds.1 $$ [input] as input
    · iframe; ipureintro; exact er
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z weights.len by word)]
    wp_apply wp_load_slice_index weights _ ws (DFrac.own 1) w bounds.1 $$ [coeffs] as coeffs
    · iframe; ipureintro; exact wr
    wp_apply wp_parseScalar w.arr (width w (List.getElem_mem withinW)) as %a %ok %parsed
    have fail (bad : ¬(0 < wideValue w.arr ∧ wideValue w.arr < n)) : BatchResult rs ws false := by
      have invalid : ¬∀ y ∈ ws, 0 < wideValue y.arr ∧ wideValue y.arr < n :=
        fun h => bad (h w (List.getElem_mem withinW))
      simp [BatchResult,invalid]
    unfold Parsed at parsed
    split at parsed
    rotate_left
    · rename_i invalid
      obtain ⟨rfl,_⟩ := parsed
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      exact fail (fun h => invalid h.2)
    rename_i small
    obtain ⟨rfl,al,av⟩ := parsed
    have ha : Encodes a (wideValue w.arr) :=
      ⟨al,by change decodeWords a < p; rw [av]; exact Nat.lt_trans small (by decide),av⟩
    have zero : Encodes (zero_val scalar) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
    haveI cmp := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
      (t := scalar.ty) (V := scalar) a (zero_val scalar))
    wp_auto
    wp_if_destruct
    · have invalid := (ha.equal zero).mp rfl
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      exact fail (by omega)
    have nz := mt (ha.equal zero).mpr Hif
    clear cmp
    ihave %nn := typedPointsto_not_null _ _ _ $$ row
    iStructNamed row
    have sm : Limbs.valOf a.arr < n := by change decodeWords a < n; rwa [av]
    wp_method_call
    wp_auto
    wp_apply wp_scalar_mul a.arr e.response'.arr al hz.1 sm hz.2 as %prod %hp
    wp_method_call
    wp_auto
    have limit : Limbs.valOf acc.arr + Limbs.valOf prod.arr < 2*n := by
      have lhs : Limbs.valOf acc.arr < n := canonical.2
      have rhs : Limbs.valOf prod.arr < n := by
        change decodeWords prod < n
        rw [hp.2]
        exact Nat.mod_lt _ (by decide)
      omega
    wp_apply wp_scalar_add acc.arr prod.arr canonical.1 hp.1 limit as %hs
    let first := term.mk e.nonce' a
    wp_apply wp_slice_literal (V := term) (t := term.ty) [first]
    isplitr
    · ipureintro; rfl
    iintro %r1 ⟨one,-⟩
    wp_auto
    wp_apply wp_slice_append (st := go.SliceType term.ty) sl ts _ [first] (DFrac.own 1)
      $$ [$data $cap $one] as %mid ⟨data,cap,-⟩
    wp_method_call
    wp_auto
    wp_apply wp_scalar_mul a.arr e.challenge'.arr al he.1 sm he.2 as %c %hc
    let second := term.mk e.key' c
    wp_apply wp_slice_literal (V := term) (t := term.ty) [second]
    isplitr
    · ipureintro; rfl
    iintro %r2 ⟨two,-⟩
    wp_auto
    wp_apply wp_slice_append (st := go.SliceType term.ty) mid _ _ [second] (DFrac.own 1)
      $$ [$data $cap $two] as %out ⟨data,cap,-⟩
    wp_for_post
    iframe
    iexists (j + W64 1),j,e,(array.mk 9 (Limbs.scalarAdd acc.arr prod.arr)),out,
      (ts ++ [first] ++ [second])
    iframe
    isplitl [key nonce response challenge]
    · iapply typedPointsto_combine _ _ _ nn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    have atPair : zs[sint.nat j]? = some (e,w) := by
      have idx : sint.nat j < zs.length := by simp [zs,same,withinW]
      rw [List.getElem?_eq_getElem idx]
      simp [zs,List.getElem_zip,e,w]
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word,List.take_add_one,atPair]
    have prodVal : decodeWords prod = wideValue w.arr * decodeWords e.response' % n := by
      rw [← av]; exact hp.2
    have cVal : decodeWords c = wideValue w.arr * decodeWords e.challenge' % n := by
      rw [← av]; exact hc.2
    have coord (q : point) (u : Triple) (h : PointEncodes q u) (k : scalar)
        (hk : CanonicalScalar k) : termValid (term.mk q k) := by
      refine ⟨?_,hk⟩
      have eq : termPoint (term.mk q k) = u := by
        obtain ⟨x,y,z⟩ := u
        have hx : decodeWords q.x' = x := h.1.eq
        have hy : decodeWords q.y' = y := h.2.1.eq
        have hz : decodeWords q.z' = z := h.2.2.eq
        simp [termPoint,hx,hy,hz]
      rwa [eq]
    refine ⟨by word,⟨hs.1,?_⟩,?_,?_,?_,?_⟩
    · change Limbs.valOf (Limbs.scalarAdd acc.arr prod.arr) < n
      rw [hs.2]; exact Nat.mod_lt _ (by decide)
    · unfold weightedTotal at *
      rw [List.foldl_append]
      change Limbs.valOf (Limbs.scalarAdd acc.arr prod.arr) =
        (List.foldl _ 0 (zs.take (sint.nat j)) + wideValue w.arr * decodeWords e.response' % n) % n
      rw [hs.2,← total,← prodVal]
      rfl
    · intro x mem
      simp only [List.mem_append,List.mem_singleton] at mem
      rcases mem with (mem | rfl) | rfl
      · exact entries _ mem
      · exact coord _ _ hn a ⟨al,sm⟩
      · exact coord _ _ hk c ⟨hc.1,by rw [cVal]; exact Nat.mod_lt _ (by decide)⟩
    · simp only [List.map_append,model]
      simp [weightedTerms,first,second,av,cVal]
    · intro idx lt y slot
      by_cases last : idx = sint.nat j
      · subst idx
        rw [wr] at slot
        obtain rfl := Option.some.inj slot
        exact ⟨by omega,small⟩
      exact checked idx (by omega) y slot
  have done : sint.nat j = rs.length := by word
  have used : ∀ w ∈ ws, 0 < wideValue w.arr ∧ wideValue w.arr < n := by
    intro w mem
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    exact checked i (by omega) _ (List.getElem?_eq_getElem hi)
  have length : sint.nat j = zs.length := by simp [zs,done,same]
  rw [length,List.take_length] at model total
  wp_apply wp_multiScalar sl ts entries $$ [$data] as %right ⟨-,%hr⟩
  wp_apply wp_mulBase_ready acc.arr canonical.1 $$ ready as %left %hl
  have lhs : PointEncodes left (Triple.accumulate (weightedTotal (rs.zip ws)) 105) := by
    unfold zs at total
    rw [← total]
    exact hl
  -- Compare the two points without unfolding the window recurrences.
  generalize lhsEq : Triple.accumulate (weightedTotal (rs.zip ws)) 105 = aa at lhs
  generalize rhsEq : scanTerms ts 131 = bb at hr
  wp_apply wp_point_equal left right aa bb lhs hr
  iapply HΦ
  iframe
  ipureintro
  unfold BatchResult
  rw [ite_eq_right (not_or.mpr ⟨ne,fun bad => bad same⟩),ite_eq_left used]
  refine ⟨ts,entries,model,?_⟩
  rw [lhsEq,rhsEq]
end
end Perennial
