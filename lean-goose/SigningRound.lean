import CheckPartial
import Compressed

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

variable [GooseExts]

def readPoint (a : GoArray w8 67) : Option Triple :=
  encodedPoint (a.arr.headD 0) a.arr.tail

-- Once a parse fails, no later pair can make this sum valid.
def addNonces (acc : Option (Triple × Triple)) (nonce : PublicNonce) :=
  match acc, readPoint nonce.First', readPoint nonce.Second' with
  | some (a,c), some u, some v => some (a.sum u,c.sum v)
  | _, _, _ => none

def sumNonces (xs : List PublicNonce) :=
  xs.foldl addNonces (some (⟨0,1,0⟩,⟨0,1,0⟩))

-- A session has three ways to fail after the length check. A point
-- can fail to parse, either sum can be infinite, or the binding
-- coefficient can make the combined point infinite.
def RoundResult (sp : Spec.Profile) (g : SigningGroup) (m : List w8)
    (sums : Option (Triple × Triple)) (out : round) (ok : Bool) : Prop :=
  let fail := ok = false ∧ out = zero_val round
  match sums with
  | none => fail
  | some (a,c) =>
    if a.z = 0 ∨ c.z = 0 then fail else
    ∃ aa cc, Compressed a aa true ∧ Compressed c cc true ∧
      let b := Spec.hash sp "musig/binding"
        [transcriptBytes aa.arr,transcriptBytes cc.arr,transcriptBytes g.pk'.arr,transcriptBytes m]
      let q := a.sum (c.scanDigits b 130)
      if q.z = 0 then fail else
      ok = true ∧ out.b'.arr.length = 9 ∧ decodeWords out.b' = b ∧
      transcriptBytes out.r'.arr = be 66 (q.x*q.z^(p-2)%p) ∧
      out.odd'.toNat = q.y*q.z^(p-2)%p%2 ∧ out.e'.arr.length = 9 ∧
      decodeWords out.e' = Spec.hash sp "schnorr/challenge"
        [transcriptBytes out.r'.arr,transcriptBytes g.pk'.arr,transcriptBytes m]

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

theorem wp_readPoint (a : GoArray w8 67) (len : a.arr.length = 67)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! parsePoint)) (Val #a))
    {{ (q : point) (ok : Bool), RET (PairV #q #ok);
      ⌜match readPoint a with
        | some t => ok = true ∧ PointEncodes q t
        | none => ok = false⌝ }} := by
  obtain ⟨_ | ⟨tag,xs⟩⟩ := a
  · contradiction
  wp_start_folded
  wp_apply wp_parsePoint tag xs (by simpa using len) convert66 as %q %ok %h
  iapply HΦ
  ipureintro
  change match encodedPoint tag xs with
    | some t => ok = true ∧ PointEncodes q t
    | none => ok = false
  by_cases valid : CanLift (wideValue xs) (tag - W8 2).toNat
  · simp only [encodedPoint,ite_eq_left valid]
    unfold Lifted at h
    simp only [CanLift] at valid
    simp only [ite_eq_left valid] at h
    exact h
  · simp only [encodedPoint,ite_eq_right valid]
    unfold Lifted at h
    simp only [CanLift] at valid
    simp only [ite_eq_right valid] at h
    exact h.1

omit [GooseSemantics] [GooseInterp] go_gctx in
private theorem bad_suffix (xs : List PublicNonce) (j : Nat)
    (bad : sumNonces (xs.take j) = none) : sumNonces xs = none := by
  rw [← List.take_append_drop j xs]
  unfold sumNonces at *
  rw [List.foldl_append,bad]
  generalize xs.drop j = rest
  induction rest with
  | nil => rfl
  | cons x ys ih => exact ih

theorem wp_session (g : SigningGroup) (ns : GoSlice) (xs : List PublicNonce)
    (m : List w8) (dq : DFrac)
    (width : ∀ pair ∈ xs, pair.First'.arr.length = 67 ∧ pair.Second'.arr.length = 67)
    (sp : Spec.Profile) (hid : transcriptBytes g.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 98))
    (convert66 : SliceArraySpec (GF := GF) 66) (convert98 : SliceArraySpec (GF := GF) 98) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       ns ↦*{dq} xs ∗ g.message' ↦* m }}
      (App (Val (g @!! SigningGroup.ty @!! go!"session")) (Val #ns))
    {{ (out : round) (ok : Bool), RET (PairV #out #ok);
      ns ↦*{dq} xs ∗ g.message' ↦* m ∗
      ⌜RoundResult sp g m (if ns.len = g.keys'.len then sumNonces xs else none) out ok⌝ }} := by
  wp_start as ⟨pairs,msg⟩
  wp_auto
  iStructNamed g
  wp_if_destruct
  rotate_left
  · iapply HΦ
    iframe
    ipureintro
    rw [ite_eq_right Hif]
    exact ⟨rfl,rfl⟩
  wp_apply wp_infinity
  wp_apply wp_infinity
  simp only [ite_eq_left Hif]
  ihave %dims := ownSlice_len _ _ _ $$ pairs

  -- After j entries, the two accumulators encode the sums of the
  -- first j pairs. The failure branches return from inside the loop.
  ihave HI : iprop(∃ (j : w64) (prev : PublicNonce) (aa : point) (cc : point) (s : Triple) (t : Triple),
      "i" ∷ i_ptr ↦ j ∗ "n" ∷ n_ptr ↦ prev ∗ "a" ∷ a_ptr ↦ aa ∗ "c" ∷ c_ptr ↦ cc ∗
      "%bounds" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (xs.length : Int)⌝ ∗
      "%hsums" ∷ ⌜sumNonces (xs.take (sint.nat j)) = some (s,t)⌝ ∗
      "%hleft" ∷ ⌜PointEncodes aa s⌝ ∗ "%hright" ∷ ⌜PointEncodes cc t⌝) $$ [- HΦ pairs msg «$res0» «$res1» suite keys weights list pk message]
  · iexists (W64 0),_,identityPoint,identityPoint, (⟨0,1,0⟩ : Triple), (⟨0,1,0⟩ : Triple)
    rw [← identityPoint.eq_def]
    iframe
    ipureintro
    have base : PointEncodes identityPoint ⟨0,1,0⟩ :=
      ⟨⟨rfl,by exact (by decide : 0 < p),rfl⟩,⟨rfl,by exact (by decide : 1 < p),rfl⟩,
        ⟨rfl,by exact (by decide : 0 < p),rfl⟩⟩
    exact ⟨⟨by word,by word⟩,rfl,base,base⟩
  wp_for HI
  wp_if_destruct
  · have within : sint.nat j < xs.length := by word
    let pair := xs[sint.nat j]
    have atIndex : xs[sint.nat j]? = some pair := List.getElem?_eq_getElem within
    have sizes := width pair (List.getElem_mem within)
    simp only [ite_eq_left (And.intro bounds.1 Hif)]
    wp_apply wp_load_slice_index ns _ xs dq pair bounds.1 $$ [pairs] as pairs
    · iframe; ipureintro; exact atIndex
    ihave %nn := typedPointsto_not_null _ _ _ $$ n
    iStructNamed n
    wp_apply wp_readPoint _ sizes.1 convert66 as %u %ok %hu
    wp_apply wp_readPoint _ sizes.2 convert66 as %v %valid %hv
    have step : sumNonces (xs.take (sint.nat j + 1)) = addNonces (some (s,t)) pair := by
      rw [List.take_add_one,atIndex]
      unfold sumNonces at *
      rw [List.foldl_append,hsums]
      rfl
    cases first : readPoint pair.First'
    · rw [first] at hu
      have fail : ok = false := hu
      subst ok
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      simp only [addNonces,first] at step
      rw [bad_suffix _ _ step]
      exact ⟨rfl,rfl⟩
    rename_i U
    rw [first] at hu
    obtain ⟨rfl,hu⟩ := hu
    cases second : readPoint pair.Second'
    · rw [second] at hv
      have fail : valid = false := hv
      subst valid
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      simp only [addNonces,first,second] at step
      rw [bad_suffix _ _ step]
      exact ⟨rfl,rfl⟩
    rename_i V
    rw [second] at hv
    obtain ⟨rfl,hv⟩ := hv
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_point_add aa u s U hleft hu as %nextA %hA
    wp_method_call
    wp_auto
    wp_apply wp_point_add cc v t V hright hv as %nextC %hC
    wp_for_post
    iframe
    iexists (j + W64 1),pair,nextA,nextC,(s.sum U),(t.sum V)
    iframe
    isplitl [First Second]
    · iapply typedPointsto_combine _ _ _ nn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    refine ⟨by word,?_,hA,hC⟩
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word,step]
    simp only [addNonces,first,second]
  have done : sint.nat j = xs.length := by word
  rw [done,List.take_length] at hsums
  simp only [hsums]
  wp_method_call
  wp_auto
  wp_apply wp_compressed aa s hleft as %A %ok %ha
  wp_method_call
  wp_auto
  wp_apply wp_compressed cc t hright as %C %valid %hc

  -- Binding hashes the compressed sums, including their parity bytes.
  by_cases az : s.z = 0
  · simp only [Compressed,ite_eq_left az] at ha
    have fail : ok = false := ha.1
    subst ok
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp [RoundResult,az]
  have yes : ok = true := by
    simp only [Compressed,ite_eq_right az] at ha
    exact ha.1
  subst ok
  by_cases cz : t.z = 0
  · simp only [Compressed,ite_eq_left cz] at hc
    obtain ⟨rfl,_⟩ := hc
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp [RoundResult,cz]
  have yes : valid = true := by
    simp only [Compressed,ite_eq_right cz] at hc
    exact hc.1
  subst valid
  wp_auto
  simp only [show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0,
    show W64 66 - W64 0 = W64 66 by rfl, show W64 67 - W64 0 = W64 67 by rfl]
  let aslice := slice.mk aa_ptr (W64 67) (W64 67)
  let cslice := slice.mk cc_ptr (W64 67) (W64 67)
  let ps := slice.mk g_ptr.[SigningGroup, go!"pk"] (W64 66) (W64 66)
  wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte)
    [aslice,cslice,ps,g.message']
  isplitr
  · ipureintro; rfl
  iintro %loc ⟨headers,-⟩
  ihave %al := array_len _ _ _ _ $$ aa
  ihave %cl := array_len _ _ _ _ $$ cc
  ihave %pl := array_len _ _ _ _ $$ pk
  change (66 : Int) = ↑g.pk'.arr.length at pl
  ihave ab := slice_array aa_ptr 67 A (by omega) $$ aa
  ihave cb := slice_array cc_ptr 67 C (by omega) $$ cc
  ihave pb := slice_array g_ptr.[SigningGroup, go!"pk"] 66 g.pk' (by omega) $$ pk
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_hashScalar g.suite' sp (go!"musig/binding") "musig/binding"
    _ [aslice,cslice,ps,g.message'] [A.arr,C.arr,g.pk'.arr,m]
    (DFrac.own 1) (DFrac.own 1) rfl hid (by decide) primitive convert98
    $$ [headers ab cb pb msg] as %b ⟨-,inputs,%hb⟩
  · iframe
    simp only [List.zip_cons_cons,List.zip_nil_left]
    iframe
    iapply BigSepL.bigSepL_nil.2
    iempintro
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨pb,inputs⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨msg,-⟩

  -- Recover the aggregate key array after borrowing its bytes. The
  -- challenge call takes a copy of this array by value.
  ihave pk : (g_ptr.[SigningGroup, go!"pk"] ↦ g.pk' : IProp GF) $$ [pb]
  · simp only [ownSlice_unseal,ownSliceDef] at *
    icases pb with (%bad | ⟨data,-⟩)
    · have h := congrArg (fun x : GoSlice => x.len) bad.1
      change W64 66 = W64 0 at h
      contradiction
    rw [show sint.Z ps.len = 66 by rfl,show ps.ptr = g_ptr.[SigningGroup, go!"pk"] by rfl]
    iexact data

  -- Go rejects an infinite combined nonce before affine conversion.
  have small : decodeWords b < 2^521 := by
    rw [hb.2]
    exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < P521.Spec.n)) (by decide)
  wp_method_call
  wp_auto
  wp_apply wp_point_mul cc t b.arr hright hb.1 small as %bc %hbc
  wp_method_call
  wp_auto
  wp_apply wp_point_add aa bc _ _ hleft hbc as %q %hq
  wp_method_call
  wp_auto
  wp_apply wp_isInfinity q
  let binding := Spec.hash sp "musig/binding"
    [transcriptBytes A.arr,transcriptBytes C.arr,transcriptBytes g.pk'.arr,transcriptBytes m]
  let model := s.sum (t.scanDigits binding 130)
  change PointEncodes q (s.sum (t.scanDigits (decodeWords b) 130)) at hq
  rw [hb.2] at hq
  change PointEncodes q model at hq
  obtain ⟨hx,hy,hz⟩ := hq
  have zero : Encodes (zero_val field) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
  wp_if_destruct
  · have inf := (hz.equal zero).mp Hif
    iapply HΦ
    iframe
    ipureintro
    simp only [RoundResult,ite_eq_right (show ¬ (s.z = 0 ∨ t.z = 0) from fun h => h.elim az cz)]
    refine ⟨A,C,ha,hc,?_⟩
    rw [ite_eq_left inf]
    simp
  have finite := mt (hz.equal zero).mpr Hif
  wp_method_call
  wp_auto
  obtain ⟨⟨xwords⟩,⟨ywords⟩,⟨zwords⟩⟩ := q
  wp_apply wp_point_affine xwords ywords zwords hx.len hy.len hz.len hx.small hy.small hz.small
    as %xv %yv %values
  obtain ⟨xl,yl,xval,yval⟩ := values
  obtain ⟨xw⟩ := xv
  obtain ⟨yw⟩ := yv
  wp_method_call
  wp_auto
  wp_apply wp_field_bytes xw xl
  wp_method_call
  wp_auto
  have rsize : (bigBytes xw).length = 66 := by
    have size := congrArg Array.size (bigBytes_eq xw xl)
    simpa [be] using size
  wp_apply wp_challenge g.suite' sp (bigBytes xw) g.pk'.arr rsize
    (by omega) g.message' m hid primitive convert98 $$ [$msg] as %e ⟨msg,%he⟩
  wp_apply readWord y_ptr _ yw (by decide) $$ y as y
  iapply HΦ
  iframe
  ipureintro
  simp only [RoundResult,ite_eq_right (show ¬ (s.z = 0 ∨ t.z = 0) from fun h => h.elim az cz)]
  refine ⟨A,C,ha,hc,?_⟩
  rw [ite_eq_right finite]
  have ex : Limbs.valOf xwords = model.x := hx.eq
  have ey : Limbs.valOf ywords = model.y := hy.eq
  have ez : Limbs.valOf zwords = model.z := hz.eq
  rw [ex,ez] at xval
  rw [ey,ez] at yval
  have enc := bigBytes_eq xw xl
  rw [xval] at enc
  refine ⟨trivial,hb.1,hb.2,enc,?_,he⟩
  have low := lowBit _ _ (Encodes.mod _ _ ⟨yl,yval⟩)
  simp only [W8,uint.Z,BitVec.toNat_and,show (W64 1).toNat = 2^1-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofInt] at low ⊢
  change _ = model.y * model.z^(p-2)%p%2
  omega

end
end Perennial
