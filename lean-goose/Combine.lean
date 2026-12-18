import SigningRound
import Signature

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

variable [GooseExts]

-- Recover the bounds required by checkPartial directly from the
-- session result. The binding is reduced modulo n. The challenge already fits.
theorem round_canonical {sp : Spec.Profile} {g : SigningGroup} {m : List w8}
    {sums : Option (Triple × Triple)} {t : round} (h : RoundResult sp g m sums t true) :
    CanonicalScalar t.b' ∧ CanonicalScalar t.e' ∧ t.r'.arr.length = 66 := by
  cases sums with
  | none => exact False.elim (Bool.noConfusion h.1)
  | some pair =>
    obtain ⟨a,c⟩ := pair
    simp only [RoundResult] at h
    split at h
    · simp at h
    obtain ⟨aa,cc,_,_,h⟩ := h
    split at h
    · simp at h
    obtain ⟨_,bl,bv,rx,el,ev⟩ := h
    refine ⟨⟨bl,?_⟩,⟨el,?_⟩,?_⟩
    · rw [bv]
      exact Nat.mod_lt _ (by decide)
    · rw [ev]
      exact Spec.shortChallenge_lt_n _ _
    · have size := congrArg Array.size rx
      simpa [transcriptBytes,pack,be] using size

abbrev ShareBytes := GoArray w8 66

def shareValue (x : ShareBytes) := wideValue x.arr

def sharesTotal (xs : List ShareBytes) : Nat :=
  xs.foldl (fun acc x => (acc + shareValue x) % n) 0

def checkedShare (keys : List (GoArray w8 66)) (ws : List scalar)
    (ns : List PublicNonce) (t : round) (j : Nat) (x : ShareBytes) : Prop :=
  shareValue x < n ∧
    partialEquation (readPoint (keys[j]?.getD (zero_val (GoArray w8 66))))
      (readPoint (ns[j]?.getD (zero_val PublicNonce)).First')
      (readPoint (ns[j]?.getD (zero_val PublicNonce)).Second')
      (shareValue x) (decodeWords t.b') (decodeWords t.e')
      (decodeWords (ws[j]?.getD (zero_val scalar))) = true

def CheckedPrefix (keys : List (GoArray w8 66)) (ws : List scalar)
    (ns : List PublicNonce) (t : round) (shares : List ShareBytes) (count : Nat) :=
  ∀ j, j < count → ∀ x, shares[j]? = some x → checkedShare keys ws ns t j x

-- Even a list of individually valid shares must pass the final
-- verifier on the serialized signature before Go returns it.
open Classical in
def CombineResult (sp : Spec.Profile) (g : SigningGroup) (m : List w8)
    (keys : List (GoArray w8 66)) (ws : List scalar) (ns : List PublicNonce)
    (shares : List ShareBytes) (out : GoArray w8 132) (ok : Bool) : Prop :=
  ∃ t valid, RoundResult sp g m (if ns.length = keys.length then sumNonces ns else none) t valid ∧
    let fail := ok = false ∧ out = zero_val (GoArray w8 132)
    if valid = true ∧ shares.length = keys.length ∧ CheckedPrefix keys ws ns t shares shares.length
    then ∃ sig : GoArray w8 132, transcriptBytes sig.arr =
      transcriptBytes t.r'.arr ++ be 66 (response (sharesTotal shares) (decodeWords t.e') (decodeWords g.tweak')) ∧
      if verifyTriple sp g.pk'.arr m sig.arr then ok = true ∧ out = sig else fail
    else fail

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

-- The partial checker reads the same packed points as the session loop.
theorem wp_check_entry (g : SigningGroup) (i : w64) (z : scalar) (t : round)
    (key : GoArray w8 66) (nonce : PublicNonce) (w : scalar)
    (kl : key.arr.length = 66) (nw : nonce.First'.arr.length = 66 ∧ nonce.Second'.arr.length = 66)
    (keys : List (GoArray w8 66)) (ws : List scalar) (dq : DFrac)
    (lo : 0 ≤ sint.Z i) (keySlot : keys[(sint.Z i).toNat]? = some key)
    (weightSlot : ws[(sint.Z i).toNat]? = some w)
    (hz : CanonicalScalar z) (hw : CanonicalScalar w)
    (hb : CanonicalScalar t.b') (he : CanonicalScalar t.e')
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ curveReady (GF := GF) ∗ g.keys' ↦*{dq} keys ∗ g.weights' ↦*{dq} ws }}
      (App (App (App (App (Val (g @!! SigningGroup.ty @!! go!"checkPartial")) (Val #i))
        (Val #nonce)) (Val #z)) (Val #t))
    {{ RET #(partialEquation (readPoint key) (readPoint nonce.First') (readPoint nonce.Second')
        (decodeWords z) (decodeWords t.b') (decodeWords t.e') (decodeWords w));
      g.keys' ↦*{dq} keys ∗ g.weights' ↦*{dq} ws }} := by
  obtain ⟨kx⟩ := key
  obtain ⟨⟨ax⟩,⟨cx⟩⟩ := nonce
  exact wp_checkPartial g i z t kx ax cx kl nw.1 nw.2 keys ws dq w
    lo keySlot weightSlot hz hw hb he convert66

-- The session can retain a read share of the roster while owning
-- all submitted responses and nonce pairs.
theorem wp_combine (g : SigningGroup) (pairs buf : GoSlice) (m : List w8)
    (keys : List (GoArray w8 66)) (ws : List scalar) (ns : List PublicNonce)
    (shares : List ShareBytes) (dq : DFrac)
    (width : ∀ pair ∈ ns, pair.First'.arr.length = 66 ∧ pair.Second'.arr.length = 66)
    (kw : ∀ k ∈ keys, k.arr.length = 66) (sw : ∀ x ∈ shares, x.arr.length = 66)
    (weights : ∀ w ∈ ws, CanonicalScalar w) (count : ws.length = keys.length)
    (sp : Spec.Profile) (hid : transcriptBytes g.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]
    (tweakOk : CanonicalScalar g.tweak') (rosterDQ : DFrac := dq) :
    {{ curveReady (GF := GF) ∗ g.keys' ↦*{rosterDQ} keys ∗ g.weights' ↦*{rosterDQ} ws ∗
      pairs ↦*{dq} ns ∗ buf ↦*{dq} shares ∗ g.message' ↦* m }}
      (App (App (Val (g @!! SigningGroup.ty @!! go!"Combine")) (Val #pairs)) (Val #buf))
    {{ (out : GoArray w8 132) (ok : Bool), RET (PairV #out #ok);
      g.keys' ↦*{rosterDQ} keys ∗ g.weights' ↦*{rosterDQ} ws ∗ pairs ↦*{dq} ns ∗
      buf ↦*{dq} shares ∗ g.message' ↦* m ∗
      ⌜CombineResult sp g m keys ws ns shares out ok⌝ }} := by
  wp_start as ⟨#ready,roster,coeffs,nonceData,parts,msg⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_session g pairs ns m dq width sp hid primitive expand32 convert32 convert66
    $$ [$nonceData $msg] as %t %valid ⟨nonceData,msg,%session⟩
  ihave %ks := ownSlice_len _ _ _ $$ roster
  ihave %ps := ownSlice_len _ _ _ $$ nonceData
  ihave %ss := ownSlice_len _ _ _ $$ parts
  have eq : pairs.len = g.keys'.len ↔ ns.length = keys.length := by word
  have eqs : buf.len = g.keys'.len ↔ shares.length = keys.length := by word
  simp only [eq] at session
  cases valid
  · wp_auto
    iapply HΦ
    iframe
    ipureintro
    refine ⟨t,false,session,?_⟩
    simp
  have same : ns.length = keys.length := by
    apply Classical.byContradiction
    intro h
    rw [ite_eq_right h] at session
    exact Bool.noConfusion session.1
  obtain ⟨hb,he,rl⟩ := round_canonical session
  wp_auto
  ihave %gn := typedPointsto_not_null _ _ _ $$ g
  iStructNamed g
  wp_if_destruct
  rotate_left
  · iapply HΦ
    iframe
    ipureintro
    refine ⟨t,true,session,?_⟩
    simp [mt eqs.mpr Hif]
  have slen := eqs.mp Hif
  ihave group : (g_ptr ↦ g : IProp GF) $$ [suite keys weights list pk message tweak]
  · iapply typedPointsto_combine _ _ _ gn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  rename_i slot
  irename : (slot ↦ zero_val w64 : IProp GF) => cursor

  -- The accumulator contains exactly the first j shares. Each one
  -- was canonical and satisfied the equation for its own slot.
  ihave HI : iprop(∃ (j k : w64) (prev : ShareBytes) (acc : scalar),
      "i" ∷ i_ptr ↦ j ∗ "cursor" ∷ slot ↦ k ∗ "share" ∷ share_ptr ↦ prev ∗ "sum" ∷ sum_ptr ↦ acc ∗
      "%bounds" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (shares.length : Int)⌝ ∗
      "%canonical" ∷ ⌜CanonicalScalar acc⌝ ∗
      "%total" ∷ ⌜decodeWords acc = sharesTotal (shares.take (sint.nat j))⌝ ∗
      "%checked" ∷ ⌜CheckedPrefix keys ws ns t shares (sint.nat j)⌝)
      $$ [- HΦ roster coeffs parts «$res0» «$res1» nonces nonceData msg t group]
  · iexists (W64 0),_,_,(zero_val scalar)
    iframe
    ipureintro
    exact ⟨⟨by word,by word⟩,⟨rfl,by change 0 < P521.Spec.n; decide⟩,rfl,
      fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  wp_for HI
  wp_if_destruct
  · have within : sint.nat j < shares.length := by word
    let x := shares[sint.nat j]
    have slotX : shares[sint.nat j]? = some x := List.getElem?_eq_getElem within
    have xlen := sw x (List.getElem_mem within)
    simp only [ite_eq_left (And.intro bounds.1 Hif)]
    wp_apply wp_load_slice_index buf _ shares dq x bounds.1 $$ [parts] as parts
    · iframe; ipureintro; exact slotX
    wp_apply wp_parseScalar x.arr xlen as %z %ok %parsed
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
      refine ⟨t,true,session,?_⟩
      have bad : ¬CheckedPrefix keys ws ns t shares shares.length :=
        fun all => invalid (all _ within _ slotX).1
      simp [bad]
    rename_i small
    obtain ⟨rfl,zl,zv⟩ := parsed
    wp_auto
    have ilt : sint.nat j < ns.length := by omega
    have klt : sint.nat j < keys.length := by omega
    have wlt : sint.nat j < ws.length := by omega
    let nonce := ns[sint.nat j]
    let key := keys[sint.nat j]
    let w := ws[sint.nat j]
    have slotN : ns[sint.nat j]? = some nonce := List.getElem?_eq_getElem ilt
    have slotK : keys[sint.nat j]? = some key := List.getElem?_eq_getElem klt
    have slotW : ws[sint.nat j]? = some w := List.getElem?_eq_getElem wlt
    have inRange : sint.Z j < sint.Z pairs.len := by word
    simp only [ite_eq_left (And.intro bounds.1 inRange)]
    wp_apply wp_load_slice_index pairs _ ns dq nonce bounds.1 $$ [nonceData] as nonceData
    · iframe; ipureintro; exact slotN
    wp_method_call
    wp_auto
    have hz : CanonicalScalar z := ⟨zl,by rw [zv]; exact small⟩
    wp_apply wp_check_entry g j z t key nonce w (kw key (List.getElem_mem klt))
      (width nonce (List.getElem_mem ilt)) keys ws rosterDQ bounds.1 slotK slotW hz
      (weights w (List.getElem_mem wlt)) hb he convert66
      $$ [$ready $roster $coeffs] as ⟨roster,coeffs⟩
    cases accepted : partialEquation (readPoint key) (readPoint nonce.First')
        (readPoint nonce.Second') (decodeWords z) (decodeWords t.b')
        (decodeWords t.e') (decodeWords w)
    · wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      refine ⟨t,true,session,?_⟩
      have bad : ¬CheckedPrefix keys ws ns t shares shares.length := by
        intro all
        have h := (all _ within _ slotX).2
        rw [slotK,slotN,slotW] at h
        rw [zv] at accepted
        exact Bool.noConfusion (accepted.symm.trans h)
      simp [bad]
    wp_auto
    wp_method_call
    wp_auto
    have bound : Limbs.valOf acc.arr + Limbs.valOf z.arr < 2*P521.Spec.n := by
      have a : Limbs.valOf acc.arr < P521.Spec.n := canonical.2
      have b : Limbs.valOf z.arr < P521.Spec.n := hz.2
      omega
    wp_apply wp_scalar_add acc.arr z.arr canonical.1 zl bound as %next
    wp_for_post
    iframe
    iexists (j + W64 1),j,x,(array.mk 9 (Limbs.scalarAdd acc.arr z.arr))
    iframe
    ipureintro
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
    refine ⟨by word,⟨next.1,?_⟩,?_,?_⟩
    · change Limbs.valOf (Limbs.scalarAdd acc.arr z.arr) < _
      rw [next.2]
      exact Nat.mod_lt _ (by decide)
    · rw [List.take_add_one,slotX]
      unfold sharesTotal at *
      rw [List.foldl_append,← total]
      change Limbs.valOf (Limbs.scalarAdd acc.arr z.arr) = (decodeWords acc + wideValue x.arr) % _
      rw [← zv]
      exact next.2
    · intro idx lt y atIdx
      by_cases earlier : idx < sint.nat j
      · exact checked idx earlier y atIdx
      have h : idx = sint.nat j := by omega
      subst idx
      rw [slotX] at atIdx
      obtain rfl := Option.some.inj atIdx
      unfold checkedShare
      rw [slotK,slotW,slotN]
      rw [zv] at accepted
      exact ⟨small,accepted⟩

  -- The complete prefix now justifies serializing the sum. Preserve
  -- the exact bytes across the final call to Verify.
  have done : sint.nat j = shares.length := by word
  rw [done,List.take_length] at total
  rw [done] at checked
  iStructNamed group
  iStructNamed t
  wp_method_call
  wp_auto
  wp_apply wp_scalar_mul t.e'.arr g.tweak'.arr he.1 tweakOk.1 he.2 tweakOk.2 as %v %hv
  have av : Limbs.valOf acc.arr < n := canonical.2
  have vl : Limbs.valOf v.arr < n := by
    change decodeWords v < n
    rw [hv.2]
    exact Nat.mod_lt _ (by decide)
  wp_method_call
  wp_auto
  wp_apply wp_scalar_add acc.arr v.arr canonical.1 hv.1 (by omega) as %hz
  wp_apply wp_signature t.r'.arr (Limbs.scalarAdd acc.arr v.arr) rl hz.1 as %sig %hsig
  ihave %siglen := array_len _ _ _ _ $$ sig
  ihave %pklen := array_len _ _ _ _ $$ pk
  change (66 : Int) = ↑g.pk'.arr.length at pklen
  wp_method_call
  wp_auto
  wp_apply wp_verify g.suite' sp g.pk'.arr sig.arr (by omega) (by omega)
    g.message' m hid expand32 convert32 convert66 $$ [$ready $msg] as msg
  have wire : transcriptBytes sig.arr = transcriptBytes t.r'.arr ++ be 66
      (response (sharesTotal shares) (decodeWords t.e') (decodeWords g.tweak')) := by
    rw [← total]
    have value : decodeWords (array.mk 9 (Limbs.scalarAdd acc.arr v.arr)) =
        response (decodeWords acc) (decodeWords t.e') (decodeWords g.tweak') := by
      change Limbs.valOf (Limbs.scalarAdd acc.arr v.arr) = _
      rw [hz.2]
      change (decodeWords acc + decodeWords v) % n = _
      unfold response
      rw [hv.2,Nat.add_mod_mod]
      rfl
    rw [value] at hsig
    exact hsig
  cases verified : verifyTriple sp g.pk'.arr m sig.arr <;> wp_auto
  all_goals
    iapply HΦ
    iframe
    ipureintro
    refine ⟨t,true,session,?_⟩
    rw [ite_eq_left (And.intro rfl (And.intro slen checked))]
    refine ⟨sig,wire,?_⟩
    simp [verified]

end
end Perennial
