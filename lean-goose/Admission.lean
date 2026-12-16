import OriginalRound

namespace Perennial
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 8000

private theorem erase_loop (xs acc : List Bytes) (unique : xs.Nodup)
    (apart : ∀ x ∈ xs, x ∉ acc) :
    List.eraseDupsBy.loop (· == ·) xs acc = acc.reverse ++ xs := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have absent : acc.any (x == ·) = false := by
      simp
      intro y hy eq
      exact apart x (by simp) (eq.symm ▸ hy)
    rw [List.eraseDupsBy.loop,absent]
    have next : ∀ y ∈ xs, y ∉ x :: acc := by
      intro y hy
      simp only [List.mem_cons]
      rintro (rfl|old)
      · exact fresh hy
      exact apart _ (by simp [hy]) old
    simpa using ih (x :: acc) rest next

private theorem unchanged (xs : List Bytes) (unique : xs.Nodup) : xs.eraseDups = xs := by
  simpa [List.eraseDups,List.eraseDupsBy] using erase_loop xs [] unique (by simp)

private theorem inject_key {a b : RosterKey} (eq : keyWire a = keyWire b) : a = b := by
  have bytes := congrArg (fun bs : Bytes => bs.toList.map UInt8.toBitVec) eq
  cases a
  cases b
  simp [keyWire,transcriptBytes,List.map_map,Function.comp_def] at bytes
  exact congrArg GoArray.mk bytes

theorem distinct_keys_wire (ks : List RosterKey) (d : distinctKeys ks ks.length) :
    (ks.map keyWire).eraseDups = ks.map keyWire := by
  apply unchanged
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at eq
  apply d j hj i lt
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,inject_key eq]

variable [GooseExts]

private theorem inject_pair {a b : PublicNonce} (wa : pairWidth a) (wb : pairWidth b)
    (eq : nonceWire a = nonceWire b) : a = b := by
  have bytes := congrArg Array.toList eq
  simp only [nonceWire,Array.toList_append] at bytes
  have len : (keyWire a.First').toList.length = (keyWire b.First').toList.length := by
    simp [keyWire,transcriptBytes,wa.1,wb.1]
  have first := inject_key (Array.toList_inj.mp (List.append_inj_left bytes len))
  have second := inject_key (Array.toList_inj.mp (List.append_inj_right bytes len))
  cases a
  cases b
  simp only [PublicNonce.mk.injEq]
  exact ⟨first,second⟩

private theorem different_slots {index total : w64} {own : PublicNonce} {ns : List PublicNonce}
    (h : NonceRoster index total total own ns) (i j : w64)
    (hi : 0 ≤ sint.Z i) (li : sint.Z i < sint.Z total)
    (hj : 0 ≤ sint.Z j) (lj : sint.Z j < sint.Z total) (ne : i ≠ j) :
    ns[sint.nat i]? ≠ ns[sint.nat j]? := by
  intro eq
  by_cases left : i = index
  · subst i
    obtain ⟨_,_,_,_,p,atP,diff,_⟩ := h.full j hj lj (Ne.symm ne)
    rw [h.localPair,atP] at eq
    exact diff (Option.some.inj eq.symm)
  obtain ⟨a,ha,_,locA,p,atP,otherA,prevA⟩ := h.full i hi li left
  by_cases right : j = index
  · subst j
    rw [h.localPair,atP] at eq
    exact otherA (Option.some.inj eq)
  obtain ⟨b,hb,_,locB,q,atQ,_,prevB⟩ := h.full j hj lj right
  by_cases lt : sint.Z a < sint.Z b
  · apply prevB a ha lt
    rw [locA,eq,atQ]
  have diff : a ≠ b := by
    intro same
    exact ne (locA.symm.trans (same ▸ locB))
  apply prevA b hb (by word)
  rw [locB,← eq,atP]

-- A duplicate would be either the local pair or an earlier peer.
theorem distinct_pairs_wire {index total : w64} {own : PublicNonce} {ns : List PublicNonce}
    (h : NonceRoster index total total own ns) :
    (ns.map nonceWire).eraseDups = ns.map nonceWire := by
  apply unchanged
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at eq
  have same := inject_pair (h.width _ (List.getElem_mem hi)) (h.width _ (List.getElem_mem hj)) eq
  have len := h.len
  apply different_slots h (W64 i) (W64 j) (by word) (by word) (by word) (by word) (by word)
  rw [show sint.nat (W64 i) = i by word,show sint.nat (W64 j) = j by word,
    List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,same]

-- Combine's success supplies the share checks and output bytes.
-- The key and nonce admission facts come from the session state.
theorem combined_inputs (sp : Spec.Profile) (g : SigningGroup) (m : List w8)
    (keys : List RosterKey) (ws : List scalar) (ns : List PublicNonce)
    (zs : List ShareBytes) (out : GoArray w8 132)
    (size : 2 ≤ keys.length) (distinct : distinctKeys keys keys.length)
    (kw : ∀ k ∈ keys, k.arr.length = 66) (zw : ∀ z ∈ zs, z.arr.length = 66)
    (group : ∃ q, rosterSum sp (rosterHash sp keys) keys keys.length = some q ∧
      q.z ≠ 0 ∧ transcriptBytes g.pk'.arr = pack ⟨q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p,1⟩ ∧
      weightsMatch sp (rosterHash sp keys) keys ws keys.length)
    {index total : w64} {own : PublicNonce}
    (h : NonceRoster index total total own ns)
    (plain : g.tweak' = zero_val scalar)
    (done : CombineResult sp g m keys ws ns zs out true) :
    Triple.combinedInputs sp (transcriptBytes g.pk'.arr) (transcriptBytes m)
      (keys.map keyWire) (ns.map nonceWire) (zs.map fun z => transcriptBytes z.arr)
      (transcriptBytes out.arr) := by
  obtain ⟨q,agg,finite,pk,weights⟩ := group
  obtain ⟨t,live,count,len,checks,wire,_⟩ := combined_signature sp g m keys ws ns zs out plain done
  exact ⟨by simpa using size,distinct_keys_wire keys distinct,distinct_pairs_wire h,
    _,_,_,_,_,ordered_round sp keys ws ns zs q t kw h.width zw agg weights count len checks,
    checked_round sp g m keys ws ns zs q t agg finite pk weights count len live checks,wire⟩

end Perennial
