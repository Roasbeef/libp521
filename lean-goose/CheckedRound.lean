import RoundWire
import Group

namespace Perennial
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option exponentiation.threshold 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

-- Enumerate the exact positions used by the Go loops.
private theorem enumerate {α : Type} (xs : List α) (zero : α) :
    (List.range xs.length).map (fun j => xs[j]?.getD zero) = xs := by
  apply List.ext_getElem
  · simp
  intro i hi hx
  simp [hx]

variable [GooseExts]

def unpack (k : RosterKey) := (readPoint k).getD (⟨0,1,0⟩ : Triple)

noncomputable def signerAt (sp : Spec.Profile) (keys : List RosterKey) (ws : List scalar)
    (ns : List PublicNonce) (zs : List ShareBytes) (j : Nat) : Triple.RawSigner :=
  let k := keys[j]?.getD (zero_val RosterKey)
  let p := ns[j]?.getD (zero_val PublicNonce)
  ⟨unpack k,unpack p.First',unpack p.Second',keyWeight sp (rosterHash sp keys) j k,
    decodeWords (ws[j]?.getD (zero_val scalar)),shareValue (zs[j]?.getD (zero_val ShareBytes))⟩

private theorem key_fold (sp : Spec.Profile) (keys : List RosterKey) (ws : List scalar)
    (ns : List PublicNonce) (zs : List ShareBytes) (i : Nat) (q : Triple)
    (h : rosterSum sp (rosterHash sp keys) keys i = some q) :
    Triple.rawSum ((List.range i).map (signerAt sp keys ws ns zs))
      (fun s => s.key.scanDigits s.coefficient 130) = q := by
  induction i generalizing q with
  | zero =>
    rw [rosterSum] at h
    cases h
    rfl
  | succ j ih =>
    rw [rosterSum] at h
    cases prev : rosterSum sp (rosterHash sp keys) keys j with
    | none => simp [prev] at h
    | some acc =>
      cases key : keys[j]? with
      | none => simp [prev,key] at h
      | some k =>
        cases point : readPoint k with
        | none => simp [prev,key,point] at h
        | some t =>
          simp only [prev,key,point,Option.bind_eq_bind,Option.bind_some] at h
          split at h
          · contradiction
          cases h
          rw [List.range_succ,List.map_append,Triple.rawSum,List.foldl_append]
          have earlier := ih acc prev
          unfold Triple.rawSum at earlier
          rw [earlier]
          simp [signerAt,key,unpack,point]

private theorem nonce_columns (ns : List PublicNonce) (a c : Triple)
    (sums : sumNonces ns = some (a,c)) :
    a = ns.foldl (fun q p => q.sum (unpack p.First')) (⟨0,1,0⟩ : Triple) ∧
    c = ns.foldl (fun q p => q.sum (unpack p.Second')) (⟨0,1,0⟩ : Triple) := by
  obtain ⟨ps,h,rfl,rfl⟩ := nonce_folds ns a c sums
  have eq : ns.map (fun p => (unpack p.First',unpack p.Second')) = ps := by
    clear sums
    induction h with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,ih]; simp [unpack,x.1,x.2]
  rw [← eq,List.foldl_map,List.foldl_map]
  exact ⟨rfl,rfl⟩

omit [GooseExts] in
private theorem point_parsed (k : RosterKey) (q : Triple) (h : readPoint k = some q) :
    Triple.parsed (unpack k) := by
  rw [unpack,h]
  exact ⟨_,_,(decoded_iff _ _ _).mp h⟩

theorem ready_signer (sp : Spec.Profile) (keys : List RosterKey) (ws : List scalar)
    (ns : List PublicNonce) (zs : List ShareBytes) (t : round) (parity : Nat)
    (weights : weightsMatch sp (rosterHash sp keys) keys ws keys.length parity)
    (size : zs.length = keys.length)
    (checked : CheckedPrefix keys ws ns t zs zs.length) (j : Nat) (hj : j < keys.length) :
    (signerAt sp keys ws ns zs j).ready parity (decodeWords t.b') (decodeWords t.e')
      t.odd'.toNat := by
  have pos : j < zs.length := by omega
  obtain ⟨w,hw,_,adjust⟩ := weights j hj keys[j] (List.getElem?_eq_getElem hj)
  obtain ⟨small,check⟩ := checked j pos zs[j] (List.getElem?_eq_getElem pos)
  rw [partial_equation_iff] at check
  obtain ⟨key,u,v,pk,first,second,valid⟩ := check
  simp only [signerAt,Triple.RawSigner.ready,List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem pos,hw,Option.getD_some] at pk valid ⊢
  refine ⟨point_parsed _ _ pk,point_parsed _ _ first,point_parsed _ _ second,
    ?_,adjust,small,?_⟩
  · unfold keyWeight
    split
    · decide
    · exact Nat.mod_lt _ (by decide)
  · simp only [unpack,pk,first,second,Option.getD_some]
    exact valid

-- This implication starts before Combine invokes the final Schnorr
-- verifier. It uses the original Group result and every checked share.
theorem checked_round (sp : Spec.Profile) (g : SigningGroup) (m : List w8)
    (keys : List RosterKey) (ws : List scalar) (ns : List PublicNonce)
    (zs : List ShareBytes) (q : Triple) (t : round)
    (agg : rosterSum sp (rosterHash sp keys) keys keys.length = some q)
    (finite : q.z ≠ 0)
    (pk : transcriptBytes g.pk'.arr = be 66 (q.x*q.z^(p-2)%p))
    (weights : weightsMatch sp (rosterHash sp keys) keys ws keys.length (rosterY q))
    (count : ns.length = keys.length) (size : zs.length = keys.length)
    (live : RoundResult sp g m (sumNonces ns) t true)
    (checked : CheckedPrefix keys ws ns t zs zs.length) :
    Triple.checkedRound sp (transcriptBytes g.pk'.arr) (transcriptBytes m)
      (transcriptBytes t.r'.arr) ((List.range keys.length).map (signerAt sp keys ws ns zs))
      (decodeWords t.b') (decodeWords t.e') t.odd'.toNat (sharesTotal zs) := by
  unfold Triple.checkedRound
  rw [key_fold _ _ _ _ _ _ _ agg]
  refine ⟨finite,pk,?_,?_,?_⟩
  · obtain ⟨a,c,sums,trace⟩ := round_trace sp g m ns t live
    obtain ⟨first,second⟩ := nonce_columns ns a c sums
    have left := congrArg (List.foldl (fun (u : Triple) (p : PublicNonce) =>
      u.sum (unpack p.First')) (⟨0,1,0⟩ : Triple)) (enumerate ns (zero_val PublicNonce))
    have right := congrArg (List.foldl (fun (u : Triple) (p : PublicNonce) =>
      u.sum (unpack p.Second')) (⟨0,1,0⟩ : Triple)) (enumerate ns (zero_val PublicNonce))
    rw [List.foldl_map,count,← first] at left
    rw [List.foldl_map,count,← second] at right
    rw [← left,← right] at trace
    unfold Triple.rawSum
    rw [List.foldl_map,List.foldl_map]
    exact trace
  · intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    exact ready_signer sp keys ws ns zs t _ weights size checked j (List.mem_range.mp hj)
  · have total := congrArg sharesTotal (enumerate zs (zero_val ShareBytes))
    unfold sharesTotal at total
    rw [List.foldl_map,size] at total
    rw [List.foldl_map]
    exact total.symm

end Perennial
