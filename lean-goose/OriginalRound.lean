import RoundInputs
import CheckedRound
import Roster

namespace Perennial
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option exponentiation.threshold 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def keyWire (k : RosterKey) := transcriptBytes k.arr

private theorem bytes_append (xs ys : List w8) :
    transcriptBytes (xs ++ ys) = transcriptBytes xs ++ transcriptBytes ys := by
  apply Array.toList_inj.mp
  simp only [transcriptBytes,Array.toList_append,List.toList_toArray,List.map_append]

private theorem key_list (ks : List RosterKey) (acc : Bytes) :
    (ks.map keyWire).foldl (· ++ ·) acc = acc ++ transcriptBytes (rosterBytes ks) := by
  induction ks generalizing acc with
  | nil => simp [rosterBytes,transcriptBytes]
  | cons k ks ih =>
    rw [List.map_cons,List.foldl_cons,ih,Array.append_assoc]
    simp only [keyWire,rosterBytes,List.flatMap_cons,bytes_append]

private theorem wire_read (k : RosterKey) (width : k.arr.length = 67)
    (a : Triple) (h : readPoint k = some a) :
    Triple.readsPoint (keyWire k) (unpack k) := by
  refine ⟨UInt8.ofBitVec (k.arr.headD 0),transcriptBytes k.arr.tail,?_,?_,?_⟩
  · unfold keyWire
    cases list : k.arr with
    | nil => rw [list] at width; contradiction
    | cons tag bs =>
      apply Array.toList_inj.mp
      simp [transcriptBytes]
  · simp [transcriptBytes,width]
  · rw [unpack,h]
    exact (decoded_iff _ _ _).mp h

variable [GooseExts]

def nonceWire (p : PublicNonce) := keyWire p.First' ++ keyWire p.Second'

omit [GooseExts] in
private theorem coefficient_live (sp : Spec.Profile) (ks : List RosterKey)
    (i j : Nat) (q : Triple) (k : RosterKey)
    (agg : rosterSum sp (rosterHash sp ks) ks i = some q)
    (bound : j < i) (atKey : ks[j]? = some k) :
    keyWeight sp (rosterHash sp ks) j k ≠ 0 := by
  induction i generalizing q with
  | zero => omega
  | succ i ih =>
    rw [rosterSum] at agg
    cases prev : rosterSum sp (rosterHash sp ks) ks i with
    | none => simp [prev] at agg
    | some a =>
      by_cases h : j < i
      · exact ih _ prev h
      have same : j = i := by omega
      subst j
      intro bad
      cases parse : readPoint k <;> simp [prev,atKey,parse,bad] at agg

theorem ordered_round (sp : Spec.Profile)
    (keys : List RosterKey) (ws : List scalar) (ns : List PublicNonce)
    (zs : List ShareBytes) (q : Triple) (t : round)
    (kw : ∀ k ∈ keys, k.arr.length = 67) (nw : ∀ p ∈ ns, pairWidth p)
    (zw : ∀ z ∈ zs, z.arr.length = 66)
    (agg : rosterSum sp (rosterHash sp keys) keys keys.length = some q)
    (count : ns.length = keys.length) (size : zs.length = keys.length)
    (checked : CheckedPrefix keys ws ns t zs zs.length) :
    Triple.roundInputs sp (keys.map keyWire) (ns.map nonceWire)
      (zs.map fun z => transcriptBytes z.arr)
      ((List.range keys.length).map (signerAt sp keys ws ns zs)) := by
  unfold Triple.roundInputs
  simp only [List.length_map,List.length_range,count,size,key_list,Array.empty_append]
  refine ⟨trivial,trivial,trivial,?_⟩
  intro i hi
  have hn : i < ns.length := by omega
  have hz : i < zs.length := by omega
  obtain ⟨_,test⟩ := checked i hz zs[i] (List.getElem?_eq_getElem hz)
  rw [partial_equation_iff] at test
  obtain ⟨k,u,v,pk,first,second,_⟩ := test
  simp only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hn,Option.getD_some]
    at pk first second
  have widths := nw ns[i] (List.getElem_mem hn)
  simp only [List.getElem_map,List.getElem_range,signerAt,List.getElem?_map,
    List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hn,List.getElem?_eq_getElem hz,
    Option.getD_some,Option.map_some]
  refine ⟨keyWire keys[i],keyWire ns[i].First',keyWire ns[i].Second',transcriptBytes zs[i].arr,
    rfl,rfl,rfl,wire_read _ (kw _ (List.getElem_mem hi)) _ pk,
    wire_read _ widths.1 _ first,wire_read _ widths.2 _ second,?_,rfl,
    coefficient_live sp keys _ i q _ agg hi (List.getElem?_eq_getElem hi),rfl⟩
  simp [transcriptBytes,zw _ (List.getElem_mem hz)]

end Perennial
