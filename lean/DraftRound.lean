import DraftShare

namespace P521.Spec.Triple
open WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

noncomputable def materialize (a : Triple) := affinePoint (Batch.value a)

theorem parsed_finite (a : Triple) (ok : parsed a) :
    represents a.coords (Batch.value a) ∧
      ∃ x y : K, ∃ h : curve.Nonsingular x y, Batch.value a = .some _ _ h := by
  obtain ⟨tag,bs,h⟩ := ok
  obtain ⟨_,_,_,_,rep⟩ := decoded_represents tag bs a h
  rw [Batch.value_eq _ _ rep]
  exact ⟨rep,_,_,_,rfl⟩

theorem parsed_unpack (a : Triple) (ok : parsed a) :
    unpack (pack (materialize a)) = some (materialize a) := by
  obtain ⟨x,y,h,eq⟩ := (parsed_finite _ ok).2
  rw [materialize,eq]
  exact unpack_pack _ _ h

noncomputable def pairBytes (s : RawSigner) :=
  pack (materialize s.first) ++ pack (materialize s.second)

noncomputable def pairPoints (s : RawSigner) :=
  (materialize s.first,materialize s.second)

private theorem parse_pairs (xs : List RawSigner)
    (ok : ∀ s ∈ xs, parsed s.first ∧ parsed s.second) :
    (xs.map pairBytes).mapM (fun pair => do
      guard (pair.size = 134)
      return (← unpack (pair.extract 0 67), ← unpack (pair.extract 67 134))) =
        some (xs.map pairPoints) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have valid := ok s (by simp)
    have size (a : Triple) : (pack (materialize a)).size = 67 := by simp [pack,be]
    let a := pack (materialize s.first)
    let b := pack (materialize s.second)
    have ha : a.size = 67 := size _
    have hb : b.size = 67 := size _
    have len : (pairBytes s).size = 134 := by simp [pairBytes,size]
    have left : (pairBytes s).extract 0 67 = a := by
      change (a ++ b).extract 0 67 = a
      rw [← ha,Array.extract_append_left]
      simp
    have right : (pairBytes s).extract 67 134 = b := by
      change (a ++ b).extract 67 134 = b
      rw [show 134 = a.size + b.size by omega,← ha,Array.extract_append_right]
      simp
    rw [List.map_cons,List.mapM_cons,ih (fun t ht => ok t (by simp [ht]))]
    simp only [len,left,right,guard_true,pure_bind,a,b,parsed_unpack _ valid.1,
      parsed_unpack _ valid.2,Option.bind_eq_bind,Option.bind_some]
    rfl

private theorem raw_sum (xs : List RawSigner) (term : RawSigner → Triple)
    (ok : ∀ s ∈ xs, parsed (term s)) :
    represents (rawSum xs term).coords (xs.map (Batch.value ∘ term)).sum ∧
    (rawSum xs term).z < p := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨⟨1,one_ne_zero,?_⟩,(by decide : 0 < p)⟩
    simp [rawSum,coords,Projective.scale,xyz]
  | append_singleton xs s ih =>
    have prev := (ih (fun t ht => ok t (by simp [ht]))).1
    simp only [rawSum,List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append,
      List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact ⟨sum_correct _ _ prev (parsed_finite _ (ok s (by simp))).1,Nat.mod_lt _ (by decide)⟩

private theorem finite_pack (a : Triple) (q : curve.Point) (rep : represents a.coords q)
    (small : a.z < p) (bs : Bytes) (enc : secBytes a bs) :
    (affinePoint q).z ≠ 0 ∧ pack (affinePoint q) = bs := by
  obtain ⟨x,y,h,rfl,hx,hy⟩ := finite_coords _ _ rep small enc.1
  rw [enc.2,hx,hy]
  refine ⟨one_ne_zero,?_⟩
  simp only [pack,affinePoint,UInt8.ofNat_add]
  rfl

-- Replay the two nonce columns before computing the binding hash.
-- The combined nonce determines both the parity and the challenge.
theorem prepare_round (sp : Profile) (g : Roster) (m rx : Bytes) (xs : List RawSigner)
    (b e odd : Nat) (count : xs.length = g.keys.length)
    (unique : (xs.map pairBytes).eraseDups = xs.map pairBytes)
    (ok : ∀ s ∈ xs, parsed s.first ∧ parsed s.second)
    (trace : roundTrace sp g.pk m (rawSum xs RawSigner.first)
      (rawSum xs RawSigner.second) b e odd rx) :
    ∃ r, Spec.prepare sp g m (xs.map pairBytes) = some r ∧
      r.pairs = xs.map pairPoints ∧ r.binding = b ∧ r.challenge = e ∧
      r.nonce.y%2 = odd ∧ be 66 r.nonce.x = rx := by
  obtain ⟨aa,cc,first,second,binding,live,coord,sign,challenge⟩ := trace
  let u := (xs.map (Batch.value ∘ RawSigner.first)).sum
  let v := (xs.map (Batch.value ∘ RawSigner.second)).sum
  obtain ⟨au,su⟩ := raw_sum xs RawSigner.first (fun s hs => (ok s hs).1)
  obtain ⟨av,sv⟩ := raw_sum xs RawSigner.second (fun s hs => (ok s hs).2)
  obtain ⟨fu,pu⟩ := finite_pack _ u au su _ first
  obtain ⟨fv,pv⟩ := finite_pack _ v av sv _ second
  have left : plus ((xs.map pairPoints).map Prod.fst) = affinePoint u := by
    unfold u
    rw [← plus_correct,List.map_map,List.map_map]
    rfl
  have right : plus ((xs.map pairPoints).map Prod.snd) = affinePoint v := by
    unfold v
    rw [← plus_correct,List.map_map,List.map_map]
    rfl
  have combined : plus [affinePoint u,times b (affinePoint v)] = affinePoint (u+b • v) := by
    rw [times_correct]
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
      plus_correct [u,b • v]
  have hb : b < n := by rw [binding]; exact Nat.mod_lt _ prime_n.pos
  have rep := sum_correct _ _ au (mul_correct _ av b (lt_trans hb (by decide)))
  obtain ⟨x,y,h,eq,hx,hy⟩ := finite_coords _ (u+b • v) rep (Nat.mod_lt _ (by decide)) live
  rw [hx] at coord
  rw [hy] at sign
  have size : (xs.map pairBytes).length = g.keys.length := by rw [List.length_map,count]
  have guards := And.intro size unique
  have finite := And.intro fu fv
  rw [eq] at combined
  refine ⟨⟨xs.map pairPoints,b,⟨x.val,y.val,1⟩,e⟩,?_,rfl,rfl,rfl,sign.symm,coord.symm⟩
  simp only [Spec.prepare,guards,and_self,guard_true,pure_bind,parse_pairs xs ok]
  simp only [Option.bind_eq_bind,Option.bind_some,left,right,pu,pv,← binding,combined]
  unfold guard
  rw [ite_eq_left finite]
  simp only [affinePoint,← coord,← challenge]
  rfl

theorem reencode (a : Triple) (ok : parsed a) :
    ∃ tag bs, pack (materialize a) = #[tag] ++ bs ∧ bs.size = 66 ∧ decoded tag bs a := by
  obtain ⟨tag,bs,parse⟩ := ok
  obtain ⟨y,h,small,parity,rep⟩ := decoded_represents _ _ _ parse
  have tagEq : 2+(y.val%2).toUInt8 = tag := by
    rw [parity]
    change 2 + UInt8.ofNat (tag-2).toNat = tag
    rw [UInt8.ofNat_toNat]
    apply UInt8.toBitVec_inj.mp
    rw [UInt8.toBitVec_add,UInt8.toBitVec_sub,BitVec.add_comm,BitVec.sub_add_cancel]
  refine ⟨tag,be 66 (num bs),?_,by simp [be],?_⟩
  · rw [materialize,Batch.value_eq _ _ rep]
    simp only [pack,affinePoint,tagEq,ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt small]
  · unfold decoded
    rw [num_be _ _ (lt_trans small (by decide))]
    exact parse

def responseBytes (s : RawSigner) := be 66 s.z

private theorem raw_total (xs : List RawSigner) (a : Nat) (small : a < n) :
    xs.foldl (fun z s => (z+s.z)%n) a = (a+(xs.map RawSigner.z).sum)%n := by
  induction xs generalizing a with
  | nil => simp [Nat.mod_eq_of_lt small]
  | cons s xs ih =>
    rw [List.foldl_cons,ih _ (Nat.mod_lt _ prime_n.pos),Nat.mod_add_mod,
      List.map_cons,List.sum_cons,Nat.add_assoc]

-- Reconstruct the draft inputs from a checked projective round.
-- The caller supplies the matching roster and distinct nonce pairs.
-- The final verification follows from the checked shares.
theorem combine_round (sp : Profile) (g : Roster) (m rx : Bytes) (xs : List RawSigner)
    (b e odd total : Nat)
    (keys : g.keys = xs.map (fun s => pack (materialize s.key)))
    (weights : g.weights = xs.map RawSigner.weight)
    (unique : (xs.map pairBytes).eraseDups = xs.map pairBytes)
    (checked : checkedRound sp g.pk m rx xs b e odd total) :
    combine sp g m (xs.map pairBytes) (xs.map responseBytes) =
      some (rx ++ be 66 total) := by
  have pass := checked_round_accepted _ _ _ _ _ _ _ _ _ checked
  obtain ⟨_,pk,trace,ready,sum⟩ := checked
  have count : xs.length = g.keys.length := by rw [keys,List.length_map]
  have parsedPairs : ∀ s ∈ xs, parsed s.first ∧ parsed s.second :=
    fun s hs => ⟨(ready s hs).2.1,(ready s hs).2.2.1⟩
  obtain ⟨r,prep,pairs,binding,challenge,sign,x⟩ :=
    prepare_round sp g m rx xs b e odd count unique parsedPairs trace
  have width : g.pk.size = 66 := by rw [pk]; simp [be]
  have hb : r.binding < n := by
    obtain ⟨_,_,_,_,hashEq,_⟩ := trace
    rw [binding,hashEq]
    exact Nat.mod_lt _ prime_n.pos
  have decode : (xs.map responseBytes).map num = xs.map RawSigner.z := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s hs
    have small := (ready s hs).2.2.2.2.2.1
    exact num_be 66 s.z (lt_trans small (by decide))
  have result : ((xs.map responseBytes).map num).sum%n = total := by
    rw [sum,raw_total xs 0 (by decide),Nat.zero_add,decode]
  apply (combine_exact sp g m _ _ _ width).mpr
  refine ⟨by rw [List.length_map,count],r,prep,?_,?_⟩
  · rintro ⟨bs,i⟩ member
    have slot := List.mem_zipIdx_iff_getElem?.mp member
    simp only [List.getElem?_map] at slot
    obtain ⟨s,idx,rfl⟩ := Option.map_eq_some_iff.mp slot
    have hs := List.mem_of_getElem? idx
    obtain ⟨key,first,second,_,_,small,test⟩ := ready s hs
    obtain ⟨tag,body,wire,len,parse⟩ := reencode _ key
    have atKey : g.keys[i]? = some (#[tag] ++ body) := by
      rw [keys,List.getElem?_map,idx,Option.map_some,wire]
    have atWeight : g.weights[i]? = some s.weight := by
      rw [weights,List.getElem?_map,idx]; rfl
    have atPair : r.pairs[i]? = some (pairPoints s) := by
      rw [pairs,List.getElem?_map,idx]; rfl
    apply (checkShare_exact g r i (responseBytes s) s.key s.first s.second s.weight tag body
      atKey len parse atWeight atPair (parsed_finite _ first).1 (parsed_finite _ second).1 hb).mpr
    rw [responseBytes,num_be _ _ (lt_trans small (by decide)),binding,challenge,sign]
    exact ⟨by simp [be],small,test⟩
  · dsimp only
    rw [x,result]
    exact ⟨pass,rfl⟩

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.parsed_finite, ``P521.Spec.Triple.parsed_unpack,
      ``P521.Spec.Triple.prepare_round, ``P521.Spec.Triple.reencode,
      ``P521.Spec.Triple.combine_round] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
