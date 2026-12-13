import DraftHD

namespace P521.Spec

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private theorem field_at (before field after : Bytes) (i j : Nat)
    (start : before.size = i) (stop : i + field.size = j) :
    (before ++ field ++ after).extract i j = field := by
  subst i j
  rw [Array.extract_append,Array.size_append,Nat.sub_self,Array.extract_append_right]
  simp

private theorem fields (depth i : Nat) (kind : UInt8) (parent chain key : Bytes)
    (hd : depth < 256) (hp : parent.size = 4) (hi : i < 2^32)
    (hc : chain.size = 64) (hk : key.size = 67) :
    let raw := text "P521" ++ #[2,1,kind,depth.toUInt8] ++ parent ++ be 4 i ++ chain ++ key
    raw.size = 147 ∧ raw.extract 0 6 = text "P521" ++ #[2,1] ∧
    raw[6]! = kind ∧ raw[7]!.toNat = depth ∧ raw.extract 8 12 = parent ∧
    num (raw.extract 12 16) = i ∧ raw.extract 16 80 = chain ∧ raw.extract 80 147 = key := by
  let a := text "P521" ++ #[2,1,kind,depth.toUInt8]
  have ha : a.size = 8 := rfl
  have hb : (be 4 i).size = 4 := by simp [be]
  change (a ++ parent ++ be 4 i ++ chain ++ key).size = _ ∧ _
  refine ⟨by simp [ha,hp,hb,hc,hk],?_,?_,?_,?_,?_,?_,?_⟩
  · change (a ++ parent ++ be 4 i ++ chain ++ key).extract 0 6 = _
    simp only [Array.extract_append,Array.size_append,ha,hp,hb,hc]
    simp
    rfl
  · change (a ++ parent ++ be 4 i ++ chain ++ key)[6]! = _
    rw [getElem!_pos _ _ (by simp [ha,hp,hb,hc,hk])]
    repeat rw [Array.getElem_append_left (by simp [ha,hp,hb,hc])]
    rfl
  · change (a ++ parent ++ be 4 i ++ chain ++ key)[7]!.toNat = _
    rw [getElem!_pos _ _ (by simp [ha,hp,hb,hc,hk])]
    repeat rw [Array.getElem_append_left (by simp [ha,hp,hb,hc])]
    change depth % 256 = depth
    exact Nat.mod_eq_of_lt hd
  · rw [Array.append_assoc,Array.append_assoc]
    exact field_at a parent _ _ _ ha (by omega)
  · rw [Array.append_assoc,field_at _ (be 4 i) _ _ _ (by simp [hp]; rfl) (by omega)]
    exact Triple.num_be 4 i hi
  · exact field_at (a ++ parent ++ be 4 i) chain key _ _ (by simp [ha,hp,hb]) (by omega)
  · have last := field_at (a ++ parent ++ be 4 i ++ chain) key #[] 80 147
      (by simp [ha,hp,hb,hc]) (by omega)
    rw [Array.append_empty] at last
    exact last

private theorem read_fields (raw : Bytes) (value : Nat × Bytes × Nat × Bytes × Bytes)
    (ok : readNode raw = some value) :
    value = (raw[7]!.toNat,raw.extract 8 12,num (raw.extract 12 16),
      raw.extract 16 80,raw.extract 80 147) := by
  unfold readNode at ok
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact (Option.some.inj h).symm
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact (Option.some.inj h).symm

-- Only a successful import can complete an export. Check that the
-- decoded values are the fields supplied by the caller, in order.
theorem node_roundtrip (depth : Nat) (parent : Bytes) (i : Nat) (chain key raw : Bytes)
    (written : writeNode depth parent i chain key = some raw) :
    raw.size = 147 ∧ readNode raw = some (depth,parent,i,chain,key) := by
  unfold writeNode at written
  obtain ⟨_,shape,rest⟩ := Option.bind_eq_some_iff.mp written
  simp only [guard] at shape
  split at shape
  · rename_i good
    obtain ⟨hd,hp,hi,hc,hk⟩ := good
    obtain ⟨v,parsed,wire⟩ := Option.bind_eq_some_iff.mp rest
    have eq := Option.some.inj wire
    subst raw
    let kind : UInt8 := if key[0]! = 0 then 0 else 1
    obtain ⟨len,_,_,d,p,j,c,k⟩ := fields depth i kind parent chain key hd hp hi hc hk
    have values := read_fields _ v parsed
    rw [d,p,j,c,k] at values
    exact ⟨len,parsed.trans (congrArg some values)⟩
  · contradiction

def nodeValid (depth : Nat) (parent : Bytes) (i : Nat) (chain key : Bytes) : Prop :=
  depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 67 ∧
  (depth ≠ 0 ∨ (parent = be 4 0 ∧ i = 0)) ∧
  (if key[0]! = 0 then 0 < num key ∧ num key < n else (unpack key).isSome)

theorem node_export (depth : Nat) (parent : Bytes) (i : Nat) (chain key : Bytes) :
    (writeNode depth parent i chain key).isSome ↔ nodeValid depth parent i chain key := by
  let kind : UInt8 := if key[0]! = 0 then 0 else 1
  let wire := text "P521" ++ #[2,1,kind,depth.toUInt8] ++ parent ++ be 4 i ++ chain ++ key
  have test : (writeNode depth parent i chain key).isSome ↔
      (depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 67) ∧
      (readNode wire).isSome := by
    unfold writeNode
    by_cases shape : depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 67
    · simp only [shape,guard,ite_true,pure,Option.bind_eq_bind,Option.bind_some,true_and]
      change ((readNode wire).bind fun _ => some wire).isSome = true ↔ _
      cases readNode wire <;> simp
    · simp only [guard,shape,false_and]
      simp
  rw [test]
  by_cases shape : depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 67
  · obtain ⟨hd,hp,hi,hc,hk⟩ := shape
    obtain ⟨len,magic,tag,d,p,j,c,k⟩ := fields depth i kind parent chain key hd hp hi hc hk
    unfold readNode wire
    simp only [len,magic,tag,d,p,j,c,k,nodeValid,hd,hp,hi,hc,hk,true_and]
    by_cases root : depth ≠ 0 ∨ (parent = be 4 0 ∧ i = 0)
    · by_cases priv : key[0]! = 0
      · simp [root,kind,priv,guard]
        split <;> simp [*]
      · cases unpack key <;> simp [root,kind,priv,guard]
    · simp [guard,root]
  · exact iff_of_false (fun h => shape h.1) fun h =>
      shape ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem num_bound (bs : Bytes) : num bs < 256^bs.size := by
  rw [← (show bs.toList.toArray = bs from Array.toArray_toList)]
  generalize bs.toList = xs
  rw [num,← Array.foldl_toList,List.toList_toArray,List.size_toArray]
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton xs x ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,pow_succ]
    have small := x.toNat_lt
    omega

private theorem accepted_guard {p : Prop} [Decidable p] {u : Unit}
    (ok : (guard p : Option Unit) = some u) : p := by
  by_contra bad
  simp [guard,bad] at ok

private theorem header (raw : Bytes) (value : Nat × Bytes × Nat × Bytes × Bytes)
    (ok : readNode raw = some value) :
    raw.size = 147 ∧ raw.extract 0 6 = text "P521" ++ #[2,1] ∧
      (if (raw.extract 80 147)[0]! = 0 then (0 : UInt8) else 1) = raw[6]! := by
  unfold readNode at ok
  obtain ⟨_,head,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  have headerOk := accepted_guard head
  refine ⟨headerOk.1,headerOk.2,?_⟩
  dsimp only at rest
  split at rest
  · rename_i priv
    obtain ⟨_,valid,_⟩ := Option.bind_eq_some_iff.mp rest
    rw [ite_eq_left (accepted_guard valid).1,priv]
  · obtain ⟨_,pub,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,parsed,_⟩ := Option.bind_eq_some_iff.mp rest
    unfold unpack at parsed
    obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨_,tag,_⟩ := Option.bind_eq_some_iff.mp parsed
    have good := accepted_guard tag
    rw [accepted_guard pub,ite_eq_right]
    intro zero
    simp [zero] at good

private theorem one_byte (raw : Bytes) (i : Nat) (h : i < raw.size) :
    #[raw[i]!] = raw.extract i (i+1) := by
  apply Array.ext
  · simp; omega
  intro j hj _
  have eq : j = 0 := by simp at hj; omega
  subst j
  simp [getElem!_pos raw i h]

-- A successful import determines the original header, including the
-- key kind. Re-export therefore preserves the complete byte string.
theorem node_canonical (raw : Bytes) (depth : Nat) (parent : Bytes) (i : Nat)
    (chain key : Bytes) (ok : readNode raw = some (depth,parent,i,chain,key)) :
    writeNode depth parent i chain key = some raw := by
  obtain ⟨len,magic,kind⟩ := header _ _ ok
  have parts := read_fields _ _ ok
  simp only [Prod.mk.injEq] at parts
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := parts
  have width : (raw.extract 12 16).size = 4 := by simp [len]
  have idx := num_bound (raw.extract 12 16)
  rw [width] at idx
  have valid : raw[7]!.toNat < 256 ∧ (raw.extract 8 12).size = 4 ∧
      num (raw.extract 12 16) < 2^32 ∧ (raw.extract 16 80).size = 64 ∧
      (raw.extract 80 147).size = 67 :=
    ⟨UInt8.toNat_lt _,by simp [len],idx,by simp [len],by simp [len]⟩
  have fixed : be 4 (num (raw.extract 12 16)) = raw.extract 12 16 := by
    rw [← width,Triple.be_num]
  have head : text "P521" ++ #[(2 : UInt8),1,raw[6]!,raw[7]!] = raw.extract 0 8 := by
    rw [show text "P521" ++ #[(2 : UInt8),1,raw[6]!,raw[7]!] =
      text "P521" ++ #[(2 : UInt8),1] ++ #[raw[6]!] ++ #[raw[7]!] by rfl,← magic,
      one_byte raw 6 (by omega),one_byte raw 7 (by omega),Array.extract_append_extract]
    exact Array.extract_append_extract
  have whole : raw.extract 0 8 ++ raw.extract 8 12 ++ raw.extract 12 16 ++
      raw.extract 16 80 ++ raw.extract 80 147 = raw := by
    rw [Array.extract_append_extract]
    change raw.extract 0 12 ++ _ ++ _ ++ _ = _
    rw [Array.extract_append_extract]
    change raw.extract 0 16 ++ _ ++ _ = _
    rw [Array.extract_append_extract]
    change raw.extract 0 80 ++ _ = _
    rw [Array.extract_append_extract]
    change raw.extract 0 147 = raw
    rw [← len,Array.extract_size]
  unfold writeNode guard
  rw [ite_eq_left valid]
  simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_some,kind,UInt8.ofNat_toNat,
    head,fixed,whole,ok]

end P521.Spec


open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.num_bound, ``P521.Spec.node_export, ``P521.Spec.node_roundtrip, ``P521.Spec.node_canonical] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
