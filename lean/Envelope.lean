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
    (hc : chain.size = 64) (hk : key.size = 66) :
    let raw := text "P521" ++ #[3,1,kind,depth.toUInt8] ++ parent ++ be 4 i ++ chain ++ key
    raw.size = 146 ∧ raw.extract 0 6 = text "P521" ++ #[3,1] ∧
    raw[6]! = kind ∧ raw[7]!.toNat = depth ∧ raw.extract 8 12 = parent ∧
    num (raw.extract 12 16) = i ∧ raw.extract 16 80 = chain ∧ raw.extract 80 146 = key := by
  let a := text "P521" ++ #[3,1,kind,depth.toUInt8]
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
  · have last := field_at (a ++ parent ++ be 4 i ++ chain) key #[] 80 146
      (by simp [ha,hp,hb,hc]) (by omega)
    rw [Array.append_empty] at last
    exact last

private theorem read_fields (raw : Bytes) (value : UInt8 × Nat × Bytes × Nat × Bytes × Bytes)
    (ok : readNode raw = some value) :
    value = (raw[6]!,raw[7]!.toNat,raw.extract 8 12,num (raw.extract 12 16),
      raw.extract 16 80,raw.extract 80 146) := by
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
theorem node_roundtrip (kind : UInt8) (depth : Nat) (parent : Bytes) (i : Nat) (chain key raw : Bytes)
    (written : writeNode kind depth parent i chain key = some raw) :
    raw.size = 146 ∧ readNode raw = some (kind,depth,parent,i,chain,key) := by
  unfold writeNode at written
  obtain ⟨_,shape,rest⟩ := Option.bind_eq_some_iff.mp written
  simp only [guard] at shape
  split at shape
  · rename_i good
    obtain ⟨hd,hp,hi,hc,hk⟩ := good
    obtain ⟨v,parsed,wire⟩ := Option.bind_eq_some_iff.mp rest
    have eq := Option.some.inj wire
    subst raw
    obtain ⟨len,_,tag,d,p,j,c,k⟩ := fields depth i kind parent chain key hd hp hi hc hk
    have values := read_fields _ v parsed
    rw [tag,d,p,j,c,k] at values
    exact ⟨len,parsed.trans (congrArg some values)⟩
  · contradiction

def nodeValid (kind : UInt8) (depth : Nat) (parent : Bytes) (i : Nat) (chain key : Bytes) : Prop :=
  depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 66 ∧
  (depth ≠ 0 ∨ (parent = be 4 0 ∧ i = 0)) ∧
  (if kind = 0 then 0 < num key ∧ num key < n else kind = 1 ∧ (unpack key).isSome)

theorem node_export (kind : UInt8) (depth : Nat) (parent : Bytes) (i : Nat) (chain key : Bytes) :
    (writeNode kind depth parent i chain key).isSome ↔ nodeValid kind depth parent i chain key := by
  let wire := text "P521" ++ #[3,1,kind,depth.toUInt8] ++ parent ++ be 4 i ++ chain ++ key
  have test : (writeNode kind depth parent i chain key).isSome ↔
      (depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 66) ∧
      (readNode wire).isSome := by
    unfold writeNode
    by_cases shape : depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 66
    · simp only [shape,guard,ite_true,pure,Option.bind_eq_bind,Option.bind_some,true_and]
      change ((readNode wire).bind fun _ => some wire).isSome = true ↔ _
      cases readNode wire <;> simp
    · simp only [guard,shape,false_and]
      simp
  rw [test]
  by_cases shape : depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 66
  · obtain ⟨hd,hp,hi,hc,hk⟩ := shape
    obtain ⟨len,magic,tag,d,p,j,c,k⟩ := fields depth i kind parent chain key hd hp hi hc hk
    unfold readNode wire
    simp only [len,magic,tag,d,p,j,c,k,nodeValid,hd,hp,hi,hc,hk,true_and]
    by_cases root : depth ≠ 0 ∨ (parent = be 4 0 ∧ i = 0)
    · by_cases priv : kind = 0
      · simp [root,priv,guard]
        split <;> simp [*]
      · by_cases pub : kind = 1 <;> cases unpack key <;> simp [root,priv,pub,guard]
    · simp [guard,root]
  · exact iff_of_false (fun h => shape h.1) fun h =>
      shape ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

private theorem accepted_guard {p : Prop} [Decidable p] {u : Unit}
    (ok : (guard p : Option Unit) = some u) : p := by
  by_contra bad
  simp [guard,bad] at ok

private theorem header (raw : Bytes) (value : UInt8 × Nat × Bytes × Nat × Bytes × Bytes)
    (ok : readNode raw = some value) :
    raw.size = 146 ∧ raw.extract 0 6 = text "P521" ++ #[3,1] := by
  unfold readNode at ok
  obtain ⟨_,head,_⟩ := Option.bind_eq_some_iff.mp ok
  exact accepted_guard head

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
theorem node_canonical (raw : Bytes) (kind : UInt8) (depth : Nat) (parent : Bytes) (i : Nat)
    (chain key : Bytes) (ok : readNode raw = some (kind,depth,parent,i,chain,key)) :
    writeNode kind depth parent i chain key = some raw := by
  obtain ⟨len,magic⟩ := header _ _ ok
  have parts := read_fields _ _ ok
  simp only [Prod.mk.injEq] at parts
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := parts
  have width : (raw.extract 12 16).size = 4 := by simp [len]
  have idx := num_bound (raw.extract 12 16)
  rw [width] at idx
  have valid : raw[7]!.toNat < 256 ∧ (raw.extract 8 12).size = 4 ∧
      num (raw.extract 12 16) < 2^32 ∧ (raw.extract 16 80).size = 64 ∧
      (raw.extract 80 146).size = 66 :=
    ⟨UInt8.toNat_lt _,by simp [len],idx,by simp [len],by simp [len]⟩
  have fixed : be 4 (num (raw.extract 12 16)) = raw.extract 12 16 := by
    rw [← width,Triple.be_num]
  have head : text "P521" ++ #[(3 : UInt8),1,raw[6]!,raw[7]!] = raw.extract 0 8 := by
    rw [show text "P521" ++ #[(3 : UInt8),1,raw[6]!,raw[7]!] =
      text "P521" ++ #[(3 : UInt8),1] ++ #[raw[6]!] ++ #[raw[7]!] by rfl,← magic,
      one_byte raw 6 (by omega),one_byte raw 7 (by omega),Array.extract_append_extract]
    exact Array.extract_append_extract
  have whole : raw.extract 0 8 ++ raw.extract 8 12 ++ raw.extract 12 16 ++
      raw.extract 16 80 ++ raw.extract 80 146 = raw := by
    rw [Array.extract_append_extract]
    change raw.extract 0 12 ++ _ ++ _ ++ _ = _
    rw [Array.extract_append_extract]
    change raw.extract 0 16 ++ _ ++ _ = _
    rw [Array.extract_append_extract]
    change raw.extract 0 80 ++ _ = _
    rw [Array.extract_append_extract]
    change raw.extract 0 146 = raw
    rw [← len,Array.extract_size]
  unfold writeNode guard
  rw [ite_eq_left valid]
  simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_some,UInt8.ofNat_toNat,
    head,fixed,whole,ok]

end P521.Spec


open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.num_bound, ``P521.Spec.node_export, ``P521.Spec.node_roundtrip, ``P521.Spec.node_canonical] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
