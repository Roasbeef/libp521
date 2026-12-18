import Drafts
import PackedBytes

/-! The final signature has one header followed by the two 65-byte tails.
    The transcript still takes the full packed point, including its original
    first byte. This codec acts only at the boundary of the verifier. -/
namespace P521.Spec.Compact

-- The two headers are y000000x and 0000000s. Keep y and x in place.
def join (r s : UInt8) := (r.toNat + 2*s.toNat).toUInt8
def pointHead (h : UInt8) := (h.toNat/128*128 + h.toNat%2).toUInt8
def scalarHead (h : UInt8) := (h.toNat/2%2).toUInt8

def packList : List UInt8 → Option (List UInt8)
  | [] => none
  | r :: tail =>
    let x := tail.take 65
    match tail.drop 65 with
    | [] => none
    | s :: z =>
      if x.length = 65 ∧ z.length = 65 ∧ r.toNat%128 < 2 ∧ s.toNat < 2 then
        some (join r s :: (x ++ z))
      else none

def unpackList : List UInt8 → Option (List UInt8)
  | [] => none
  | h :: tail =>
    let x := tail.take 65
    let z := tail.drop 65
    if x.length = 65 ∧ z.length = 65 ∧ h.toNat%128 < 4 then
      some (pointHead h :: (x ++ scalarHead h :: z))
    else none

def encode (full : Bytes) : Option Bytes :=
  (packList full.toList).map List.toArray

def decode (wire : Bytes) : Option Bytes :=
  (unpackList wire.toList).map List.toArray

-- The parser checks the framing above. Point and scalar validation remain
-- in the existing verifier, which hashes the recovered 66-byte point.
def verify (sp : Profile) (pk m wire : Bytes) : Bool :=
  match decode wire with
  | none => false
  | some full => Spec.verify sp pk m full

private theorem headers (r s : UInt8) (hr : r.toNat%128 < 2) (hs : s.toNat < 2) :
    (join r s).toNat%128 < 4 ∧ pointHead (join r s) = r ∧ scalarHead (join r s) = s := by
  have := r.toNat_lt
  have small : (join r s).toNat = r.toNat + 2*s.toNat := by
    change (r.toNat + 2*s.toNat) % 256 = _
    omega
  refine ⟨by rw [small]; omega,?_,?_⟩
  · apply UInt8.toNat_inj.mp
    change ((join r s).toNat/128*128 + (join r s).toNat%2)%256 = _
    rw [small]
    omega
  · apply UInt8.toNat_inj.mp
    change ((join r s).toNat/2%2)%256 = _
    rw [small]
    omega

private theorem header (h : UInt8) (hh : h.toNat%128 < 4) :
    (pointHead h).toNat%128 < 2 ∧ (scalarHead h).toNat < 2 ∧
    join (pointHead h) (scalarHead h) = h := by
  have := h.toNat_lt
  have rp : (pointHead h).toNat = (h.toNat/128*128+h.toNat%2)%256 := rfl
  have sp : (scalarHead h).toNat = (h.toNat/2%2)%256 := rfl
  refine ⟨by omega,by omega,?_⟩
  apply UInt8.toNat_inj.mp
  change ((pointHead h).toNat + 2*(scalarHead h).toNat)%256 = _
  omega

private theorem splitOff (x z : List UInt8) (hx : x.length = 65) :
    (x ++ z).take 65 = x ∧ (x ++ z).drop 65 = z := by
  rw [← hx,List.take_left,List.drop_left]
  exact ⟨rfl,rfl⟩

theorem encode_parts (r s : UInt8) (x z : List UInt8)
    (hx : x.length = 65) (hz : z.length = 65)
    (hr : r.toNat%128 < 2) (hs : s.toNat < 2) :
    encode (r :: (x ++ s :: z)).toArray = some (join r s :: (x ++ z)).toArray := by
  obtain ⟨first,rest⟩ := splitOff x (s :: z) hx
  simp [encode,packList,first,rest,hx,hz,hr,hs]

theorem decode_parts (h : UInt8) (x z : List UInt8)
    (hx : x.length = 65) (hz : z.length = 65) (hh : h.toNat%128 < 4) :
    decode (h :: (x ++ z)).toArray =
      some (pointHead h :: (x ++ scalarHead h :: z)).toArray := by
  obtain ⟨first,rest⟩ := splitOff x z hx
  simp [decode,unpackList,first,rest,hx,hz,hh]

private theorem left (a b : List UInt8) (ok : packList a = some b) :
    unpackList b = some a ∧ b.length = 131 := by
  cases a with
  | nil => contradiction
  | cons r tail =>
    simp only [packList] at ok
    split at ok
    · contradiction
    rename_i s z splitTail
    split at ok
    · rename_i valid
      obtain ⟨hx,hz,hr,hs⟩ := valid
      obtain ⟨hh,hp,hs'⟩ := headers r s hr hs
      have parts := List.take_append_drop 65 tail
      rw [splitTail] at parts
      obtain rfl := (Option.some.inj ok).symm
      constructor
      · obtain ⟨first,rest⟩ := splitOff _ z hx
        simp only [unpackList,first,rest]
        simp only [hx,hz,hh,ite_true,and_self,hp,hs',parts]
      · simp [hx,hz]
    · contradiction

private theorem right (a b : List UInt8) (ok : unpackList a = some b) :
    packList b = some a ∧ a.length = 131 := by
  cases a with
  | nil => contradiction
  | cons h tail =>
    simp only [unpackList] at ok
    split at ok
    · rename_i valid
      obtain ⟨hx,hz,hh⟩ := valid
      obtain ⟨hr,hs,hj⟩ := header h hh
      obtain rfl := (Option.some.inj ok).symm
      constructor
      · obtain ⟨first,rest⟩ := splitOff _ (scalarHead h :: tail.drop 65) hx
        simp only [packList,first,rest]
        simp only [hx,hz,hr,hs,ite_true,and_self,hj,List.take_append_drop]
      · simp at hz ⊢
        omega
    · contradiction

theorem decode_encode {full wire : Bytes} (ok : encode full = some wire) :
    decode wire = some full ∧ wire.size = 131 := by
  obtain ⟨a,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨back,len⟩ := left _ _ hit
  simp [decode,back,len]

theorem encode_decode {wire full : Bytes} (ok : decode wire = some full) :
    encode full = some wire ∧ wire.size = 131 := by
  obtain ⟨a,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨back,len⟩ := right _ _ hit
  simpa [encode,back] using len

theorem unique {wire wire' full : Bytes}
    (a : decode wire = some full) (b : decode wire' = some full) : wire = wire' :=
  Option.some.inj ((encode_decode a).1.symm.trans (encode_decode b).1)

theorem verify_iff (sp : Profile) (pk m wire : Bytes) :
    verify sp pk m wire = true ↔
    ∃ full, encode full = some wire ∧ Spec.verify sp pk m full = true := by
  constructor
  · unfold verify
    split
    · intro bad; contradiction
    · rename_i full ok
      exact fun good => ⟨full,(encode_decode ok).1,good⟩
  · rintro ⟨full,ok,good⟩
    rw [verify,(decode_encode ok).1]
    exact good

set_option exponentiation.threshold 2048

-- The two bounds are already checked by the 132-byte verifier.
theorem available (r s : Bytes) (hr : r.size = 66) (hs : s.size = 66)
    (x : num r % 2^527 < p) (resp : num s < n) :
    ∃ wire, encode (r ++ s) = some wire := by
  rw [← (show r.toList.toArray = r from Array.toArray_toList)] at hr x ⊢
  rw [← (show s.toList.toArray = s from Array.toArray_toList)] at hs resp ⊢
  generalize r.toList = rs at hr x ⊢
  generalize s.toList = ss at hs resp ⊢
  obtain _|⟨a,xs⟩ := rs
  · contradiction
  obtain _|⟨b,ys⟩ := ss
  · contradiction
  simp only [List.size_toArray,List.length_cons,Nat.succ.injEq] at hr hs
  have hx : xs.length = 65 := by omega
  have hy : ys.length = 65 := by omega
  rw [num_cons,hx] at x
  rw [num_cons,hy] at resp
  have small := num_tail_bound xs
  rw [hx] at small
  have ha : a.toNat%128 < 2 := by
    have := a.toNat_lt
    unfold p B at x
    omega
  have hb : b.toNat < 2 := by
    unfold n at resp
    omega
  rw [show (a :: xs).toArray ++ (b :: ys).toArray = (a :: (xs ++ b :: ys)).toArray by
    apply Array.toList_inj.mp; simp]
  exact ⟨_,encode_parts a b xs ys hx hy ha hb⟩

private theorem guarded {P : Prop} [Decidable P] {v : Unit}
    (ok : (guard P : Option Unit) = some v) : P := by
  by_cases h : P
  · exact h
  · simp [guard,h] at ok

-- Every signature that the packed verifier accepts has one compact encoding.
-- The compact verifier accepts that encoding under the same key and message.
theorem complete (sp : Profile) (pk m full : Bytes)
    (ok : Spec.verify sp pk m full = true) :
    ∃ wire, wire.size = 131 ∧ decode wire = some full ∧ verify sp pk m wire = true ∧
      ∀ other, decode other = some full → other = wire := by
  unfold Spec.verify at ok
  cases parse : equation sp pk m full with
  | none => rw [parse] at ok; contradiction
  | some t =>
    unfold equation at parse
    obtain ⟨_,size,rest⟩ := Option.bind_eq_some_iff.mp parse
    have len := guarded size
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,lift,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,small,_⟩ := Option.bind_eq_some_iff.mp rest
    have h := guarded small
    unfold unpack at lift
    rw [ite_eq_left (by simp [len])] at lift
    unfold liftX at lift
    obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp lift
    have x := (guarded first).2
    rw [Triple.num_be _ _ (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^527)) (by decide))] at x
    obtain ⟨wire,encoded⟩ := available (full.extract 0 66) (full.extract 66 132)
      (by simp [len]) (by simp [len]) x h
    rw [Array.extract_append_extract] at encoded
    change encode (full.extract 0 132) = some wire at encoded
    rw [← len,Array.extract_size] at encoded
    obtain ⟨back,width⟩ := decode_encode encoded
    exact ⟨wire,width,back,(verify_iff sp pk m wire).mpr ⟨full,encoded,ok⟩,
      fun _ same => unique same back⟩

end P521.Spec.Compact

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Compact.decode_encode, ``P521.Spec.Compact.encode_decode,
      ``P521.Spec.Compact.unique, ``P521.Spec.Compact.verify_iff, ``P521.Spec.Compact.complete] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
