import WaystoneProofs

namespace P521.Waystone
open Spec

set_option exponentiation.threshold 2048

-- Bit 2 of the signature header is bit 520 of the response. Unlike a
-- signing key, the response can be zero.
private def responseBit (h : UInt8) := (h &&& 4) >>> 2

def readSignature (sig : Bytes) : Option (J × Nat) :=
  if sig.size = 131 then
    let h := sig[0]!
    let s := num (#[responseBit h] ++ sig.extract 66 131)
    if 24 ≤ h ∧ h ≤ 31 ∧ s < n then
      (readPoint (#[h &&& 11] ++ sig.extract 1 66)).map (·, s)
    else none
  else none

private theorem be_head (x : Nat) : (be 66 x)[0]! = (x / 2^520).toUInt8 := by
  rw [getElem!_pos _ _ (by simp [be])]
  simp only [be,Array.getElem_map,Array.getElem_range,Nat.shiftRight_eq_div_pow]

private theorem head_append (a b : Bytes) (ha : 0 < a.size) :
    (a ++ b)[0]! = a[0]! := by
  rw [getElem!_pos _ _ (by simp; omega),Array.getElem_append_left ha,getElem!_pos a 0 ha]

private theorem head_tail (a : Bytes) (ha : 0 < a.size) :
    #[a[0]!] ++ a.extract 1 a.size = a := by
  have head : #[a[0]!] = a.extract 0 1 := by
    apply Array.ext
    · simp; omega
    intro i hi _
    have eq : i = 0 := by simp at hi; omega
    subst i
    simp [getElem!_pos a 0 ha]
  rw [head,Array.extract_append_extract,Nat.max_eq_right ha]
  exact Array.extract_size

private theorem compact_parts (a : Bytes) (s : Nat) (ha : a.size = 66) (hs : s < n) :
    compact (a ++ be 66 s) =
      #[join a[0]! (scalarHead s)] ++ a.extract 1 66 ++ (be 66 s).extract 1 66 := by
  have hb : (be 66 s).size = 66 := by simp [be]
  have tail : (a ++ be 66 s).extract 66 132 = be 66 s := by
    rw [show 132 = a.size + (be 66 s).size by omega,← ha,Array.extract_append_right]
    simp
  rw [compact,head_append _ _ (by omega),tail,Triple.num_be _ _ (lt_trans hs (by decide))]
  simp only [Array.extract_append,ha]
  simp [show a.extract 67 132 = #[] from Array.extract_eq_empty_of_le (by omega)]

private theorem read_parts (h : UInt8) (x z : Bytes) (hx : x.size = 65) (hz : z.size = 65) :
    readSignature (#[h] ++ x ++ z) =
      let s := num (#[responseBit h] ++ z)
      if 24 ≤ h ∧ h ≤ 31 ∧ s < n then
        (readPoint (#[h &&& 11] ++ x)).map (·, s)
      else none := by
  rw [readSignature,ite_eq_left (by simp [hx,hz]),head_append _ _ (by simp),head_append _ _ (by simp)]
  simp only [Array.extract_append,Array.size_append,Array.size_singleton,hx]
  simp [show x.extract 65 130 = #[] from Array.extract_eq_empty_of_le (by omega),
    show x.extract 0 65 = x by rw [← hx,Array.extract_size],
    show z.extract 0 65 = z by rw [← hz,Array.extract_size]]

private theorem split_header : ∀ (x : Fin 4) (b : Fin 2),
    let r := (8+x.val).toUInt8
    let h := join r (16+4*b.val).toUInt8
    24 ≤ h ∧ h ≤ 31 ∧ h &&& 11 = r ∧ responseBit h = b.val.toUInt8 := by decide

private theorem join_header : ∀ (i : Fin 8),
    let h := (24+i.val).toUInt8
    join (h &&& 11) (16 + 4*(responseBit h).toNat).toUInt8 = h := by decide

theorem read_signature (r : J) (s : Nat) (hr : readPoint (point r) = some r) (hs : s < n) :
    readSignature (compact (point r ++ be 66 s)) = some (r,s) := by
  have hn : n < 2^521 := by decide
  have hx : r.x < p := by
    obtain ⟨_,x,y,_,rfl⟩ := point_canonical _ _ hr
    exact modulus_eq ▸ x.val_lt
  have hp : p < 2^521 := by decide
  have ha : (point r).size = 66 := by simp [point,be]
  have hb : (be 66 s).size = 66 := by simp [be]
  let i := pointWord r.x r.y / 2^520
  have hi : 8 ≤ i ∧ i < 12 := by unfold i pointWord; omega
  have hh := split_header ⟨i-8,by omega⟩ ⟨s/2^520,by omega⟩
  dsimp only at hh
  rw [show 8+(i-8) = i by omega] at hh
  have hd : (point r)[0]! = i.toUInt8 := be_head _
  rw [compact_parts _ _ ha hs,read_parts _ _ _ (by simp [ha]) (by simp [hb]),hd]
  unfold scalarHead scalarTag
  dsimp only
  have ra := head_tail (point r) (by omega)
  have rb := head_tail (be 66 s) (by omega)
  rw [ha,hd] at ra
  rw [hb,be_head] at rb
  rw [hh.2.2.1,hh.2.2.2,ra,rb,Triple.num_be _ _ (lt_trans hs (by decide)),
    ite_eq_left ⟨hh.1,hh.2.1,hs⟩,hr]
  rfl

theorem signature_canonical (sig : Bytes) (r : J) (s : Nat)
    (h : readSignature sig = some (r,s)) :
    s < n ∧ readPoint (point r) = some r ∧ compact (point r ++ be 66 s) = sig := by
  unfold readSignature at h
  split at h
  · rename_i size
    dsimp only at h
    split at h
    · rename_i ok
      obtain ⟨q,hq,pair⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,eq⟩ := Prod.mk.inj pair
      have hs : s < n := eq ▸ ok.2.2
      have pointEq := (point_canonical _ _ hq).1
      refine ⟨hs,by rw [pointEq,hq],?_⟩
      let b := sig[0]!
      let z := sig.extract 66 131
      let a := sig.extract 1 66
      have hz : z.size = 65 := by simp [z,size]
      have ha : a.size = 65 := by simp [a,size]
      have enc : be 66 s = #[responseBit b] ++ z := by
        rw [show 66 = (#[responseBit b] ++ z).size by simp [hz],← eq]
        exact Triple.be_num _
      have bit : s/2^520 = (responseBit b).toNat := by
        have hn : n < 2^521 := by decide
        have he := be_head s
        rw [enc,head_append _ _ (by simp)] at he
        have hm := congrArg UInt8.toNat he.symm
        change s/2^520 % 256 = (responseBit b).toNat at hm
        omega
      have lo : 24 ≤ b.toNat := UInt8.le_iff_toNat_le.mp ok.1
      have hi : b.toNat ≤ 31 := UInt8.le_iff_toNat_le.mp ok.2.1
      have hdr := join_header ⟨b.toNat-24,by omega⟩
      dsimp only at hdr
      rw [show 24+(b.toNat-24) = b.toNat by omega,show b.toNat.toUInt8 = b by simp] at hdr
      rw [compact_parts _ _ (by simp [point,be]) hs,pointEq,enc,scalarHead,scalarTag,bit]
      change #[join (#[b &&& 11] ++ a)[0]! _] ++ (#[b &&& 11] ++ a).extract 1 66 ++
        (#[responseBit b] ++ z).extract 1 66 = sig
      rw [head_append _ _ (by simp)]
      have tail (c : UInt8) (xs : Bytes) (len : xs.size = 65) :
          (#[c] ++ xs).extract 1 66 = xs := by
        have e := Array.extract_append_right (as := #[c]) (bs := xs) (i := xs.size)
        rw [Array.size_singleton,Array.extract_size,len] at e
        exact e
      rw [tail _ _ ha,tail _ _ hz]
      change #[join (b &&& 11) _] ++ a ++ z = sig
      rw [hdr,Array.append_assoc]
      unfold a z
      rw [Array.extract_append_extract]
      have hsig := head_tail sig (by omega)
      rw [size] at hsig
      exact hsig
    · contradiction
  · contradiction

end P521.Waystone
