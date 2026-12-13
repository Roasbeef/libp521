import SchnorrCurve
import VCVio.OracleComp.QueryTracking.RandomOracle.Encoded

/-!
Exact bounded-prefix routing of the raw XOF in a single-key Schnorr
game. Role-specific cells retain the entire 66-byte prefix for
each auxiliary or nonce answer. Arbitrary raw queries share those
cells precisely when they equal a canonical encoding.
-/
namespace P521.Spec.SchnorrRoute

open OracleComp OracleSpec
open SchnorrCurve
open Security

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

abbrev Aux := { b : Bytes // b.size = 32 }
abbrev Msg := { b : Bytes // b.size < 2^64 }
abbrev Hash := Msg × Option XOnly
abbrev Cell := Aux ⊕ Hash
abbrev Draw := Fin (256^66)
abbrev Typed := Cell →ₒ Draw
abbrev Raw (tail : Nat) := Draw × Fin (256^tail)
abbrev World (tail : Nat) := unifSpec + (Typed + (Bytes →ₒ Raw tail))

def header (id label : String) (width : Nat) : Bytes :=
  frame (text "libp521/v2") ++ frame (text id) ++ frame (text label) ++ be 8 width

def nonceLabel (r : Option XOnly) :=
  if r.isSome then "schnorr/challenge" else "schnorr/ideal-zero"

def nonceBytes (r : Option XOnly) : Bytes := r.elim #[] Subtype.val

def encodeCell (id : String) (pk : XOnly) : Cell → Bytes
  | .inl a => query id 66 "schnorr/aux" [a.val]
  | .inr (m,r) => query id 66 (nonceLabel r) [nonceBytes r,pk.val,m.val]

private theorem aux_eq (id : String) (pk : XOnly) (a : Aux) :
    encodeCell id pk (.inl a) = (header id "schnorr/aux" 66 ++ be 8 32) ++ a.val := by
  simp [encodeCell, Security.query, derive, frame, header, a.property, Array.append_assoc]

private theorem challenge_eq (id : String) (pk : XOnly) (m : Msg) (r : Option XOnly) :
    encodeCell id pk (.inr (m,r)) =
      ((header id (nonceLabel r) 66 ++ frame (nonceBytes r)) ++ frame pk.val ++ be 8 m.val.size) ++
        m.val := by
  simp [encodeCell, Security.query, derive, frame, header, Array.append_assoc]

private def checkAux (b : Bytes) : Option Aux :=
  if h : b.size = 32 then some ⟨b,h⟩ else none

private def checkMsg (b : Bytes) : Option Msg :=
  if h : b.size < 2^64 then some ⟨b,h⟩ else none

private def checkNonce (b : Bytes) : Option XOnly :=
  match h : liftX b 0 with
  | none => none
  | some j =>
    let spec := liftX_sound b 0 j h
    some ⟨b, spec.1, by
      obtain ⟨x,y,hxy,hx,hy,_⟩ := spec.2
      exact ⟨.some x y hxy,x,y,hxy,rfl,hx,hy⟩⟩

private theorem checkNonce_some (b : XOnly) : checkNonce b.val = some b := by
  obtain ⟨q,x,y,h,_,num,parity⟩ := b.property.2
  have h := liftX_recovers b.val x y h b.property.1 num
  rw [parity] at h
  unfold checkNonce
  split
  · rename_i bad; rw [h] at bad; contradiction
  · rfl

private def guessAux (id : String) (raw : Bytes) : Option Cell :=
  .inl <$> checkAux (raw.extract (header id "schnorr/aux" 66 ++ be 8 32).size raw.size)

private def rhead (id : String) : Bytes :=
  header id "schnorr/challenge" 66 ++ be 8 66

private def guessNonce (id : String) (raw : Bytes) : Option Cell := do
  let r ← checkNonce (raw.extract (rhead id).size ((rhead id).size + 66))
  let m ← checkMsg (raw.extract ((rhead id).size + 66 + 8 + 66 + 8) raw.size)
  return .inr (m,some r)

private def guessZero (id : String) (raw : Bytes) : Option Cell := do
  let m ← checkMsg (raw.extract ((header id "schnorr/ideal-zero" 66).size + 8 + 8 + 66 + 8) raw.size)
  return .inr (m,none)

private def confirmed (id : String) (pk : XOnly) (raw : Bytes) (candidate : Option Cell) :
    Option Cell :=
  candidate.filter (fun q => encodeCell id pk q == raw)

def route (id : String) (pk : XOnly) (raw : Bytes) : Option Cell :=
  (confirmed id pk raw (guessAux id raw)).or
    ((confirmed id pk raw (guessNonce id raw)).or (confirmed id pk raw (guessZero id raw)))

private theorem suffix (a b : Bytes) : (a ++ b).extract a.size (a ++ b).size = b := by
  rw [Array.size_append, Array.extract_append_right]
  simp

private theorem guessAux_ok (id : String) (pk : XOnly) (a : Aux) :
    guessAux id (encodeCell id pk (.inl a)) = some (.inl a) := by
  rw [aux_eq]
  simp only [guessAux, suffix, checkAux, a.property, dite_true]
  rfl

private theorem guessNonce_ok (id : String) (pk : XOnly) (m : Msg) (r : XOnly) :
    guessNonce id (encodeCell id pk (.inr (m,some r))) = some (.inr (m,some r)) := by
  let mid := (((rhead id ++ r.val) ++ be 8 66) ++ pk.val) ++ be 8 m.val.size
  have enc : encodeCell id pk (.inr (m,some r)) = mid ++ m.val := by
    rw [challenge_eq]
    simp [mid, rhead, nonceLabel, nonceBytes, frame, pk.property.1, r.property.1, Array.append_assoc]
  have cut : (mid ++ m.val).extract (rhead id).size ((rhead id).size + 66) = r.val := by
    unfold mid
    simp only [Array.append_assoc]
    rw [Array.extract_append_right]
    have takeFirst (a b : Bytes) (h : a.size = 66) : (a ++ b).extract 0 66 = a := by
      rw [← h,Array.extract_append_left]
      exact Array.extract_eq_self_of_le le_rfl
    exact takeFirst _ _ r.property.1
  have sz : (rhead id).size + 66 + 8 + 66 + 8 = mid.size := by
    simp [mid, Array.size_append, be, r.property.1, pk.property.1]
  rw [enc]
  simp only [guessNonce, cut, checkNonce_some, sz, suffix, checkMsg, m.property, dite_true,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some]

private theorem guessZero_ok (id : String) (pk : XOnly) (m : Msg) :
    guessZero id (encodeCell id pk (.inr (m,none))) = some (.inr (m,none)) := by
  let head := header id "schnorr/ideal-zero" 66 ++ frame #[] ++ frame pk.val ++ be 8 m.val.size
  have enc : encodeCell id pk (.inr (m,none)) = head ++ m.val := by
    rw [challenge_eq]
    rfl
  have sz : (header id "schnorr/ideal-zero" 66).size + 8 + 8 + 66 + 8 = head.size := by
    simp [head, frame, be, Array.size_append, pk.property.1]
  simp only [guessZero, enc, sz, suffix, checkMsg, m.property, dite_true, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some]

private theorem role_codes_distinct : ∀ s t : Option XOnly,
    (nonceLabel s = nonceLabel t) → s.isSome = t.isSome := by
  intro s t h
  cases s <;> cases t <;> simp [nonceLabel] at h ⊢

-- Role separation holds even for an arbitrary profile identifier and
-- an empty valid message. No equality of oracle *outputs* is presumed.
theorem encodeCell_inj (id : String) (pk : XOnly) : Function.Injective (encodeCell id pk) := by
  have fit (r : Option XOnly) (m : Msg) : ∀ b ∈ [nonceBytes r,pk.val,m.val], b.size < 2^64 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro b (rfl | rfl | rfl)
    · cases r with
      | none => decide
      | some r => change r.val.size < _; rw [r.property.1]; decide
    · rw [pk.property.1]; decide
    · exact m.property
  have label (r : Option XOnly) : (text (nonceLabel r)).size < 2^64 := by
    cases r <;> simp only [nonceLabel, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      ite_false, ite_true] <;> decide
  intro a b e
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have same := congrArg (guessAux id) e
      rw [guessAux_ok,guessAux_ok] at same
      exact Option.some.inj same
    | inr mr =>
      have w := (domain_inj (by decide : (text "schnorr/aux").size < 2^64) (label mr.2)
        (by decide : 66 < 2^64) (by decide : 66 < 2^64) e).1
      cases tag : mr.2 <;> simp [tag,nonceLabel] at w
  | inr ar =>
    cases b with
    | inl b =>
      have w := (domain_inj (label ar.2) (by decide : (text "schnorr/aux").size < 2^64)
        (by decide : 66 < 2^64) (by decide : 66 < 2^64) e).1
      cases tag : ar.2 <;> simp [tag,nonceLabel] at w
    | inr br =>
      have same := role_codes_distinct ar.2 br.2
        (domain_inj (label ar.2) (label br.2) (by decide : 66 < 2^64)
          (by decide : 66 < 2^64) e).1
      rcases ar with ⟨a,ar⟩
      rcases br with ⟨b,br⟩
      cases ar <;> cases br
      · have h := congrArg (guessZero id) e
        rw [guessZero_ok,guessZero_ok] at h
        exact Option.some.inj h
      · contradiction
      · contradiction
      · have h := congrArg (guessNonce id) e
        rw [guessNonce_ok,guessNonce_ok] at h
        exact Option.some.inj h

private theorem confirmed_sound {id : String} {pk : XOnly} {raw : Bytes}
    {cand : Option Cell} {q : Cell} (h : confirmed id pk raw cand = some q) :
    encodeCell id pk q = raw := by
  rw [confirmed, Option.filter_eq_some_iff] at h
  exact beq_iff_eq.mp h.2

theorem route_sound {id : String} {pk : XOnly} {raw : Bytes} {q : Cell}
    (h : route id pk raw = some q) : encodeCell id pk q = raw := by
  unfold route at h
  cases a : confirmed id pk raw (guessAux id raw) with
  | some u => simp only [a, Option.some_or] at h; exact confirmed_sound (a.trans h)
  | none =>
    simp only [a, Option.none_or] at h
    cases r : confirmed id pk raw (guessNonce id raw) with
    | some u => simp only [r, Option.some_or] at h; exact confirmed_sound (r.trans h)
    | none => simp only [r, Option.none_or] at h; exact confirmed_sound h

private theorem confirmed_ok {id : String} {pk : XOnly} {cand : Option Cell} {q : Cell}
    (h : cand = some q) : confirmed id pk (encodeCell id pk q) cand = some q := by
  simp [confirmed,h]

theorem route_encode (id : String) (pk : XOnly) (q : Cell) :
    route id pk (encodeCell id pk q) = some q := by
  have any (cand : Option Cell) : (confirmed id pk (encodeCell id pk q) cand =
      none) ∨ (confirmed id pk (encodeCell id pk q) cand = some q) := by
    cases h : confirmed id pk (encodeCell id pk q) cand with
    | none => exact .inl rfl
    | some x => exact .inr (congrArg some (encodeCell_inj id pk (confirmed_sound h)))
  cases q with
  | inl a => simp only [route,confirmed_ok (guessAux_ok id pk a),Option.some_or]
  | inr h =>
    obtain ⟨m,r⟩ := h
    cases r with
    | none =>
      rcases any (guessAux id (encodeCell id pk (.inr (m,none)))) with a | a <;>
        rcases any (guessNonce id (encodeCell id pk (.inr (m,none)))) with r | r <;>
        simp only [route,a,r,Option.some_or,Option.none_or,confirmed_ok (guessZero_ok id pk m)]
    | some nonce =>
      rcases any (guessAux id (encodeCell id pk (.inr (m,some nonce)))) with a | a <;>
        simp only [route,a,Option.some_or,Option.none_or,confirmed_ok (guessNonce_ok id pk m nonce)]

def rawBytes {tail : Nat} (z : Raw tail) : Bytes :=
  be 66 z.1.val ++ be tail z.2.val

def rawPrefix {tail : Nat} (z : Raw tail) (len : Nat) : Bytes :=
  (rawBytes z).extract 0 len

theorem raw_size {tail : Nat} (x : Raw tail) : (rawBytes x).size = 66 + tail := by
  simp [rawBytes,be]

theorem prefix_size {tail : Nat} (x : Raw tail) (len : Nat) (h : len ≤ 66+tail) :
    (rawPrefix x len).size = len := by
  simp [rawPrefix,raw_size,h]

theorem prefix_consistent {tail : Nat} (x : Raw tail) {i j : Nat} (h : i ≤ j) :
    (rawPrefix x j).extract 0 i = rawPrefix x i := by
  simp [rawPrefix,Array.extract_extract,min_eq_left h]

theorem scalarPrefix {tail : Nat} (x : Raw tail) :
    rawPrefix x 66 = be 66 x.1.val := by
  have step (a b : Bytes) (h : a.size = 66) : (a ++ b).extract 0 66 = a := by
    rw [← h, Array.extract_append_left]
    exact Array.extract_eq_self_of_le le_rfl
  exact step _ _ (by simp [be])

theorem prefix66 {tail : Nat} (x : Raw tail) :
    rawPrefix x 66 = (be 66 x.1.val).extract 0 66 := by
  rw [← scalarPrefix x]
  exact (prefix_consistent x (by decide)).symm

noncomputable section

def encoding (id : String) (pk : XOnly) (tail : Nat) :
    RandomOracleEncoding Typed Bytes (Raw tail) :=
  RandomOracleEncoding.ofSplit (encodeCell id pk) (route id pk)
    (fun h => route_sound h) (fun q => by simp [route_encode])
    (fun _ => Equiv.refl (Raw tail))

theorem route_rom (id : String) (pk : XOnly) (tail : Nat) {α : Type}
    (body : OracleComp (World tail) α) (event : α → Prop) :
    Pr{let z ← (simulateQ (encoding id pk tail).singleImpl body).run ∅}[event z.1] =
      Pr{let z ← (simulateQ (encoding id pk tail).typedImpl body).run (∅,∅)}[event z.1] := by
  have h := (encoding id pk tail).singleImpl_run_evalDistEq_typedImpl_fill_of_injective
    (encodeCell_inj id pk) body
  rw [h.prEvent_eq]
  classical
  have same :
      𝒟[(simulateQ (encoding id pk tail).typedImpl body).run (∅,∅) >>= fun z ↦
        (encoding id pk tail).fill z.2 >>= fun _ ↦ (pure (decide (event z.1)) : ProbComp Bool)] =
      𝒟[(simulateQ (encoding id pk tail).typedImpl body).run (∅,∅) >>= fun z ↦
        (pure (decide (event z.1)) : ProbComp Bool)] :=
    evalDist_bind_congr_of_support _ _ _ fun z _ => OracleComp.evalDist_bind_const _ _
  rw [prEvent_eq_evalDist_decide, prEvent_eq_evalDist_decide]
  simpa only [prEvent_norm] using congrFun (congrArg DFunLike.coe same) {true}

end
end P521.Spec.SchnorrRoute
