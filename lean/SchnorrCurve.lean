import DraftVerify
import SchnorrNonceROM
import Mathlib.Algebra.Module.ZMod

/-! The concrete prime-order group and packed codec used by the wire
    verifier. None stands for the identity in a total algebraic game;
    it is not a 66-byte wire encoding. -/

namespace P521.Spec.SchnorrCurve

open WeierstrassCurve.Affine
open Triple

noncomputable section

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

abbrev Scalar := ZMod n
abbrev Point := curve.Point
instance primeOrder : Fact n.Prime := ⟨prime_n⟩
instance scalarAction : Module Scalar Point := AddCommGroup.zmodModule all_killed

theorem scalar_action (s : Scalar) (q : Point) : s • q = s.val • q := rfl

theorem nat_action (s : Nat) (q : Point) : (s : Scalar) • q = s • q := by
  rw [scalar_action, ZMod.val_natCast, reduce_action q (all_killed q)]

theorem generator_bijective : Function.Bijective (· • generator : Scalar → Point) := by
  let : Fintype Point := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [ZMod.card, ← Nat.card_eq_fintype_card, cofactor_one]⟩
  intro a b h
  change a • generator = b • generator at h
  rw [scalar_action, scalar_action] at h
  have ha := a.val_lt
  have hb := b.val_lt
  apply ZMod.val_injective
  exact Batch.unique_weight generator (-(a.val • generator)) (by intro e; cases e)
    ha hb (by simp) (by rw [← h]; simp)

def raw : Point → Option Bytes
  | .zero => none
  | .some x y _ => some (pack ⟨x.val,y.val,1⟩)

abbrev PackedPoint := {b : Bytes // b.size = 66 ∧ ∃ q, Batch.packedPoint b q}

theorem raw_valid (q : Point) (b : Bytes) (h : raw q = some b) :
    b.size = 66 ∧ Batch.packedPoint b q := by
  cases q with
  | zero => contradiction
  | some x y hq =>
    have eq : pack ⟨x.val,y.val,1⟩ = b := Option.some.inj h
    subst b
    exact ⟨by simp [pack,be],x,y,hq,rfl,(packed_parts x y).1,(packed_parts x y).2.symm⟩

def decodePoint (b : Bytes) : Option PackedPoint :=
  match h : unpack b with
  | none => none
  | some j => some ⟨b,by rw [← (unpack_sound b j h).1]; simp [pack,be],packed_of_unpack _ _ h⟩

theorem decodePoint_ok (b : PackedPoint) : decodePoint b.val = some b := by
  obtain ⟨q,hq⟩ := packed_lift b.val b.property.1 b.property.2
  unfold decodePoint
  split
  · rename_i bad; rw [hq] at bad; contradiction
  · rfl

def encode (q : Point) : Option PackedPoint :=
  match h : raw q with
  | none => none
  | some b => some ⟨b, (raw_valid q b h).1, ⟨q, (raw_valid q b h).2⟩⟩

def point (b : PackedPoint) : Point := Classical.choose b.property.2

theorem point_packed (b : PackedPoint) : Batch.packedPoint b.val (point b) :=
  Classical.choose_spec b.property.2

def lift (x : Option PackedPoint) : Point := x.elim 0 point

theorem lift_encode (q : Point) : lift (encode q) = q := by
  unfold encode
  split
  · cases q with
    | zero => rfl
    | some => contradiction
  · exact Batch.packed_unique (point_packed _) (raw_valid q _ (by assumption)).2

theorem encode_bytes (q : Point) : (encode q).map Subtype.val = raw q := by
  unfold encode
  split <;> simp only [Option.map_none, Option.map_some] <;> symm <;> assumption

theorem raw_point (b : PackedPoint) : raw (point b) = some b.val := by
  obtain ⟨x,y,h,hq,hx,hy⟩ := point_packed b
  rw [hq,raw,Batch.packed_bytes b.property.1 hx hy]

theorem encode_lift (x : Option PackedPoint) : encode (lift x) = x := by
  cases x with
  | none => rfl
  | some b =>
    change encode (point b) = some b
    have eq := (encode_bytes (point b)).trans (raw_point b)
    cases h : encode (point b) with
    | none => simp [h] at eq
    | some c => simpa [h, Subtype.ext_iff] using eq

theorem generator_encode (d : Scalar) (hd : d ≠ 0) :
    publicX (be 66 d.val) = raw (d • generator) := by
  let p := d • generator
  have val : num (be 66 d.val) = d.val := num_be _ _ (lt_trans d.val_lt (by decide))
  have pos : 0 < d.val := Nat.pos_of_ne_zero fun h => hd (ZMod.val_injective _ (by simpa using h))
  have nonzero : p ≠ 0 := fun h => hd (generator_bijective.1 (h.trans (zero_smul Scalar generator).symm))
  have ds : d.val • generator = p := (scalar_action _ _).symm
  have aff : base d.val = affinePoint p := (base_affine _ d.val_lt).trans (congrArg affinePoint ds)
  have width : (be 66 d.val).size = 66 := by simp [be]
  simp only [publicX, val, pos, d.val_lt, width, true_and, guard_true, pure_bind, aff]
  change pure (pack (affinePoint p)) = raw p
  cases hq : p with
  | zero => exact (nonzero hq).elim
  | some x y h => rfl

theorem generator_raw (d : Scalar) (hd : d ≠ 0) :
    raw (d • generator) = some (pack (base d.val)) := by
  rw [← generator_encode d hd]
  have val : num (be 66 d.val) = d.val := num_be _ _ (lt_trans d.val_lt (by decide))
  have pos : 0 < d.val := Nat.pos_of_ne_zero fun h => hd (ZMod.val_injective _ (by simpa using h))
  have width : (be 66 d.val).size = 66 := by simp [be]
  simp only [publicX, val, pos, d.val_lt, width, true_and, guard_true, pure_bind]
  rfl

def challenge (sp : Profile) (pk m r : Bytes) : Scalar :=
  (hash sp "schnorr/challenge" [r,pk,m] : Nat)

-- The field response serializes to the same bytes as the integer calculation.
theorem response_encoded (sp : Profile) (m : Bytes) (d k : Scalar)
    (hd : d ≠ 0) (hk : k ≠ 0) :
    let P := d • generator
    let R := k • generator
    let pk := pack (base d.val)
    let rx := pack (base k.val)
    let e := challenge sp pk m rx
    let z := k + e * d
    (encode P).map Subtype.val = some pk ∧
    (encode R).map Subtype.val = some rx ∧
    be 66 z.val = be 66 (response k.val
      (hash sp "schnorr/challenge" [rx,pk,m]) d.val) := by
  dsimp only
  refine ⟨by rw [encode_bytes,generator_raw d hd],
    by rw [encode_bytes,generator_raw k hk],?_⟩
  unfold challenge response
  congr 1
  rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem sampled_response (sp : Profile) (req : Security.Nonce.Request)
    (draw : Security.Nonce.Draw) (d : Scalar) (hd : d ≠ 0)
    (represent : req.sk = be 66 d.val) :
    let k : Scalar := draw.val
    let pk := pack (base d.val)
    let rx := pack (base k.val)
    let z := k + challenge sp pk req.m rx * d
    Security.Nonce.sampled sp req draw =
      if k = 0 then none else some (rx ++ be 66 z.val) := by
  dsimp only
  let k : Scalar := draw.val
  have scalar_val : k.val = draw.val % n := ZMod.val_natCast _ _
  have dval : num req.sk = d.val := by
    rw [represent, num_be _ _ (lt_trans d.val_lt (by decide))]
  unfold Security.Nonce.sampled Security.Nonce.Request.pk Security.Nonce.Request.secret
  rw [dval, ← scalar_val]
  by_cases zero : k = 0
  · simp [show k.val = 0 by simp [zero], show (draw.val : Scalar) = 0 from zero, guard]
  · have as_nat (a : Scalar) (h : a ≠ 0) : a.val ≠ 0 := fun h' =>
      h (ZMod.val_injective _ (by simpa using h'))
    have nonzero := as_nat k zero
    have dl := oracle_packed d.val d.val_lt (as_nat d hd)
    have kl := oracle_packed k.val k.val_lt nonzero
    have pass := response_accepted sp _ req.m _ _ _ d.val_lt (as_nat d hd)
      k.val_lt nonzero dl kl
    have verified := (verify_iff _ _ _ _ _ (by simp [pack,be]) (by simp [pack,be]) (by simp [be])).mpr pass
    have wire := (response_encoded sp req.m d k hd zero).2.2
    simp only [guard, nonzero, Ne, not_false_eq_true, ite_true, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, verified, show (draw.val : Scalar) ≠ 0 from zero, ite_false]
    rw [wire]

theorem verify_valid (sp : Profile) (pk r : PackedPoint) (m : Bytes) (s : Scalar) :
    verify sp pk.val m (r.val ++ be 66 s.val) = true ↔
      s • generator = point r + challenge sp pk.val m r.val • point pk := by
  let row : Batch.Item := ⟨point pk, point r, s.val, hash sp "schnorr/challenge" [r.val,pk.val,m], 1⟩
  have val : num (be 66 s.val) = s.val := num_be _ _ (lt_trans s.val_lt (by decide))
  rw [verify_iff sp _ _ _ _ pk.property.1 r.property.1 (by simp [be])]
  have rowEq := Batch.row_iff sp pk.val m r.val (be 66 s.val) r.property.1
    row (point_packed pk) (point_packed r) val.symm s.val_lt rfl
  rw [challenge, nat_action, scalar_action s]
  exact rowEq

theorem verify_parsed (sp : Profile) (pk m r s : Bytes)
    (hp : pk.size = 66) (hr : r.size = 66) (hs : s.size = 66) :
    verify sp pk m (r ++ s) = true ↔
      ∃ (key nonce : PackedPoint) (z : Scalar), key.val = pk ∧ nonce.val = r ∧
        s = be 66 z.val ∧ z • generator =
          point nonce + challenge sp pk m r • point key := by
  constructor
  · intro h
    obtain ⟨small, key, nonce⟩ :=
      Batch.acceptance_requires_points sp pk m r s ((verify_iff _ _ _ _ _ hp hr hs).mp h)
    let k : PackedPoint := ⟨pk, hp, key⟩
    let t : PackedPoint := ⟨r, hr, nonce⟩
    let z : Scalar := num s
    have val : z.val = num s := by simp [z, ZMod.val_natCast, Nat.mod_eq_of_lt small]
    have repr : s = be 66 z.val := by rw [val, ← hs, be_num]
    refine ⟨k,t,z,rfl,rfl,repr,(verify_valid sp k t m z).mp ?_⟩
    simpa only [k,t,← repr] using h
  · rintro ⟨key,nonce,z,rfl,rfl,rfl,h⟩
    exact (verify_valid sp key nonce m z).mpr h

-- The actual per-key challenge input is named explicitly: equal requests
-- cannot hide different valid commitments or messages.
theorem challenge_address_inj {id : String} {pk pk' r r' : PackedPoint} {m m' : Bytes}
    (hm : m.size < 2^64) (hm' : m'.size < 2^64)
    (eq : Security.query id 98 "schnorr/challenge" [r.val,pk.val,m] =
      Security.query id 98 "schnorr/challenge" [r'.val,pk'.val,m']) :
    r = r' ∧ pk = pk' ∧ m = m' := by
  have width (r : PackedPoint) : r.val.size < 2^64 := by rw [r.property.1]; decide
  have valid (r pk : PackedPoint) (m : Bytes) (hm : m.size < 2^64) :
      ∀ b ∈ [r.val,pk.val,m], b.size < 2^64 := by
    intro b h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    exacts [width _, width _, hm]
  obtain ⟨_,_,same⟩ := Security.query_inj
    (by decide : (text "schnorr/challenge").size < 2^64)
    (by decide : (text "schnorr/challenge").size < 2^64)
    (by decide : 98 < 2^64) (by decide : 98 < 2^64)
    (valid r pk m hm) (valid r' pk' m' hm') eq
  simpa [Subtype.ext_iff] using same

end

end P521.Spec.SchnorrCurve

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.SchnorrCurve.generator_bijective,
      ``P521.Spec.SchnorrCurve.lift_encode, ``P521.Spec.SchnorrCurve.encode_lift,
      ``P521.Spec.SchnorrCurve.decodePoint_ok, ``P521.Spec.SchnorrCurve.generator_encode,
      ``P521.Spec.SchnorrCurve.sampled_response, ``P521.Spec.SchnorrCurve.verify_parsed,
      ``P521.Spec.SchnorrCurve.challenge_address_inj] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
