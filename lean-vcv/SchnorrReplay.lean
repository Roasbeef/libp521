import SchnorrOracle
import VCVio.EvalDist.ProbabilityBounds
import TwoRoleOracle

/-!
An adaptive lazy-oracle hop for Schnorr's masked nonce addresses.
Only the nonce domain is varied; auxiliary and challenge answers
remain common and arbitrary.
-/
namespace P521.Spec.Security.Nonce

open OracleComp OracleSpec
open scoped ENNReal

def Request.mask (s : Request) (sp : Profile) := derive sp 66 "schnorr/aux" [s.aux]

def Request.masked (s : Request) (sp : Profile) :=
  (be 66 s.secret).zipWith (· ^^^ ·) (s.mask sp)

private theorem unmask (a b : Bytes) (h : a.size = b.size) :
    (a.zipWith (· ^^^ ·) b).zipWith (· ^^^ ·) b = a := by
  apply Array.ext
  · simp [h]
  intro i hi hj
  simp only [Array.getElem_zipWith, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

theorem Request.recover (s : Request) (sp : Profile) (h : (s.mask sp).size = 66)
    (bound : s.secret < 256^66) :
    num ((s.masked sp).zipWith (· ^^^ ·) (s.mask sp)) = s.secret := by
  rw [Request.masked, unmask _ _ (by simp [be, h]), Triple.num_be _ _ bound]

-- A raw caller need not submit a parsed tuple. The first field of a
-- nonce input has a public offset and, for a 66-byte aux mask, fixed size.
def nonceOffset (sp : Profile) : Nat :=
  (frame (text "libp521/v2") ++ frame (text sp.id) ++
    frame (text "schnorr/nonce") ++ be 8 66 ++ be 8 66).size

def candidate (sp : Profile) (aux raw : Bytes) : Nat :=
  num ((raw.extract (nonceOffset sp) (nonceOffset sp + 66)).zipWith
    (· ^^^ ·) (derive sp 66 "schnorr/aux" [aux]))

theorem Request.masked_width (s : Request) (sp : Profile) (width : (s.mask sp).size = 66) :
    (s.masked sp).size = 66 := by simp [Request.masked, be, width]

theorem Request.candidate_of_hit (s : Request) (sp : Profile) (raw : Bytes)
    (width : (s.mask sp).size = 66) (bound : s.secret < 256^66)
    (hit : raw = s.address sp) :
    candidate sp s.aux raw = s.secret := by
  subst raw
  let hdr := frame (text "libp521/v2") ++ frame (text sp.id) ++
    frame (text "schnorr/nonce") ++ be 8 66 ++ be 8 66
  have bytes : s.address sp = hdr ++ (s.masked sp ++ (frame s.pk ++ frame s.m)) := by
    change query sp.id 66 "schnorr/nonce" [s.masked sp,s.pk,s.m] = _
    unfold query derive
    simp only [List.foldl_cons, List.foldl_nil, frame, ← Array.append_assoc,
      s.masked_width sp width, hdr]
  have cut : (s.address sp).extract (nonceOffset sp) (nonceOffset sp + 66) = s.masked sp := by
    rw [bytes]
    change (hdr ++ (s.masked sp ++ (frame s.pk ++ frame s.m))).extract
      hdr.size (hdr.size + 66) = _
    rw [Array.extract_append_right, ← s.masked_width sp width, Array.extract_append_left]
    exact Array.extract_eq_self_of_le le_rfl
  simpa only [candidate, cut, Request.mask] using s.recover sp width bound

theorem Request.secret_range (s : Request) (h : s.valid) : 0 < s.secret ∧ s.secret < n := by
  have hk : s.sk.size = 66 ∧ 0 < num s.sk ∧ num s.sk < n := by
    by_contra bad
    have impossible := h.1
    simp [publicX, guard, bad] at impossible
  unfold Request.secret signed
  split
  · exact hk.2
  · rw [Nat.mod_eq_of_lt (by omega : n - num s.sk < n)]
    exact ⟨by omega, by omega⟩

def Request.publicTag (s : Request) (sp : Profile) : Bytes × Bytes × Bytes :=
  (s.mask sp, s.pk, s.m)

-- For one normalized signing key, the private nonce cache can be
-- indexed by public values without changing which requests replay.
-- In particular, distinct aux values with equal masks *still replay*.
theorem Request.address_eq_iff (s t : Request) (sp : Profile)
    (secret : s.secret = t.secret)
    (sw : (s.mask sp).size = 66) (tw : (t.mask sp).size = 66)
    (sm : s.m.size < 2^64) (tm : t.m.size < 2^64) :
    s.address sp = t.address sp ↔ s.publicTag sp = t.publicTag sp := by
  change query sp.id 66 "schnorr/nonce" [s.masked sp,s.pk,s.m] =
    query sp.id 66 "schnorr/nonce" [t.masked sp,t.pk,t.m] ↔ _
  constructor
  · intro same
    have sf : ∀ b ∈ [s.masked sp,s.pk,s.m], b.size < 2^64 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b (rfl | rfl | rfl)
      · rw [s.masked_width sp sw]; decide
      · simp [Request.pk, be]
      · exact sm
    have tf : ∀ b ∈ [t.masked sp,t.pk,t.m], b.size < 2^64 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b (rfl | rfl | rfl)
      · rw [t.masked_width sp tw]; decide
      · simp [Request.pk, be]
      · exact tm
    have parts := (query_inj (by decide : (text "schnorr/nonce").size < 2^64)
      (by decide : (text "schnorr/nonce").size < 2^64)
      (by decide : 66 < 2^64) (by decide : 66 < 2^64) sf tf same).2.2
    simp only [List.cons.injEq, and_true] at parts
    have commute (a b : Bytes) :
        a.zipWith (· ^^^ ·) b = b.zipWith (· ^^^ ·) a := by
      apply Array.ext
      · simp [min_comm]
      intro i hi hj
      simp only [Array.getElem_zipWith, UInt8.xor_comm]
    have e := parts.1
    rw [Request.masked, Request.masked, secret, commute (be 66 t.secret) (s.mask sp),
      commute (be 66 t.secret) (t.mask sp)] at e
    have un := congrArg (fun a : Bytes => a.zipWith (· ^^^ ·) (be 66 t.secret)) e
    rw [unmask _ _ (by simp [sw, be]), unmask _ _ (by simp [tw, be])] at un
    exact Prod.ext un (Prod.ext parts.2.1 parts.2.2)
  · rintro tags
    have masks := congrArg Prod.fst tags
    have keys := congrArg (fun x => x.2.1) tags
    have msgs := congrArg (fun x => x.2.2) tags
    change s.mask sp = t.mask sp at masks
    change s.pk = t.pk at keys
    change s.m = t.m at msgs
    rw [keys, msgs, Request.masked, Request.masked, secret, masks]

abbrev Roles := TwoRoleOracle.Roles Bytes Draw
abbrev Tables := TwoRoleOracle.Tables Bytes Draw
abbrev Tables.empty : Tables := TwoRoleOracle.Tables.empty
abbrev bare := TwoRoleOracle.bare (D := Bytes) (R := Draw)
abbrev handler := TwoRoleOracle.handler (D := Bytes) (R := Draw)
abbrev Overlap := TwoRoleOracle.Overlap (D := Bytes) (R := Draw)
abbrev shared_run := @TwoRoleOracle.shared_run Bytes Draw _ _
abbrev split_advantage := @TwoRoleOracle.split_advantage Bytes Draw _ _

-- These operations can be interleaved adaptively in one program. As
-- written only the 66-byte nonce cell is varied in the lazy-ROM hop.
def askSign (sp : Profile) (s : Request) : OracleComp Roles (Option Bytes) := do
  let draw ← HasQuery.query (spec := Roles) (true, s.address sp)
  return sampled sp s draw

def askProbe (a : Bytes) : OracleComp Roles Draw :=
  HasQuery.query (spec := Roles) (false, a)

end P521.Spec.Security.Nonce
