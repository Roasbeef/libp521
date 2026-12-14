import SchnorrRoute
import SchnorrHidden

/-!
A shared challenge/aux/nonce XOF can supply any prefix within a declared
bound. In this step only private nonce reads are marked as private, while
all other cells and external probes can be marked public. Inputs in both
roles are charged as overlaps even if the callers read different widths.
-/
namespace P521.Spec.SchnorrRoute

open OracleComp OracleSpec
open TwoRoleOracle
open scoped ENNReal

abbrev PrefixWorld (tail : Nat) := unifSpec + Roles Bytes (Raw tail)

def askPrefix {tail : Nat} (privateSide : Bool) (a : Bytes) (width : Nat) :
    OracleComp (PrefixWorld tail) Bytes :=
  (fun x : Raw tail => rawPrefix x width) <$>
    HasQuery.query (spec := PrefixWorld tail) (.inr (privateSide,a))

def auxAddress (id : String) (a : Aux) :=
  Security.query id 66 "schnorr/aux" [a.val]

def challengeAddress (id : String) (key : SchnorrCurve.PackedPoint) (h : Hash) :=
  encodeCell id key (.inr h)

/-- In a combined run, a public probe of any allowed length and the
signer's 98-byte read of the same address see the same underlying draw. -/
theorem same_address_prefix {tail : Nat} (a : Bytes) (width : Nat)
    (st : Cache Bytes (Raw tail)) :
    let prog : OracleComp (PrefixWorld tail) (Bytes × Bytes) := do
      let privateAnswer ← askPrefix true a 98
      let publicAnswer ← askPrefix false a width
      return (privateAnswer, publicAnswer)
    let out := (simulateQ rawBare prog).run st
    Pr{let z ← out}[
      z.1.1.extract 0 (min 98 width) = z.1.2.extract 0 (min 98 width)] = 1 := by
  intro prog out
  have consistent (x : Raw tail) :
      (rawPrefix x 98).extract 0 (min 98 width) =
        (rawPrefix x width).extract 0 (min 98 width) := by
    rw [prefix_consistent x (min_le_left _ _), prefix_consistent x (min_le_right _ _)]
  have progRun :
      out = (fun z : Raw tail × Cache Bytes (Raw tail) =>
        ((rawPrefix z.1 98, rawPrefix z.1 width), z.2)) <$>
        (((Bytes →ₒ Raw tail).randomOracle a).run st) := by
    simp only [out, prog, askPrefix, simulateQ_bind, simulateQ_pure,
      HasQuery.query, simulateQ_spec_query, rawBare, QueryImpl.add_apply_inr, bare,
      StateT.run_bind, StateT.run_pure, bind_map_left]
    rw [randomOracle.run_eq]
    cases hx : st a with
    | none =>
      simp only [map_bind, map_pure, bind_assoc, pure_bind, randomOracle.run_eq,
        QueryCache.cacheQuery_self]
    | some x =>
      simp only [map_pure, pure_bind, randomOracle.run_eq, hx]
  rw [progRun, prEvent_map]
  simp [consistent, prEvent_true_eq_one]

-- Public reads can be written against typed aux/challenge cells, and
-- private nonce reads against the whole raw value. This translation
-- drops no result bytes and has the intended single-oracle semantics.
abbrev Frontend (tail : Nat) := World tail + (Bytes →ₒ Raw tail)

noncomputable def compilePrefix (id : String) (pk : SchnorrCurve.PackedPoint) (tail : Nat) :
    QueryImpl (Frontend tail) (OracleComp (PrefixWorld tail)) where
  toFun
  | .inl (.inl i) => liftM ((PrefixWorld tail).query (.inl i))
  | .inl (.inr (.inl c)) =>
      Prod.fst <$> liftM ((PrefixWorld tail).query (.inr (false, encodeCell id pk c)))
  | .inl (.inr (.inr raw)) => liftM ((PrefixWorld tail).query (.inr (false, raw)))
  | .inr raw => liftM ((PrefixWorld tail).query (.inr (true, raw)))

noncomputable def singleFrontend (id : String) (pk : SchnorrCurve.PackedPoint) (tail : Nat) :
    QueryImpl (Frontend tail) (StateT (Cache Bytes (Raw tail)) ProbComp) :=
  (encoding id pk tail).singleImpl + (Bytes →ₒ Raw tail).randomOracle

theorem compile_shared (id : String) (pk : SchnorrCurve.PackedPoint) (tail : Nat)
    {α : Type} (program : OracleComp (Frontend tail) α) :
    simulateQ rawBare (simulateQ (compilePrefix id pk tail) program) =
      simulateQ (singleFrontend id pk tail) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply _ program
  rintro (((i | c | raw)) | raw)
  · simp only [compilePrefix, singleFrontend, QueryImpl.mk_apply, QueryImpl.add_apply_inl,
      simulateQ_spec_query, rawBare, RandomOracleEncoding.singleImpl]
    rfl
  · simp only [compilePrefix, singleFrontend, QueryImpl.mk_apply, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, simulateQ_spec_query, simulateQ_map, rawBare, bare,
      RandomOracleEncoding.singleImpl, RandomOracleEncoding.singleHashImpl,
      RandomOracleEncoding.truncatedImpl, encoding, RandomOracleEncoding.ofSplit]
    rfl
  · simp only [compilePrefix, singleFrontend, QueryImpl.mk_apply, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, simulateQ_spec_query, rawBare, bare,
      RandomOracleEncoding.singleImpl, RandomOracleEncoding.singleHashImpl]
  · simp only [compilePrefix, singleFrontend, QueryImpl.mk_apply, QueryImpl.add_apply_inr,
      simulateQ_spec_query, rawBare, bare]

theorem prefix_nonce_split {tail : Nat} {α : Type}
    (program : OracleComp (PrefixWorld tail) α) (win : α → Prop) :
    ENNReal.absDiff
      Pr{let z ← (simulateQ rawBare program).run ∅}[win z.1]
      Pr{let z ← (simulateQ (rawHandler false) program).run Tables.empty}[win z.1] ≤
      Pr{let z ← (simulateQ (rawHandler false) program).run Tables.empty}[Overlap z.2] :=
  raw_split_advantage program win

theorem prefix_overlap_charge {tail : Nat} (sp : Profile)
    (d : SchnorrCurve.Scalar) (hd : d ≠ 0)
    (program : OracleComp (PrefixWorld tail) (Bool × SchnorrCurve.Log))
    (covered : ∀ z ∈ support ((simulateQ (rawHandler false) program).run Tables.empty),
      Overlap z.2 → ∃ s : Security.Nonce.Request, s.sk = be 66 d.val ∧
        (s.mask sp).size = 66 ∧ s.aux ∈ z.1.2.1 ∧ s.address sp ∈ z.1.2.2) :
    ENNReal.absDiff
      Pr{let z ← (simulateQ rawBare program).run ∅}[z.1.1 = true]
      Pr{let z ← (simulateQ (rawHandler false) program).run Tables.empty}[z.1.1 = true] ≤
      Pr{let z ← (simulateQ (rawHandler false) program).run Tables.empty}[
        (SchnorrCurve.nonceWitness sp (d • generator) z.1.2).isSome = true] := by
  refine (prefix_nonce_split program (fun x => x.1 = true)).trans ?_
  apply prEvent_mono_of_support
  intro z hz h
  obtain ⟨s,sk,hw,hs,hr⟩ := covered z hz h
  exact SchnorrCurve.nonceWitness_complete sp d hd s z.1.2 sk hw hs hr

end P521.Spec.SchnorrRoute
