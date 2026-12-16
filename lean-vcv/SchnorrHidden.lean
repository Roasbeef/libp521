import SchnorrReplay
import P521Schnorr

/-! The public log scanner for nonce-domain overlaps, composed with the
actual P-521 public key relation. -/

namespace P521.Spec.SchnorrCurve

open Security.Nonce OracleComp OracleSpec
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

abbrev Log := List Bytes × List Bytes

/-- No signing key is needed to build the candidates: the public list of
auxiliary inputs and the list of raw probes are sufficient. -/
def nonceCandidates (sp : Profile) (log : Log) : List Scalar :=
  log.1.flatMap fun aux => log.2.map fun raw => (candidate sp aux raw : Scalar)

def nonceWitness (sp : Profile) (pk : Point) (log : Log) : Option Scalar :=
  (nonceCandidates sp log).find? fun a => decide (a • generator = pk)

theorem nonceWitness_sound (sp : Profile) {pk : Point} {log : Log} {a : Scalar}
    (h : nonceWitness sp pk log = some a) : a • generator = pk := by
  exact of_decide_eq_true ((List.find?_eq_some_iff_append.mp h).1)

theorem nonceWitness_complete (sp : Profile) (d : Scalar) (_hd : d ≠ 0)
    (s : Request) (log : Log) (sk : s.sk = be 66 d.val)
    (width : (s.mask sp).size = 66)
    (hs : s.aux ∈ log.1) (hr : s.address sp ∈ log.2) :
    (nonceWitness sp (d • generator) log).isSome = true := by
  have bound : d.val < 256^66 := d.val_lt.trans (by decide)
  have scalar : s.secret = d.val := by
    unfold Request.secret
    rw [sk, Triple.num_be _ _ bound]
  have small : s.secret < 256^66 := by
    rw [scalar]
    exact bound
  have hit := s.candidate_of_hit sp (s.address sp) width small rfl
  have relation : (candidate sp s.aux (s.address sp) : Scalar) • generator =
      d • generator := by
    rw [hit, scalar, ZMod.natCast_zmod_val]
  apply List.find?_isSome.mpr
  refine ⟨_, List.mem_flatMap.mpr ⟨s.aux, hs, List.mem_map.mpr ⟨s.address sp, hr, rfl⟩⟩,
    decide_eq_true relation⟩

/-- A hit charge for a completed transcript. The separate log-coverage
premise states explicitly how the modeled overlap must have been logged.
This theorem does not provide a signing simulator from the public key. -/
theorem nonce_overlap_charge (sp : Profile) (d : Scalar) (hd : d ≠ 0)
    (program : OracleComp Roles (Bool × Log))
    (covered : ∀ z ∈ support ((simulateQ (handler false) program).run Tables.empty),
      Overlap z.2 → ∃ s : Request, s.sk = be 66 d.val ∧ (s.mask sp).size = 66 ∧
        s.aux ∈ z.1.2.1 ∧ s.address sp ∈ z.1.2.2) :
    ENNReal.absDiff
      Pr{let z ← (simulateQ bare program).run ∅}[z.1.1 = true]
      Pr{let z ← (simulateQ (handler false) program).run Tables.empty}[z.1.1 = true] ≤
      Pr{let z ← (simulateQ (handler false) program).run Tables.empty}[
        (nonceWitness sp (d • generator) z.1.2).isSome = true] := by
  refine (split_advantage program (fun x => x.1 = true)).trans ?_
  apply prEvent_mono_of_support
  intro z hz hbad
  obtain ⟨s, sk, hw, hs, hr⟩ := covered z hz hbad
  exact nonceWitness_complete sp d hd s z.1.2 sk hw hs hr

end
end P521.Spec.SchnorrCurve
