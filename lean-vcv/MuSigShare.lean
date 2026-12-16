import SchnorrCurve
import DraftShare
import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman

/-!
A successful share check exposes a linear equation in two nonce scalars
and the signer's secret. Reusing the same public pair across independent
equations permits extraction. This is a conditional reduction for public
evidence. It does not produce forks or give the adversary a signing oracle.
-/

namespace P521.Spec.Security.MuSig

open SchnorrCurve DiffieHellman OracleComp
open scoped ENNReal

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- Each round may choose a different roster, slot and aggregate nonce. -/
structure ShareRow where
  group : Roster
  round : Round
  slot : Nat
  raw : Bytes

namespace ShareRow

def accepts (t : ShareRow) (p u v : Point) : Prop :=
  (t.group.keys[t.slot]?.bind unpack) = some (affinePoint p) ∧
  t.round.pairs[t.slot]? = some (affinePoint u, affinePoint v) ∧
  checkShare t.group t.round t.slot t.raw = some (num t.raw)

def binding (t : ShareRow) : Scalar := t.round.binding

def coefficient (t : ShareRow) : Scalar :=
  ↑(t.round.challenge * (t.group.weights[t.slot]?).getD 0)

def value (t : ShareRow) : Scalar := num t.raw

/-- Each checked response uses the original nonce pair and roster weight. -/
theorem equation {t : ShareRow} {p u v : Point} (ok : t.accepts p u v) :
    t.value • generator = u + t.binding • v + t.coefficient • p := by
  obtain ⟨key, pair, check⟩ := ok
  obtain ⟨bytes, atKey, parsed⟩ := Option.bind_eq_some_iff.mp key
  simp only [checkShare, pair, atKey, parsed, Option.bind_eq_bind, Option.bind_some,
    guard, Option.bind_eq_some_iff] at check
  obtain ⟨_, size, w, weight, _, passed, _⟩ := check
  split at size
  · rename_i small
    split at passed
    · rename_i diff
      unfold value coefficient binding
      rw [weight, Option.getD_some, nat_action, nat_action, nat_action]
      exact (difference_zero p u v _ _ _ _ small.2).mp diff
    contradiction
  contradiction

private theorem subtract {a b : ShareRow} {p u v : Point}
    (ha : a.accepts p u v) (hb : b.accepts p u v) :
    (b.value - a.value) • generator =
      (b.binding - a.binding) • v + (b.coefficient - a.coefficient) • p := by
  rw [sub_smul, equation hb, equation ha, sub_smul, sub_smul]
  abel

/-- Two rows suffice if the binding is unchanged. Distinct challenges
    alone would ignore changes in the roster weight. -/
theorem same_binding {a b : ShareRow} {p u v : Point}
    (ha : a.accepts p u v) (hb : b.accepts p u v) (same : b.binding = a.binding)
    (ne : b.coefficient ≠ a.coefficient) :
    ((b.coefficient - a.coefficient)⁻¹ * (b.value - a.value)) • generator = p := by
  rw [mul_smul, subtract ha hb, same, sub_self, zero_smul Scalar v, zero_add,
    inv_smul_smul₀ (sub_ne_zero.mpr ne)]

end ShareRow

structure ShareFork where
  a : ShareRow
  b : ShareRow
  c : ShareRow

namespace ShareFork

/-- This determinant cancels both nonce contributions. -/
def det (t : ShareFork) (column : ShareRow → Scalar) : Scalar :=
  (t.b.binding - t.a.binding) * (column t.c - column t.a) -
  (t.c.binding - t.a.binding) * (column t.b - column t.a)

def wins (t : ShareFork) (p : Point) : Prop :=
  t.det ShareRow.coefficient ≠ 0 ∧
    ∃ u v, t.a.accepts p u v ∧ t.b.accepts p u v ∧ t.c.accepts p u v

def extract (t : ShareFork) : Scalar :=
  (t.det ShareRow.coefficient)⁻¹ * t.det ShareRow.value

/-- The extractor needs only the public rows. The shared nonce points
    occur in the success criterion and need no discrete-log witnesses. -/
theorem extract_correct {t : ShareFork} {p : Point} (win : t.wins p) :
    t.extract • generator = p := by
  obtain ⟨nz, u, v, ha, hb, hc⟩ := win
  have cancel : t.det ShareRow.value • generator = t.det ShareRow.coefficient • p := by
    unfold det
    rw [sub_smul, mul_smul, mul_smul, ShareRow.subtract ha hc, ShareRow.subtract ha hb]
    have cross (x y z w : Scalar) :
        x • (y • v + w • p) - y • (x • v + z • p) = (x*w - y*z) • p := by
      rw [smul_add x (y • v) (w • p), smul_add y (x • v) (z • p),
        ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, mul_comm x y,
        add_sub_add_left_eq_sub, sub_smul]
    exact cross _ _ _ _
  rw [extract, mul_smul, cancel, inv_smul_smul₀ nz]

noncomputable section

local instance : SampleableType Scalar := SampleableType.ofFintype _

def solver (adv : Point → ProbComp ShareFork) : DLogAdversary Scalar Point :=
  fun _ p => extract <$> adv p

/-- A public-key adversary producing three independent accepting rows
    for the same pair solves the P-521 discrete log with at least that
    probability. As in VCVio's experiment the scalar can be zero. -/
theorem success_le_dlog (adv : Point → ProbComp ShareFork) :
    Pr{let d ← $ᵗ Scalar; let t ← adv (d • generator)}[t.wins (d • generator)] ≤
      Pr{let ok ← dlogExperiment generator (solver adv)}[ok = true] := by
  let experiment : ProbComp (Scalar × ShareFork) := do
    let d ← $ᵗ Scalar
    let t ← adv (d • generator)
    return (d, t)
  have bound := prEvent_mono experiment (fun x => x.2.wins (x.1 • generator))
    (fun x => x.2.extract = x.1) (fun _ win => generator_bijective.1 (extract_correct win))
  simpa only [experiment, dlogExperiment, solver, monad_norm, Function.comp_def, decide_eq_true_eq]
    using bound

end

end ShareFork

end P521.Spec.Security.MuSig
