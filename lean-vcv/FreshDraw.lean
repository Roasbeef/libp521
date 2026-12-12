import HardenedWide
import MuSigOracle
import SchnorrCurve

/-!
A fresh 98-byte draw can reduce to zero. The executable Schnorr signer
uses one such nonce. MuSig2 needs two, and the product law requires a
miss at both framed addresses. Cached failures are replayed unchanged.
-/
namespace P521.Spec.Security

open OracleComp SchnorrCurve HDOracle
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048

def zeroRate : ℝ≥0∞ := ((256^98 / n + 1 : Nat) : ℝ≥0∞) / (256^98 : Nat)

theorem schnorr_reject (sp : Profile) (req : Nonce.Request)
    (d : Scalar) (hd : d ≠ 0) (key : req.sk = be 66 d.val) :
    Pr{let x ← $ᵗ Nonce.Draw}[Nonce.sampled sp req x = none] = zeroRate := by
  have reject : (fun x => Nonce.sampled sp req x = none) =
      fun x : Nonce.Draw => x.val % n = 0 := by
    funext x
    rw [sampled_response sp req x d hd key]
    simp [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  rw [reject]
  exact wide_zero

namespace MuSig

theorem fresh_success {sp : Profile} {s : Session} {c : Cache}
    (hs : s.valid) (first : c (s.request sp.id .first) = none)
    (second : c (s.request sp.id .second) = none) :
    Pr{let z ← run sp s c}[z.1.isSome] = (1 - zeroRate)^2 := by
  have nz : Pr{let x ← $ᵗ Draw}[x.val % n ≠ 0] = 1 - zeroRate := by
    exact (prEvent_not_eq_one_sub ($ᵗ Draw) (fun x => x.val % n = 0)).trans
      (congrArg (1 - ·) wide_zero)
  have both := prEvent_bind_and_eq_mul ($ᵗ Draw) (fun _ => $ᵗ Draw)
    (fun y => y.val % n ≠ 0) (fun x => x.val % n ≠ 0) (fun _ => nz)
  have test (x y : Draw) :
      (sampled s x y).isSome = true ↔ y.val % n ≠ 0 ∧ x.val % n ≠ 0 := by
    by_cases a : x.val % n = 0 <;> by_cases b : y.val % n = 0 <;>
      simp [sampled,guard,a,b]
  rw [run_fresh hs first second,pow_two]
  rw [nz] at both
  simpa only [prEvent_norm,test] using both

end MuSig
end
end P521.Spec.Security
