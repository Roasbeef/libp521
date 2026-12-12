import SchnorrDynamicLog
import SchnorrEager

/-!
A detected raw/nonce overlap yields a public-key witness. In the same
typed CMA game use that witness to construct a fresh forgery directly.
This avoids treating the overlap scanner as a standalone DLog solver
that is somehow already able to get chosen-message signatures.
-/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrCurve

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def seenWidth : List Bytes → Nat
  | [] => 0
  | a :: xs => max a.size (seenWidth xs)

theorem seenWidth_le (m : Bytes) (seen : List Bytes) (h : m ∈ seen) :
    m.size ≤ seenWidth seen := by
  induction seen with
  | nil => contradiction
  | cons s rest ih =>
    rcases List.mem_cons.mp h with e | hr
    · rw [e]
      exact Nat.le_max_left _ _
    · exact (ih hr).trans (Nat.le_max_right _ _)

def freshMessage (seen : List Bytes) : Bytes :=
  Array.replicate (seenWidth seen + 1) 0

theorem freshMessage_not_mem (seen : List Bytes) : freshMessage seen ∉ seen := by
  intro h
  have bound := seenWidth_le _ _ h
  simp [freshMessage] at bound

def witnessResponse (a c : Scalar) : TypedSig :=
  (SchnorrCurve.encode generator, orient (flip generator) 1 + c*a)

theorem witnessResponse_valid (pk : Point) (a c : Scalar) (h : a • generator = pk) :
    let sig := witnessResponse a c
    rSigma.verify pk sig.1 c sig.2 = true := by
  simp only [witnessResponse,rSigma,P521.NormalizedSchnorr.sigma]
  refine @decide_eq_true _ ?_ ?_
  change _ = lift (SchnorrCurve.encode generator) + c • pk
  rw [lift_encode,add_smul,mul_smul,h]
  have nonce := normal_raw_eq generator 1 (one_smul _ _)
  rw [nonce]

def witnessForge (a : Scalar) (seen : List Bytes) : OracleComp TypedWorld (Bytes × TypedSig) := do
  let m := freshMessage seen
  let c ← typedHash m (SchnorrCurve.encode generator)
  return (m,witnessResponse a c)

theorem witnessForge_fresh (a : Scalar) (seen : List Bytes) (sig : Bytes × TypedSig)
    (h : sig ∈ support (witnessForge a seen)) : sig.1 ∉ seen := by
  unfold witnessForge at h
  obtain ⟨c,_,h⟩ := mem_support_bind_peel _ _ h
  rw [eq_of_mem_support_pure _ h]
  exact freshMessage_not_mem _

theorem witnessForge_one_hash (a : Scalar) (seen : List Bytes) :
    (witnessForge a seen).IsQueryBoundP (· matches .inl (.inr _)) 1 ∧
    (witnessForge a seen).IsQueryBoundP (· matches .inr _) 0 := by
  constructor <;> simp [witnessForge,typedHash]

def augmentedAdversary (id : String) (tail : Nat)
    (a : WireAdversary tail) : SignatureAlg.UnforgeableAdversary P521Signature where
  main p := match SchnorrCurve.encode p with
    | none => pure (#[],(none,0))
    | some pk => do
      let z ← (simulateQ (eagerImpl id pk tail) (a pk)).run (State.empty tail)
      match maskWitness id p z.2.auxLog z.2.rawLog with
      | some witness => witnessForge witness (z.2.seen.map Subtype.val)
      | none => return (z.1.1.val,(unpack z.1.2).getD (none,0))

end
end P521.Spec.SchnorrAdapter
