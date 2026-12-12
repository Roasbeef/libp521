import SchnorrAdapterBudget

/-! Condition the typed CMA game on the scalar sampled by key generation. -/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrCurve

noncomputable section

open scoped Classical in
def typedTrial (id : String) (d : Scalar) (tail : Nat) (a : WireAdversary tail) :
    OracleComp (unifSpec + HashOracle) Bool := do
  let p := normal (d • generator)
  let sk := orient (flip (d • generator)) d
  let ((m,sig),log) ← P521Signature.runWithSigningOracle p sk ((augmentedAdversary id tail a).main p)
  let ok ← P521Signature.verify p m sig
  return !log.wasQueried m && ok

end
end P521.Spec.SchnorrAdapter
