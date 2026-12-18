import MuSigAGMStream

/-!
The peer, signer and verifier ask the same byte oracle. Each address
has one bounded answer. A fixed stream lets us compare this program
with the protocol specification before we sample any replies.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec
open SchnorrRoute (Raw rawPrefix)
noncomputable section
set_option exponentiation.threshold 2048

variable {tail : Nat}

def fixed (stream : Bytes → Raw tail) : QueryImpl (Bytes →ₒ Raw tail) ProbComp :=
  ⟨fun x => pure (stream x)⟩

@[simp] theorem fixed_query (stream : Bytes → Raw tail) (x : Bytes) :
    fixed stream x = pure (stream x) := rfl

end
end P521.Spec.Security.MuSig.AGM.Lazy
