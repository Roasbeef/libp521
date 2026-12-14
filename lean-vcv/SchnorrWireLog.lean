import SchnorrWireGame

/-! Trace the actual oracle reads used by frontend signing, without
    changing any answer or adding oracle calls. -/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrRoute SchnorrCurve Security

noncomputable section

set_option maxRecDepth 6000

structure SignReceipt where
  mask : Bytes
  nonceAddress : Bytes
  answer : Option Bytes

def signLogged (id : String) (tail : Nat) (d : Scalar) (ask : WireSign) :
    OracleComp (Frontend tail) SignReceipt := do
  let ax ← askCell (tail := tail) (.inl ask.1)
  let mask := maskDraw ax
  let nonceAddress := nonceAddr id d ask mask
  let nx ← askPrivate (tail := tail) nonceAddress
  let k := reducedChallenge nx.1
  let r := SchnorrCurve.encode (k • generator)
  let c ← askCell (tail := tail) (.inr (ask.2,r))
  return ⟨mask,nonceAddress,pack (round d k (reducedChallenge c))⟩

theorem signLogged_erase (id : String) (tail : Nat) (d : Scalar) (ask : WireSign) :
    SignReceipt.answer <$> signLogged id tail d ask = signBody id tail d ask := by
  simp [signLogged,signBody,map_bind]

theorem signLogged_address (id : String) (tail : Nat) (d : Scalar) (ask : WireSign)
    (x : SignReceipt) (hx : x ∈ support (signLogged id tail d ask)) :
    x.mask.size = 66 ∧ x.nonceAddress = nonceAddr id d ask x.mask := by
  unfold signLogged at hx
  obtain ⟨u,_,hx⟩ := mem_support_bind_peel _ _ hx
  obtain ⟨v,_,hx⟩ := mem_support_bind_peel _ _ hx
  obtain ⟨w,_,hx⟩ := mem_support_bind_peel _ _ hx
  have e := eq_of_mem_support_pure _ hx
  subst x
  exact ⟨by simp [maskDraw,be],rfl⟩

def handleLogged (id : String) (tail : Nat) (d : Scalar) (pk : PackedPoint) :
    QueryImpl (Wire tail) (StateT (State tail) (OracleComp (Frontend tail))) where
  toFun
  | .inl q => handleBody id tail d pk (.inl q)
  | .inr ask => fun s => do
    let z ← signLogged id tail d ask
    return (z.answer,recordSign s ask z.mask)

end
end P521.Spec.SchnorrAdapter
