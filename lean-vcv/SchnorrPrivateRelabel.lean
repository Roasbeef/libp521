import SchnorrWireGame
import VCVio.OracleComp.QueryTracking.RandomOracle.RoutingRelabel

/-!
Public labels for the private nonce table, after the shared-ROM game
has been split and cross-role overlap charged. Fixed key and mask
width make the private byte encoder injective in (mask,message).
-/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrCurve SchnorrRoute Security TwoRoleOracle

noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

abbrev Mask := {b : Bytes // b.size = 66}
abbrev Label := Mask × Msg

def maskSecret (secret : Nat) (m : Bytes) : Bytes :=
  (be 66 secret).zipWith (· ^^^ ·) m

private theorem unmask_right (secret : Nat) (m : Mask) :
    (maskSecret secret m.val).zipWith (· ^^^ ·) (be 66 secret) = m.val := by
  apply Array.ext
  · simp [maskSecret,be,m.property]
  · intro i hi hj
    simp only [maskSecret,Array.getElem_zipWith]
    have xorTwice (a b : UInt8) : (a ^^^ b) ^^^ a = b := by
      rw [UInt8.xor_comm a b, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]
    exact xorTwice _ _

def privateAddr (id : String) (pk : XOnly) (secret : Nat) (t : Label) : Bytes :=
  Security.query id 98 "schnorr/nonce" [maskSecret secret t.1.val,pk.val,t.2.val]

theorem privateAddr_inj (id : String) (pk : XOnly) (secret : Nat) :
    Function.Injective (privateAddr id pk secret) := by
  intro a b same
  have fit (t : Label) : ∀ x ∈ [maskSecret secret t.1.val,pk.val,t.2.val], x.size < 2^64 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl)
    · simp [maskSecret,be,t.1.property]
    · rw [pk.property.1]; decide
    · exact t.2.property
  have fields := (query_inj (by decide : (text "schnorr/nonce").size < 2^64)
    (by decide : (text "schnorr/nonce").size < 2^64) (by decide : 98 < 2^64)
    (by decide : 98 < 2^64) (fit a) (fit b) same).2.2
  simp only [List.cons.injEq, and_true, eq_self, true_and] at fields
  have mask := congrArg (fun x : Bytes => x.zipWith (· ^^^ ·) (be 66 secret)) fields.1
  rw [unmask_right,unmask_right] at mask
  exact Prod.ext (Subtype.ext mask) (Subtype.ext fields.2)

theorem privateAddr_actual (id : String) (pk : XOnly) (d : Scalar)
    (hd : d ≠ 0) (key : SchnorrCurve.encode (d • generator) = some pk)
    (s : WireSign) (m : Mask) :
    nonceAddr id d s m.val = privateAddr id pk (signed d.val (base d.val).y) (m,s.2) := by
  have ds := Triple.num_be 66 d.val (d.val_lt.trans (by decide : n < 256^66))
  have pkBytes := (encode_bytes (d • generator)).trans (generator_raw d hd)
  rw [key,Option.map_some,Option.some.injEq] at pkBytes
  unfold nonceAddr privateAddr Security.Nonce.Request.address
  change Security.query id 98 "schnorr/nonce"
    [maskSecret (signed (num (be 66 d.val)) (base (num (be 66 d.val))).y) m.val,
      be 66 (base (num (be 66 d.val))).x,s.2.val] = _
  rw [ds,pkBytes]

def flatten {tail : Nat} (s : Tables Bytes (Raw tail)) :
    (Roles Bytes (Raw tail)).QueryCache :=
  ⟨fun t => s.side t.1 t.2⟩

private theorem flatten_record {tail : Nat} (s : Tables Bytes (Raw tail))
    (t : Bool × Bytes) (r : Raw tail) :
    flatten (s.record t r) = (flatten s).cacheQuery t r := by
  apply QueryCache.ext
  intro k
  obtain ⟨b,a⟩ := t
  obtain ⟨c,x⟩ := k
  cases b <;> cases c <;> by_cases h : x = a
  all_goals try subst x
  all_goals simp_all [flatten,Tables.record,Tables.side,QueryCache.cacheQuery_self,QueryCache.cacheQuery_of_ne]

theorem split_flatten {tail : Nat} {α : Type} (p : OracleComp (PrefixWorld tail) α)
    (s : Tables Bytes (Raw tail)) :
    (simulateQ (Roles Bytes (Raw tail)).romImpl p).run (flatten s) =ᵈ
      Prod.map id flatten <$> (simulateQ (rawHandler false) p).run s := by
  apply evalDistEq_simulateQ_run_map
  rintro (i | t) s
  · simp only [OracleSpec.romImpl,QueryImpl.add_apply_inl,rawHandler,coins,unifFwdImpl]
    exact EvalDistEq.rfl
  · simp only [OracleSpec.romImpl,rawHandler,QueryImpl.add_apply_inr,handler_run,
      Bool.false_eq_true,ite_false]
    have eq : flatten s t = s.side t.1 t.2 := rfl
    rw [randomOracle.run_eq,randomOracle.run_eq,eq]
    cases h : s.side t.1 t.2 with
    | none =>
      simp only [bind_assoc,pure_bind,map_bind,map_pure,Prod.map,id_eq,flatten_record]
      exact EvalDistEq.rfl
    | some r =>
      have hc : (flatten s).cacheQuery t r = flatten s := by
        apply QueryCache.ext
        intro other
        by_cases same : other = t
        · subst other; rw [QueryCache.cacheQuery_self,eq,h]
        · rw [QueryCache.cacheQuery_of_ne _ _ same]
      simp only [pure_bind,map_pure,Prod.map,id_eq,flatten_record,hc]
      exact EvalDistEq.rfl

def typedRoleAddr (id : String) (pk : XOnly) (secret : Nat) :
    Bytes ⊕ Label → Bool × Bytes
  | .inl x => (false,x)
  | .inr tag => (true,privateAddr id pk secret tag)

theorem typedRoleAddr_inj (id : String) (pk : XOnly) (secret : Nat) :
    Function.Injective (typedRoleAddr id pk secret) := by
  intro a b same
  cases a <;> cases b <;> simp [typedRoleAddr] at same ⊢
  all_goals first | exact same | exact privateAddr_inj _ _ _ same

theorem relabel_roles_run {tail : Nat} {α : Type}
    (id : String) (pk : XOnly) (secret : Nat)
    (p : OracleComp (unifSpec + ((Bytes ⊕ Label) →ₒ Raw tail)) α) :
    (simulateQ (Roles Bytes (Raw tail)).romImpl (p.mapLens
      (RandomOracleRouting.relabelLens (typedRoleAddr id pk secret) (fun _ => Equiv.refl _)))).run' ∅ =ᵈ
    (simulateQ ((Bytes ⊕ Label) →ₒ Raw tail).romImpl p).run' ∅ :=
  RandomOracleRouting.evalDistEq_run'_relabel
    _ (typedRoleAddr_inj id pk secret) _ p

end
end P521.Spec.SchnorrAdapter
