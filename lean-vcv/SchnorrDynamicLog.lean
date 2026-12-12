import SchnorrPrefixNonce
import SchnorrTypedAdapter

/-! A log may record the actual byte mask from a preceding random-oracle
call, rather than assuming the auxiliary oracle is a fixed profile. -/
namespace P521.Spec.SchnorrAdapter

open SchnorrCurve SchnorrRoute OracleComp OracleSpec TwoRoleOracle
open Security.Nonce
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def maskProfile (id : String) (mask : Bytes) : Profile :=
  ⟨id, fun _ _ => mask⟩

def maskCandidates (id : String) (auxLog : List (Aux × Bytes)) (rawLog : List Bytes) :
    List Scalar :=
  auxLog.flatMap fun (aux, mask) =>
    rawLog.map fun raw => (candidate (maskProfile id mask) aux.val raw : Scalar)

def maskWitness (id : String) (pk : Point) (auxLog : List (Aux × Bytes))
    (rawLog : List Bytes) : Option Scalar :=
  (maskCandidates id auxLog rawLog).find? fun a => decide (a • generator = pk)

theorem maskWitness_sound (id : String) {pk : Point} {auxLog : List (Aux × Bytes)}
    {rawLog : List Bytes} {a : Scalar} (h : maskWitness id pk auxLog rawLog = some a) :
    a • generator = pk :=
  of_decide_eq_true ((List.find?_eq_some_iff_append.mp h).1)

theorem maskWitness_complete (id : String) (d : Scalar) (hd : d ≠ 0)
    (auxLog : List (Aux × Bytes)) (rawLog : List Bytes)
    (aux : Aux) (mask msg : Bytes) (hm : mask.size = 66)
    (aux_mem : (aux, mask) ∈ auxLog)
    (hit : (Request.address ⟨be 66 d.val, msg, aux.val⟩ (maskProfile id mask)) ∈ rawLog) :
    (maskWitness id (normal (d • generator)) auxLog rawLog).isSome = true := by
  let s : Request := ⟨be 66 d.val, msg, aux.val⟩
  let pr := maskProfile id mask
  let raw := s.address pr
  have dval : d.val < 256^66 := d.val_lt.trans (by decide)
  have sec : s.secret = signed d.val (base d.val).y := by
    unfold Request.secret
    change signed (num (be 66 d.val)) (base (num (be 66 d.val))).y = _
    rw [Triple.num_be _ _ dval]
  have small : s.secret < 256^66 := by
    rw [sec]
    unfold signed
    split
    · exact dval
    · exact (Nat.mod_lt _ (by decide : 0 < n)).trans (by decide)
  have a := s.candidate_of_hit pr raw hm small rfl
  have checked : (candidate pr aux.val raw : Scalar) • generator = normal (d • generator) := by
    change (candidate pr s.aux raw : Scalar) • generator = _
    rw [a, sec, scalar_normal d hd]
    exact normal_raw_eq _ _ rfl
  apply List.find?_isSome.mpr
  exact ⟨_, List.mem_flatMap.mpr ⟨(aux,mask),aux_mem,List.mem_map.mpr ⟨raw,hit,rfl⟩⟩,
    decide_eq_true checked⟩

structure DynamicLog where
  masks : List (Aux × Bytes)
  probes : List Bytes

/-- Lift the raw-role hop to logged public masks from the actual
oracle replies. A signing wrapper should supply the coverage premise
by tracing its private calls and its outward raw probes. -/
theorem dynamic_overlap_charge {tail : Nat} (id : String) (d : Scalar) (hd : d ≠ 0)
    (program : OracleComp (PrefixWorld tail) (Bool × DynamicLog))
    (covered : ∀ z ∈ support ((simulateQ (rawHandler false) program).run Tables.empty),
      Overlap z.2 → ∃ (aux : Aux) (mask msg : Bytes), mask.size = 66 ∧
        (aux,mask) ∈ z.1.2.masks ∧
        Request.address ⟨be 66 d.val,msg,aux.val⟩ (maskProfile id mask) ∈ z.1.2.probes) :
    ENNReal.absDiff
      Pr{let z ← (simulateQ rawBare program).run ∅}[z.1.1 = true]
      Pr{let z ← (simulateQ (rawHandler false) program).run Tables.empty}[z.1.1 = true] ≤
      Pr{let z ← (simulateQ (rawHandler false) program).run Tables.empty}[
        (maskWitness id (normal (d • generator)) z.1.2.masks z.1.2.probes).isSome = true] := by
  refine (prefix_nonce_split program (fun x => x.1 = true)).trans ?_
  apply prEvent_mono_of_support
  intro z hz h
  obtain ⟨aux,mask,msg,width,aux_mem,hit⟩ := covered z hz h
  exact maskWitness_complete id d hd _ _ aux mask msg width aux_mem hit

end
end P521.Spec.SchnorrAdapter
