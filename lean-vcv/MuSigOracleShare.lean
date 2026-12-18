import MuSigOMDL
import MuSigExtensions

/-!
A signer can check the public inputs of a reservation before asking for
a logarithm. A failed claim or attempt needs no query. The only private
inputs in the equivalence proof are the signer's own key and nonce scalars.
-/
namespace P521.Spec.Security.MuSig.OMDL

open SchnorrCurve OracleComp OracleSpec
noncomputable section

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {q : Nat}

structure SigningRequest where
  group : Roster
  slot : Nat
  bound : Option Bytes
  msg : Bytes
  pairs : List Bytes

namespace SigningRequest

def coefficients (s : SigningRequest) (sp : Profile) (X : Point) (pair : Point × Point) :
    Option Coeff := do
  let pk ← raw X
  guard (s.group.keys[s.slot]? = some pk)
  guard (s.bound = none ∨ s.bound = some s.msg)
  let u ← raw pair.1
  let v ← raw pair.2
  guard (s.pairs[s.slot]? = some (u ++ v))
  let r ← prepare sp s.group s.msg s.pairs
  let w ← s.group.weights[s.slot]?
  return ⟨r.binding,r.challenge*w⟩

def oracleShare (s : SigningRequest) (sp : Profile) (X : Point)
    (pairs : Fin q → Point × Point) (i : Fin q) : DLog q (Option Bytes) :=
  match s.coefficients sp X (pairs i) with
  | none => pure none
  | some a => do
    let z ← OracleSpec.query (spec := Linear q →ₒ Scalar) (a.request i)
    return some (be 66 z.val)

theorem oracleShare_cost (s : SigningRequest) (sp : Profile) (X : Point)
    (pairs : Fin q → Point × Point) (i : Fin q) :
    (s.oracleShare sp X pairs i).IsQueryBoundP (fun _ => True)
      (s.coefficients sp X (pairs i)).isSome.toNat := by
  unfold oracleShare
  split <;> simp_all

private theorem prepared_pair {s : SigningRequest} {sp : Profile} {r : Round}
    {u v : Scalar} (hu : u ≠ 0) (hv : v ≠ 0)
    (slot : s.pairs[s.slot]? = some (pack (base u.val) ++ pack (base v.val)))
    (prep : prepare sp s.group s.msg s.pairs = some r) :
    r.pairs[s.slot]? = some (base u.val,base v.val) := by
  unfold prepare at prep
  obtain ⟨_,_,prep⟩ := Option.bind_eq_some_iff.mp prep
  obtain ⟨ps,parsed,prep⟩ := Option.bind_eq_some_iff.mp prep
  obtain ⟨_,_,prep⟩ := Option.bind_eq_some_iff.mp prep
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp prep
  rw [← Option.some.inj out]
  change ps[s.slot]? = _
  have mapped := List.mapM_eq_some_iff_forall₂.mp parsed
  obtain ⟨idx,eq⟩ := List.getElem?_eq_some_iff.mp slot
  have idx' : s.slot < ps.length := by rw [← mapped.length_eq]; exact idx
  have ok := mapped.get idx idx'
  simp only [List.get_eq_getElem,eq] at ok
  obtain ⟨width,left,right⟩ := split_sig (pack (base u.val)) (pack (base v.val))
    (by simp [pack,be]) (by simp [pack,be])
  simp only [width,guard_true,left,right,
    unpack_base _ u.val_lt (by simpa using hu),unpack_base _ v.val_lt (by simpa using hv),
    Option.bind_eq_bind,Option.bind_some,Option.pure_def] at ok
  rw [List.getElem?_eq_getElem idx',← ok]

theorem oracleShare_exact (s : SigningRequest) (sp : Profile) (x : Scalar)
    (uv : Fin q → Scalar × Scalar) (i : Fin q)
    (hx : x ≠ 0) (hu : (uv i).1 ≠ 0) (hv : (uv i).2 ≠ 0) :
    let res : Reservation := ⟨pack (base x.val),(uv i).1.val,(uv i).2.val⟩
    let t := (claim (some res) s.group s.slot s.bound).2
    (simulateQ (logs (x • generator) (publish ∘ uv))
      (s.oracleShare sp (x • generator) (publish ∘ uv) i)).run =
        (attempt sp t x.val s.msg s.pairs).2 := by
  have pos : 0 < x.val := Nat.pos_of_ne_zero (by simpa using hx)
  simp only [oracleShare,coefficients,Function.comp_apply,publish,generator_raw _ hx,
    generator_raw _ hu,generator_raw _ hv,attempt,claim,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def]
  by_cases key : s.group.keys[s.slot]? = some (pack (base x.val))
  · simp only [key,guard_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      share,pos,x.val_lt,and_self]
    by_cases msg : s.bound = none ∨ s.bound = some s.msg
    · by_cases slot : s.pairs[s.slot]? =
          some (pack (base (uv i).1.val) ++ pack (base (uv i).2.val))
      · simp only [msg,slot,guard_true,Option.bind_some,Option.pure_def]
        cases prep : prepare sp s.group s.msg s.pairs with
        | none => simp
        | some r =>
          cases weight : s.group.weights[s.slot]? with
          | none => simp
          | some w =>
            obtain ⟨responseEq,checked⟩ := local_share s.group r s.slot w x uv i hx key
              (prepared_pair hu hv slot prep) weight
            simp only [Option.bind_some,simulateQ_bind,simulateQ_spec_query,
              Id.run_bind,simulateQ_pure,Id.run_pure,← responseEq,checked]
            rfl
      · simp [guard,msg,slot]
    · simp [guard,msg]
  · simp [guard,key]

private theorem accepted {p : Prop} [Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  by_contra bad
  simp [guard,bad] at h

/-- The oracle uses only the public challenge points. The equality assumes
    that the selected pair represents the successful reservation. It holds
    even if the claim, message, or other parties' nonce pairs are invalid. -/
theorem reserve_exact (s : SigningRequest) {sp : Profile} {d : Nat} {seed : Bytes}
    {res : Reservation} (made : reserve sp d seed = some res)
    (pairs : Fin q → Point × Point) (i : Fin q)
    (pair : pairs i = (res.first • generator,res.second • generator)) :
    let X := (d : Scalar) • generator
    let t := (claim (some res) s.group s.slot s.bound).2
    (simulateQ (logs X pairs) (s.oracleShare sp X pairs i)).run =
      (attempt sp t d s.msg s.pairs).2 := by
  obtain ⟨uv, rfl⟩ : ∃ uv : Fin q → Scalar × Scalar, publish ∘ uv = pairs := by
    have represented (j : Fin q) : ∃ z, publish z = pairs j := by
      obtain ⟨u,hu⟩ := generator_bijective.2 (pairs j).1
      obtain ⟨v,hv⟩ := generator_bijective.2 (pairs j).2
      exact ⟨(u,v),Prod.ext hu hv⟩
    exact ⟨fun j => (represented j).choose,funext fun j => (represented j).choose_spec⟩
  have scalars : uv i = (↑res.first,↑res.second) := by
    rw [← nat_action,← nat_action] at pair
    exact Prod.ext (generator_bijective.1 (congrArg Prod.fst pair))
      (generator_bijective.1 (congrArg Prod.snd pair))
  unfold reserve at made
  obtain ⟨_,valid,rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,nz,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨pos,small,_⟩ := accepted valid
  have first : 0 < res.first ∧ res.first < n := by
    rw [← Option.some.inj done]
    exact ⟨Nat.pos_of_ne_zero (accepted nz).1,Nat.mod_lt _ prime_n.pos⟩
  have second : 0 < res.second ∧ res.second < n := by
    rw [← Option.some.inj done]
    exact ⟨Nat.pos_of_ne_zero (accepted nz).2,Nat.mod_lt _ prime_n.pos⟩
  have dx : (d : Scalar).val = d := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt small]
  have du : (uv i).1.val = res.first := by
    rw [scalars]
    exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt first.2)
  have dv : (uv i).2.val = res.second := by
    rw [scalars]
    exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt second.2)
  have nzVal {a : Scalar} {k : Nat} (eq : a.val = k) (hk : 0 < k) : a ≠ 0 := by
    intro zero
    rw [zero,ZMod.val_zero] at eq
    exact hk.ne eq
  have eq := oracleShare_exact s sp d uv i (nzVal dx pos)
    (nzVal du first.1) (nzVal dv second.1)
  have pk : res.pk = pack (base d) := by rw [← Option.some.inj done]
  dsimp only at eq
  rw [dx,du,dv,← pk] at eq
  exact eq

/-- Charge by the actual draft result, including all rejection paths. -/
theorem reserve_cost (s : SigningRequest) {sp : Profile} {d : Nat} {seed : Bytes}
    {res : Reservation} (made : reserve sp d seed = some res)
    (pairs : Fin q → Point × Point) (i : Fin q)
    (pair : pairs i = (res.first • generator,res.second • generator)) :
    let X := (d : Scalar) • generator
    let t := (claim (some res) s.group s.slot s.bound).2
    (s.oracleShare sp X pairs i).IsQueryBoundP (fun _ => True)
      (attempt sp t d s.msg s.pairs).2.isSome.toNat := by
  intro X t
  have eq := s.reserve_exact made pairs i pair
  change (simulateQ (logs X pairs) (s.oracleShare sp X pairs i)).run =
    (attempt sp t d s.msg s.pairs).2 at eq
  rw [← eq]
  have bound := s.oracleShare_cost sp X pairs i
  unfold oracleShare at bound ⊢
  cases h : s.coefficients sp X (pairs i) <;> rw [h] at bound <;>
    simpa only [simulateQ_pure,simulateQ_bind,simulateQ_spec_query,
      Id.run_bind,Id.run_pure,Option.isSome_none,Option.isSome_some] using bound

/-- Ask the signing oracle only after validation. Its replay policy
    may also reject a request on a previously used slot. -/
def playerShare (s : SigningRequest) (sp : Profile) (X : Point)
    (pairs : Fin q → Point × Point) (i : Fin q) (next : Option Bytes → Player q) :
    Player q :=
  match s.coefficients sp X (pairs i) with
  | none => next none
  | some a => do
    let z ← OracleSpec.query (spec := (Fin q × Coeff) →ₒ Option Scalar) (i,a)
    next (z.map fun v => be 66 v.val)

/-- On a fresh handle the continuation receives the exact draft reply.
    A successful query installs the first equation in the replay table. -/
theorem playerShare_exact (s : SigningRequest) {sp : Profile} {d : Nat} {seed : Bytes}
    {res : Reservation} (made : reserve sp d seed = some res)
    (uv : Fin q → Scalar × Scalar) (i : Fin q)
    (pair : uv i = (↑res.first,↑res.second)) (table : Table q) (fresh : table i = .unused)
    (next : Option Bytes → Player q) :
    let x : Scalar := d
    let X := x • generator
    let t := (claim (some res) s.group s.slot s.bound).2
    let out := (attempt sp t d s.msg s.pairs).2
    let updated := match s.coefficients sp X (publish (uv i)) with
      | none => table
      | some a => Function.update table i (.once a (a.share x (uv i)))
    sign x uv (s.playerShare sp X (publish ∘ uv) i next) table =
      sign x uv (next out) updated := by
  intro x X t out updated
  have points : (publish ∘ uv) i = (res.first • generator,res.second • generator) := by
    simp only [Function.comp_apply,pair,publish,nat_action]
  have eq := s.reserve_exact made _ i points
  change (simulateQ (logs X (publish ∘ uv)) (s.oracleShare sp X (publish ∘ uv) i)).run = out at eq
  rw [← eq]
  unfold updated playerShare oracleShare
  simp only [Function.comp_apply]
  cases s.coefficients sp X (publish (uv i)) with
  | none => rfl
  | some a =>
    simp only [sign,play,construct_query_bind,fresh,Slot.plan,simulateQ_bind,
      simulateQ_spec_query,Id.run_bind,simulateQ_pure,Id.run_pure]
    unfold X
    rw [share_correct]
    rfl

end SigningRequest
end
end P521.Spec.Security.MuSig.OMDL
