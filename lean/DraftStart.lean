import StartModel
import DraftAttempt

namespace P521.Spec.Triple

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

private theorem encode_nonce (a : Nat) (small : a < n) (bs : Bytes)
    (ok : packedBytes (accumulate a 105) bs) : bs = pack (base a) := by
  have nz := mt (finite_nonce a small).mpr ok.1
  exact ok.2.trans (oracle_packed a small nz).symm

theorem start_exact (sp : Profile) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (a c : Nat) (out : Option Bytes)
    (trace : startTrace sp g i sk fresh bound a c out) :
    start sp g i (num sk) bound fresh =
      out.map (fun pair => ⟨a,c,pair,bound,g,i⟩) := by
  obtain ⟨len,width,small,nz,key,slot,enc,first,second,result⟩ := trace
  have ha : a < n := by
    rw [first]
    cases bound <;> exact Nat.mod_lt _ prime_n.pos
  have hc : c < n := by
    rw [second]
    cases bound <;> exact Nat.mod_lt _ prime_n.pos
  have bytes : be 66 (num sk) = sk := by rw [← len,be_num]
  have pub := encode_nonce _ small key enc
  have valid : 0 < num sk ∧ num sk < n ∧ fresh.size = 32 := ⟨Nat.pos_of_ne_zero nz,small,width⟩
  have form : start sp g i (num sk) bound fresh = (do
    guard (a ≠ 0 ∧ c ≠ 0)
    return (⟨a,c,pack (base a) ++ pack (base c),bound,g,i⟩ : Secrets)) := by
    rw [first,second]
    cases bound <;>
      simp only [start,valid,and_self,guard_true,Option.pure_def,slot,Option.bind_eq_bind,
        Option.bind_some,← pub,bytes,nonceScalar] <;> rfl
  rw [form]
  dsimp only at result
  simp only [finite_nonce _ ha,finite_nonce _ hc] at result
  split at result
  · rename_i bad
    rcases bad with h|h <;> simp [h,guard,result]
  rename_i good
  obtain ⟨u,v,left,right,rfl⟩ := result
  have live : a ≠ 0 ∧ c ≠ 0 := not_or.mp good
  unfold guard
  rw [ite_eq_left live,encode_nonce _ ha u left,encode_nonce _ hc v right]
  rfl

-- Use the same nonce scalars for the start and finish traces.
-- Neither their packed pair nor the draft state is an input
-- assumption separate from the successful Start result.
theorem start_finish (sp : Profile) (g : Roster) (i : Nat) (sk fresh m : Bytes)
    (bound : Option Bytes) (a c : Nat) (pair : Bytes) (pairs : List Bytes)
    (r : Round) (w : Nat) (out : Option Bytes)
    (init : startTrace sp g i sk fresh bound a c (some pair))
    (matchesMsg : bound = none ∨ bound = some m)
    (slot : pairs[i]? = some pair) (prepared : Spec.prepare sp g m pairs = some r)
    (weight : g.weights[i]? = some w)
    (trace : finishTrace (num sk) a c r.binding r.challenge w out) :
    attempt sp (start sp g i (num sk) bound fresh) (num sk) m pairs = (none,out) := by
  let t : Secrets := ⟨a,c,pair,bound,g,i⟩
  have ok : start sp g i (num sk) bound fresh = some t := start_exact _ _ _ _ _ _ _ _ _ init
  rw [ok]
  exact attempt_finish sp g i _ bound fresh m t pairs r w ok matchesMsg slot prepared weight out trace

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.start_exact, ``P521.Spec.Triple.start_finish] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
