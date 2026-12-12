import SessionModel
import SessionRound

namespace P521.Spec.Triple

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

-- Starting and binding the local nonce may be separate calls. The
-- draft must reproduce the public pair, consume the signer state,
-- and return the share that occurs in the verified signature.
theorem session_exact (sp : Profile) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (m pair localBytes : Bytes) (pairs shares : List Bytes)
    (signature : Bytes)
    (trace : sessionTrace sp g i sk fresh bound m pair localBytes pairs shares signature) :
    roster sp g.keys = some g ∧
    (∃ t, start sp g i (num sk) bound fresh = some t ∧ t.pair = pair ∧
      attempt sp (some t) (num sk) m pairs = (none,some localBytes)) ∧
    pairs[i]? = some pair ∧ shares[i]? = some localBytes ∧
    combine sp g m pairs shares = some signature ∧ verify sp g.pk m signature = true := by
  obtain ⟨size,distinct,unique,digest,xs,rx,b,e,odd,total,s,a,c,
    inputs,checked,weights,idx,init,msg,slot,finish,wire⟩ := trace
  have same : roundGroup sp g.keys xs g.pk = g := by
    rw [roundGroup,← weights,keyDigest,← digest]
  have startOk := start_exact _ _ _ _ _ _ _ _ _ init
  rw [← same] at init
  obtain ⟨made,localResult,stored,combined⟩ :=
    local_slot_result sp g.pk m rx xs g.keys pairs shares b e odd total size distinct
      unique inputs checked i s idx sk fresh bound a c pair msg slot (some localBytes) finish
      (init := init)
  rw [same] at made localResult
  rw [startOk] at localResult
  rw [made,Option.bind_some,← wire] at combined
  refine ⟨made,⟨_,startOk,rfl,localResult⟩,slot,stored.symm,combined,?_⟩
  have pk := checked.2.1
  have width : g.pk.size = 66 := by rw [pk]; simp [be]
  have nonce : rx.size = 66 := by
    obtain ⟨_,_,_,_,_,_,coord,_⟩ := checked.2.2.1
    rw [coord]
    simp [be]
  rw [wire]
  exact (verify_iff sp g.pk m rx _ width nonce (by simp [be])).mpr
    (checked_round_accepted sp g.pk m rx xs b e odd total checked)

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  let name := ``P521.Spec.Triple.session_exact
  let deps ← liftCoreM (collectAxioms name)
  let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{name} uses unexpected axioms {extra}"
