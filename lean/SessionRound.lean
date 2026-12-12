import DraftStart
import DraftInputs
import Batch

namespace P521.Spec.Triple

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

-- Two canonical responses to the same partial equation coincide,
-- including when the response is zero.
theorem unique_share (s : RawSigner) (parity b e odd z : Nat)
    (ready : s.ready parity b e odd) (bound : b < n) (small : z < n)
    (ok : shareCheck s.key s.first s.second z b e s.weight odd) : z = s.z := by
  obtain ⟨key,u,v,_,_,sz,test⟩ := ready
  have hk := (parsed_finite _ key).1
  have hu := (parsed_finite _ u).1
  have hv := (parsed_finite _ v).1
  have x := (share_check_correct _ _ _ _ _ _ _ _ hk hu hv small bound).mp ok
  have y := (share_check_correct _ _ _ _ _ _ _ _ hk hu hv sz bound).mp test
  apply Batch.unique_weight generator (-(s.z • generator)) (by intro h; cases h) small sz
  · rw [x,y,add_neg_cancel]
  · exact add_neg_cancel _

private theorem submitted (sp : Profile) (t : Secrets) (d : Nat) (m : Bytes)
    (pairs : List Bytes) (r : Round) (out : Bytes)
    (prep : Spec.prepare sp t.group m pairs = some r)
    (done : attempt sp (some t) d m pairs = (none,some out)) :
    checkShare t.group r t.position out = some (num out) := by
  have response := congrArg Prod.snd done
  change share sp t d m pairs = some out at response
  unfold share at response
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp response
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨round,eq,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨z,accepted,result⟩ := Option.bind_eq_some_iff.mp rest
  have rr := Option.some.inj (eq.symm.trans prep)
  subst round
  rw [← Option.some.inj result]
  exact accepted.trans (congrArg some (checkShare_value _ _ _ _ _ accepted).2.2)

def roundGroup (sp : Profile) (keys : List Bytes) (xs : List RawSigner) (pk : Bytes) : Roster :=
  ⟨keys,xs.map RawSigner.weight,keyDigest sp keys,pk⟩

-- The local signer occupies a known slot in the accepted round.
-- Recover the roster and nonce calculation before comparing its
-- callback output with the share in the final input slice.
theorem local_slot_result (sp : Profile) (pk m rx : Bytes) (xs : List RawSigner)
    (keys pairs shares : List Bytes) (b e odd total : Nat)
    (size : 2 ≤ keys.length) (distinct : keys.eraseDups = keys)
    (unique : pairs.eraseDups = pairs)
    (inputs : roundInputs sp keys pairs shares xs)
    (checked : checkedRound sp pk m rx xs b e odd total)
    (i : Nat) (s : RawSigner) (atSigner : xs[i]? = some s)
    (sk fresh : Bytes) (bound : Option Bytes) (a c : Nat) (pair : Bytes)
    (init : startTrace sp (roundGroup sp keys xs pk) i sk fresh bound a c (some pair))
    (matchesMsg : bound = none ∨ bound = some m)
    (slot : pairs[i]? = some pair) (out : Option Bytes)
    (trace : finishTrace (num sk) a c b e s.weight odd out) :
    roster sp keys = some (roundGroup sp keys xs pk) ∧
    attempt sp (start sp (roundGroup sp keys xs pk) i (num sk) bound fresh) (num sk) m pairs =
      (none,out) ∧ out = shares[i]? ∧
    (roster sp keys).bind (fun g => combine sp g m pairs shares) =
      some (rx ++ be 66 total) := by
  have final := original_combination sp pk m rx xs keys pairs shares b e odd total
    size distinct unique inputs checked
  have count := inputs.1
  obtain ⟨ks,ps,zs,coeff,nz⟩ := recover_inputs sp keys pairs shares xs inputs
  rw [count] at size
  subst keys pairs shares
  let g := roundGroup sp (keyBytes xs) xs pk
  have ready := checked.2.2.2.1
  have points : ∀ x ∈ xs, parsed x.first ∧ parsed x.second :=
    fun x hx => ⟨(ready x hx).2.1,(ready x hx).2.2.1⟩
  obtain ⟨r,prep,atPairs,binding,challenge,sign,_⟩ :=
    prepare_round sp g m rx xs b e odd count.symm unique points checked.2.2.1
  have atWeight : g.weights[i]? = some s.weight := by
    simp [g,roundGroup,atSigner]
  have callback := trace
  rw [← binding,← challenge,← sign] at callback
  have done := start_finish sp g i sk fresh m bound a c pair _ r _ out init matchesMsg
    slot prep atWeight callback
  refine ⟨roster_round sp pk m rx xs b e odd total size distinct coeff nz checked,done,?_,final⟩
  let t : Secrets := ⟨a,c,pair,bound,g,i⟩
  have ok : start sp g i (num sk) bound fresh = some t := start_exact _ _ _ _ _ _ _ _ _ init
  rw [ok] at done
  have generated := attempt_exact sp g i _ bound fresh m t _ r _ ok matchesMsg slot prep atWeight
  -- The local check must succeed before uniqueness can identify its bytes.
  have bytes := congrArg Prod.snd (done.symm.trans generated)
  dsimp only at bytes
  obtain ⟨bs,output⟩ : ∃ bs, out = some bs := ⟨_,bytes⟩
  rw [output] at done ⊢
  have valid := submitted _ _ _ _ _ _ _ prep done
  have hs := ready s (List.mem_of_getElem? atSigner)
  obtain ⟨tag,body,wire,len,parse⟩ := reencode _ hs.1
  have atKey : g.keys[i]? = some (#[tag] ++ body) := by
    simp only [g,roundGroup,keyBytes,List.getElem?_map,atSigner,Option.map_some,wire]
  have atPair : r.pairs[i]? = some (pairPoints s) := by
    rw [atPairs,List.getElem?_map,atSigner]; rfl
  have hb : b < n := by
    obtain ⟨_,_,_,_,hashEq,_⟩ := checked.2.2.1
    rw [hashEq]
    exact Nat.mod_lt _ prime_n.pos
  obtain ⟨width,small,pass⟩ := (checkShare_exact g r i bs s.key s.first s.second
    s.weight tag body atKey len parse atWeight atPair (parsed_finite _ hs.2.1).1
    (parsed_finite _ hs.2.2.1).1 (binding.symm ▸ hb)).mp valid
  rw [binding,challenge,sign] at pass
  have equal := unique_share _ _ _ _ _ _ hs hb small pass
  rw [List.getElem?_map,atSigner,Option.map_some,responseBytes,← equal,← width,be_num]

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.unique_share, ``P521.Spec.Triple.local_slot_result] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
