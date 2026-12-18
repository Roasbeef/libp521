import MuSigAGMLazyReplay

/-!
Read the two private nonce addresses for each seed in the order used by
the supplied tape. With distinct seeds the addresses are all different.
Each miss samples a full answer, but the tape keeps only its first 66 bytes.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec SampleableType Live.RawChallenge
open SchnorrRoute (Raw)
noncomputable section
set_option exponentiation.threshold 2048
set_option maxRecDepth 5000

variable {tail q k : Nat}

private def readDraws (tail : Nat) : (k : Nat) → (Fin k → Bytes) →
    OracleComp (Bytes →ₒ Raw tail) (Fin k → ChallengeDraw)
  | 0, _ => pure Fin.elim0
  | k+1, addr => do
    let v ← (Bytes →ₒ Raw tail).query (addr 0)
    let rest ← readDraws tail k (addr ∘ Fin.succ)
    return Fin.cons (α := fun _ => ChallengeDraw) v.1 rest

private theorem readDraws_fixed (stream : Bytes → Raw tail) (addr : Fin k → Bytes) :
    simulateQ (fixed stream) (readDraws tail k addr) =
      pure (fun i => (stream (addr i)).1) := by
  induction k with
  | zero =>
    rw [readDraws,simulateQ_pure,OracleComp.pure_inj]
    exact Subsingleton.elim _ _
  | succ k ih =>
    simp only [readDraws,simulateQ_bind,simulateQ_spec_query,fixed_query,pure_bind,ih,
      simulateQ_pure,OracleComp.pure_inj]
    exact Fin.cons_self_tail (fun i => (stream (addr i)).1)

local instance (k : Nat) : SampleableType (Fin k → ChallengeDraw) :=
  SampleableType.ofFintype _

private theorem readDraws_law (addr : Fin k → Bytes) (c : Cache tail)
    (distinct : Function.Injective addr) (fresh : ∀ i, c (addr i) = none) :
    (Prod.fst <$> (simulateQ (Bytes →ₒ Raw tail).randomOracle
      (readDraws tail k addr)).run c) =ᵈ Menu.rawWeights k := by
  induction k generalizing c with
  | zero =>
    rw [readDraws,simulateQ_pure,StateT.run_pure,map_pure]
    have eq : (fun _ : Fin 0 → ChallengeDraw => (Fin.elim0 : Fin 0 → ChallengeDraw)) = id :=
      funext fun _ => Subsingleton.elim _ _
    have h := EvalDistEq.map_const (Menu.rawWeights 0) (Fin.elim0 : Fin 0 → ChallengeDraw)
    rw [eq,id_map] at h
    exact h.symm
  | succ k ih =>
    have next (raw : Raw tail) := ih (addr ∘ Fin.succ) (c.cacheQuery (addr 0) raw)
      (distinct.comp (Fin.succ_injective k)) (fun i => by
        rw [Function.comp_apply,QueryCache.cacheQuery_of_ne _ _
          (distinct.ne (Fin.succ_ne_zero i)),fresh])
    have split := evalDistEq_uniformSample_pair_of_bijective
      (f := Fin.cons (n := k) (α := fun _ => ChallengeDraw))
      (Fin.consEquiv (n := k) (fun _ => ChallengeDraw)).bijective
    refine EvalDistEq.trans ?_ split
    rw [readDraws,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,randomOracle.run_eq,fresh]
    simp only [uniformSample_prod_eq_bind,bind_assoc,pure_bind,simulateQ_bind,
      simulateQ_pure,StateT.run_bind,StateT.run_pure,map_bind,map_pure]
    apply EvalDistEq.bind_right
    intro u
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Fin (256^tail)) _)
    apply EvalDistEq.bind_right
    intro v
    have h := (next (u,v)).map (Fin.cons (α := fun _ => ChallengeDraw) u)
    simpa only [map_eq_pure_bind,bind_assoc,pure_bind,Menu.rawWeights] using h

private theorem readDraws_only (addr : Fin k → Bytes) (c : Cache tail)
    {v : (Fin k → ChallengeDraw) × Cache tail}
    (hit : v ∈ support ((simulateQ (Bytes →ₒ Raw tail).randomOracle
      (readDraws tail k addr)).run c)) (x : Bytes) (away : ∀ i, x ≠ addr i) :
    v.2 x = c x := by
  induction k generalizing c with
  | zero =>
    rw [readDraws,simulateQ_pure,StateT.run_pure] at hit
    rw [eq_of_mem_support_pure _ hit]
  | succ k ih =>
    simp only [readDraws,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,StateT.run_bind,
      StateT.run_pure] at hit
    obtain ⟨first,step,rest⟩ := mem_support_bind_peel _ _ hit
    obtain ⟨last,run,done⟩ := mem_support_bind_peel _ _ rest
    have same := ih (addr ∘ Fin.succ) first.2 run (fun i => away i.succ)
    rw [eq_of_mem_support_pure _ done]
    exact same.trans (by rw [QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl step,
      QueryCache.cacheQuery_of_ne _ _ (away 0)])

private def slot (q : Nat) : Fin (q+q) → Fin q × Bool :=
  Fin.append (fun i => (i,false)) (fun i => (i,true))

private theorem slot_injective (q : Nat) : Function.Injective (slot q) := by
  let index := fun p : Fin q × Bool => if p.2 then Fin.natAdd q p.1 else Fin.castAdd q p.1
  suffices Function.LeftInverse index (slot q) from this.injective
  intro i
  refine Fin.addCases (m := q) (n := q) (fun j => ?_) (fun j => ?_) i
  · rw [slot,Fin.append_left]; rfl
  · rw [slot,Fin.append_right]; rfl

def prefetchTape (tail : Nat) (id : String) (d : Forgery.Key) (seeds : Fin q → Seed) :
    OracleComp (Bytes →ₒ Raw tail) (NonceTape.Draws q) :=
  readDraws tail (q+q) fun i => NonceTape.address id d (seeds (slot q i).1) (slot q i).2

/-- Only the private nonce addresses can be present immediately after prefetching. -/
theorem prefetch_only (id : String) (d : Forgery.Key) (seeds : Fin q → Seed)
    {v : NonceTape.Draws q × Cache tail}
    (hit : v ∈ support ((simulateQ (Bytes →ₒ Raw tail).randomOracle
      (prefetchTape tail id d seeds)).run ∅)) (x : Bytes)
    (away : ∀ i b, x ≠ NonceTape.address id d (seeds i) b) : v.2 x = none :=
  readDraws_only _ _ hit x fun i => away (slot q i).1 (slot q i).2

theorem prefetch_law (tail : Nat) (id : String) (d : Forgery.Key) {seeds : Fin q → Seed}
    (distinct : Function.Injective seeds) :
    (Prod.fst <$> (simulateQ (Bytes →ₒ Raw tail).randomOracle
      (prefetchTape tail id d seeds)).run ∅) =ᵈ Menu.rawWeights (q+q) :=
  readDraws_law _ _ ((NonceTape.address_injective id d distinct).comp (slot_injective q))
    (fun _ => rfl)

/-- Even repeated seeds give the draft's actual replies on a fixed stream. -/
theorem prefetch_replies (id : String) (d : Forgery.Key) (seeds : Fin q → Seed)
    (stream : Bytes → Raw tail) {u : NonceTape.Draws q}
    (h : simulateQ (fixed stream) (prefetchTape tail id d seeds) = pure u) :
    NonceTape.Replies (streamProfile id stream) d seeds u := by
  rw [prefetchTape,readDraws_fixed,OracleComp.pure_inj] at h
  subst u
  intro i b
  cases b <;> simp only [streamProfile,slot,Fin.append_left,Fin.append_right,
    Bool.false_eq_true,ite_false,ite_true,SchnorrRoute.scalarPrefix] <;> rfl

end
end P521.Spec.Security.MuSig.AGM.Lazy
