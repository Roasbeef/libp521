import MuSigRaw

/-!
Compile an adaptive byte program to the scalar replay experiment.
The program can see the whole bounded output, including on a
challenge address that the signer already touched.
-/
namespace P521.Spec.Security.MuSig.Live.RawChallenge

open OracleComp OracleSpec SchnorrCurve FiatShamir AggregateFork
open SchnorrRoute (Raw)
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

local instance : UniformAnswerMeasure (Unit →ₒ Scalar) :=
  UniformAnswerMeasure.ofFiniteNonempty _
local instance : SampleableType Scalar := SampleableType.ofFintype _

variable {tail : Nat} {sp : Profile} {pk : Bytes} {α β : Type}

-- Both session games simulate the same table before checking their
-- respective submissions. Keep the cache argument independent of the roster.
namespace ReplayTable

private abbrev coins := QueryImpl.ofLift unifSpec ProbComp +
  uniformSampleImpl (spec := (Unit →ₒ Scalar))

def play (p : OracleComp World α) (t : Table) : ProbComp (α × Table) :=
  simulateQ coins ((simulateQ handler p).run t)

theorem play_bind (p : OracleComp World α) (k : α → OracleComp World β)
    (t : Table) :
    play (p >>= k) t = (play p t >>= fun z => play (k z.1) z.2) := by
  simp only [play,simulateQ_bind,StateT.run_bind]

theorem play_pure (x : α) (t : Table) :
    play (pure x) t = pure (x,t) := by
  simp [play]

theorem play_lift (p : ProbComp α) (t : Table) :
    play (liftComp p World) t = (fun a => (a,t)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [play_pure]
  | query_bind i k ih =>
    rw [liftComp_bind,liftComp_query,play_bind,map_bind]
    have step : play (liftM (World.query (.inl i))) t =
        (fun a => (a,t)) <$> (liftM (unifSpec.query i) : ProbComp _) := by
      simp [play,handler,coins,Fork.wrappedUniformQuery]
    erw [step,bind_map_left]
    exact bind_congr fun x => ih x

theorem play_hit (h : Cell) (t : Table) (e : Scalar) (hit : t.1 (tag h) = some e) :
    play (liftM (World.query (.inr (tag h)))) t = pure (e,t) := by
  rcases t with ⟨cache,log⟩
  simp only [play,simulateQ_spec_query,handler,QueryImpl.add_apply_inr,
    Fork.roImpl_run_some Bytes _ cache log _ hit,simulateQ_pure]

theorem play_miss (h : Cell) (t : Table) (miss : t.1 (tag h) = none) :
    play (liftM (World.query (.inr (tag h)))) t =
      (fun e => (e,(t.1.cacheQuery (tag h) e,t.2 ++ [tag h]))) <$> ($ᵗ Scalar) := by
  rcases t with ⟨cache,log⟩
  simp only [play,simulateQ_spec_query,handler,QueryImpl.add_apply_inr,
    Fork.roImpl_run_none Bytes _ cache log miss,simulateQ_map,
    Fork.wrappedChallengeQuery,coins,uniformSampleImpl_apply,bind_pure_comp]

end ReplayTable

open ReplayTable

abbrev byteHandler (id : String) (tail : Nat) :=
  unifFwdImpl (Bytes →ₒ Raw tail) +
    (SchnorrRoute.liftRawImpl tail (onCell id)).withCaching

/-- Interpret a scalar request by reading the 66-byte prefix from
    the same store as the player's probes. -/
def ask (id : String) (tail : Nat) (h : Cell) : OracleComp (Source tail) Scalar :=
  (fun v : Raw tail => reducedChallenge v.1) <$>
    (liftM ((Source tail).query (.inr (address id h))) : OracleComp (Source tail) _)

def verifyBytes (id : String) (tail : Nat) :
    Option (Candidate sp pk) → OracleComp (Source tail) Bool
  | none => pure false
  | some c => do
    let e ← ask id tail (c.message,c.key,c.nonce)
    return rSigma.verify (lift (some c.key)) (some c.nonce) e c.s

theorem ReplayTable.step (id : String) (i : (Source tail).Domain)
    (s : Store tail) (t : Table) (ok : Aligned id s t)
    (f : (Source tail).Range i → Store tail → Table → ProbComp β)
    (g : (Source tail).Range i → Store tail → ProbComp β)
    (next : ∀ v s' t', Aligned id s' t' → f v s' t' =ᵈ g v s') :
    (ReplayTable.play ((adapter id tail i).run s) t >>= fun z => f z.1.1 z.1.2 z.2) =ᵈ
      ((byteHandler id tail i).run s >>= fun z => g z.1 z.2) := by
  cases i with
  | inl i =>
    have eq : ReplayTable.play (liftM (World.query (.inl i))) t =
        (fun a => (a,t)) <$> (liftM (unifSpec.query i) : ProbComp _) := by
      simp [ReplayTable.play,handler,coins,Fork.wrappedUniformQuery]
    simp only [adapter,QueryImpl.mk_apply,StateT.run,play_bind,play_pure,eq,bind_map_left,
      bind_assoc,pure_bind,byteHandler,QueryImpl.add_apply_inl]
    exact EvalDistEq.bind_right _ fun u => next u s t ok
  | inr x =>
    rw [byteHandler,QueryImpl.add_apply_inr]
    conv_lhs => simp only [adapter,QueryImpl.mk_apply,StateT.run]
    cases hs : s x with
    | some v =>
      erw [QueryImpl.withCaching_run_some _ hs,play_pure,pure_bind,pure_bind]
      exact next v s t ok
    | none =>
      erw [QueryImpl.withCaching_run_none _ hs,map_eq_bind_pure_comp,play_bind,bind_assoc]
      simp only [Function.comp_apply,play_pure,pure_bind]
      cases h : route id x with
      | none =>
        simp only [fill,h,play_lift,bind_map_left,SchnorrRoute.liftRawImpl,
          QueryImpl.mk_apply,onCell,Option.isSome_none,Bool.false_eq_true,ite_false]
        exact EvalDistEq.bind_right _ fun v => next v _ _ (ok.other h v)
      | some cell =>
        obtain rfl := (route_sound h).symm
        have miss := ok cell
        rw [hs] at miss
        simp only [fill,h,play_bind,play_miss cell t miss,play_lift,bind_map_left,bind_assoc,
          SchnorrRoute.liftRawImpl,QueryImpl.mk_apply,onCell,Option.isSome_some,ite_true,
          SchnorrAdapter.liftRaw_factored]
        apply EvalDistEq.bind_right
        intro e
        apply OracleComp.EvalDistEq.bind_congr_of_support
        intro v hv
        exact next v _ _ (ok.put cell e v (SchnorrAdapter.liftWithTail_support tail e v hv))

private theorem final_read (id : String) (c : Option (Candidate sp pk))
    (s : Store tail) (t : Table) (ok : Aligned id s t) :
    Prod.fst <$> ReplayTable.play (check c) t =ᵈ
      Prod.fst <$> (simulateQ (byteHandler id tail) (verifyBytes id tail c)).run s := by
  cases c with
  | none => simp [check,verifyBytes,play_pure]
  | some c =>
    let h : Cell := (c.message,c.key,c.nonce)
    have eq := ok h
    rw [check,play_bind,verifyBytes,simulateQ_bind,StateT.run_bind,ask,simulateQ_map,
      StateT.run_map,bind_map_left,simulateQ_spec_query,byteHandler,QueryImpl.add_apply_inr]
    cases hs : s (address id h) with
    | some v =>
      rw [hs] at eq
      erw [play_hit h t _ eq,QueryImpl.withCaching_run_some _ hs]
      simp [play_pure]
    | none =>
      rw [hs] at eq
      erw [play_miss h t eq,QueryImpl.withCaching_run_none _ hs]
      simp only [map_bind,bind_map_left,play_pure,map_pure,simulateQ_pure,StateT.run_pure,
        bind_assoc,SchnorrRoute.liftRawImpl,QueryImpl.mk_apply,onCell,
        route_address,Option.isSome_some,ite_true,SchnorrAdapter.liftRaw_factored]
      apply EvalDistEq.bind_right
      intro e
      symm
      refine (OracleComp.EvalDistEq.bind_congr_of_support _
        (g := fun _ => pure (rSigma.verify (lift (some c.key)) (some c.nonce) e c.s)) ?_).trans
        (OracleComp.EvalDistEq.bind_const _ _)
      intro v hv
      rw [SchnorrAdapter.liftWithTail_support tail e v hv]

abbrev ByteProgram (tail : Nat) (sp : Profile) (pk : Bytes) :=
  OracleComp (Source tail) (Option (Candidate sp pk))

private theorem joint (id : String) (p : ByteProgram tail sp pk)
    (s : Store tail) (t : Table) (ok : Aligned id s t) :
    (ReplayTable.play ((simulateQ (adapter id tail) p).run s) t >>=
      fun z => Prod.fst <$> ReplayTable.play (check z.1.1) z.2) =ᵈ
    ((simulateQ (byteHandler id tail) p).run s >>=
      fun z => Prod.fst <$> (simulateQ (byteHandler id tail) (verifyBytes id tail z.1)).run z.2) := by
  induction p using OracleComp.inductionOn generalizing s t with
  | pure x =>
    simp only [simulateQ_pure,StateT.run_pure,play_pure,pure_bind]
    exact final_read id x s t ok
  | query_bind i k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,play_bind,bind_assoc]
    exact ReplayTable.step id i s t ok _ _ (fun v s' t' law => ih v s' t' law)

def compile (id : String) (p : ByteProgram tail sp pk) : Program sp pk :=
  Prod.fst <$> (simulateQ (adapter id tail) p).run ∅

theorem compiled_check (id : String) (p : ByteProgram tail sp pk) :
    (fun x => x.verified) <$> main (wrap (compile id p)) =ᵈ
      Prod.fst <$> (simulateQ (byteHandler id tail) (p >>= verifyBytes id tail)).run ∅ := by
  rw [← check_managed]
  refine (Fork.simulateQ_uniformImpl_evalDistEq _).symm.trans ?_
  rw [simulateQ_map]
  change Prod.fst <$> ReplayTable.play (compile id p >>= check) (∅,[]) =ᵈ _
  rw [compile,bind_map_left,play_bind,map_bind,simulateQ_bind,StateT.run_bind,map_bind]
  exact joint id p ∅ (∅,[]) (fun _ => rfl)

def game (id : String) (p : ByteProgram tail sp pk) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (Bytes →ₒ Raw tail).romImpl (p >>= verifyBytes id tail)).run ∅

theorem byte_gap (id : String) (p : ByteProgram tail sp pk) (q : Nat)
    (cost : p.IsQueryBoundP (charge id tail) q) :
    Pr{let b ← game id p}[b = true] ≤
      Pr{let x ← main (wrap (compile id p))}[x.verified = true] + ↑(q+1) * drawEpsilon := by
  have bound : (p >>= verifyBytes id tail).IsQueryBoundP (charge id tail) (q+1) := by
    apply isQueryBoundP_bind cost
    rintro (_ | c) _ <;> simp [verifyBytes,ask,charge,SchnorrRoute.chargeRaw]
  let : MeasurableSpace (Bool × Store tail) := ⊤
  have gap := SchnorrRoute.liftRaw_run tail (onCell id) _ bound
  have eq := (compiled_check id p).prEvent_eq (· = true)
  simp only [prEvent_map] at eq
  rw [game,prEvent_map,eq]
  exact (prEvent_le_prEvent_add_measureETVDist _
    ((simulateQ (byteHandler id tail) (p >>= verifyBytes id tail)).run ∅)
    (fun z => z.1 = true) Measurable.of_discrete).trans (add_le_add le_rfl gap)

theorem byte_bound (id : String) (p : ByteProgram tail sp pk) (q : Nat)
    (cost : p.IsQueryBoundP (charge id tail) q) :
    let ε := Pr{let b ← game id p}[b = true] - ↑(q+1) * drawEpsilon
    ε * (ε / (q + 1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let out ← replay (wrap (compile id p)) q}[success out ∧
        ∃ x y, out = some (x,y) ∧
          AggregateFork.represents (compile id p) x ∧ AggregateFork.represents (compile id p) y] := by
  intro ε
  have le : ε ≤ Pr{let x ← main (wrap (compile id p))}[x.verified = true] :=
    tsub_le_iff_right.mpr (byte_gap id p q cost)
  have budget : nmaHashQueryBound Bytes (compile id p) q := by
    rw [compile,nmaHashQueryBound,isQueryBoundP_map_iff]
    exact adapter_cost id p q cost ∅
  exact (mul_le_mul' le (tsub_le_tsub_right (ENNReal.div_le_div_right le _) _)).trans
    (candidate_bound _ q budget)

end
end P521.Spec.Security.MuSig.Live.RawChallenge
