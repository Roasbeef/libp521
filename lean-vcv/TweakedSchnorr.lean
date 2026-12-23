import ShortChallenge
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
One public key, adaptively chosen additive tweaks and a single shared
challenge oracle. The native signer uses the tweaked secret. The
reduction can only ask for signatures under the original public key.
-/
namespace P521.Spec.Tweaked

open OracleComp OracleSpec SchnorrCurve SchnorrCurve.Short256 DiffieHellman
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

local instance : Fintype Point := Fintype.ofFinite _
local instance : DecidableEq Point := Classical.decEq _
local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance : SampleableType Point := SampleableType.ofFintype _

abbrev Message := Point × Bytes
abbrev Commitment := Option PackedPoint
abbrev Sig := Commitment × Scalar
abbrev Hash := (Message × Commitment) →ₒ E
abbrev Ambient := unifSpec + Hash
abbrev Base := Ambient + (Message →ₒ Sig)
abbrev scheme := FiatShamir.inROM proto keyGen Message

/-- The public key suffices to check the domain of a signing request. -/
abbrev Request (P : Point) := {t : Scalar // P + t • generator ≠ 0} × Bytes
abbrev Reply := Option (PackedPoint × Scalar)
abbrev Output (P : Point) := Request P × PackedPoint × Scalar
abbrev World (P : Point) := Ambient + (Request P →ₒ Reply)
abbrev Adversary := (P : Point) → OracleComp (World P) (Output P)

def address {P : Point} (a : Request P) : Message :=
  (P + a.1.val • generator, a.2)

theorem address_injective (P : Point) : Function.Injective (@address P) := by
  rintro ⟨t,m⟩ ⟨u,w⟩ h
  have he := Prod.mk.inj h
  exact Prod.ext (Subtype.ext (generator_bijective.1 (add_left_cancel he.1))) he.2

def challengeAt (m : Message) (r : Commitment) : OracleComp Ambient E :=
  query (spec := Ambient) (.inr (m,r))

/-- In the ideal game each signing call draws a fresh scalar. The
   challenge is a shared oracle indexed by the final key, message and
   commitment, including a separate symbol for the identity. -/
def sign (secret : Scalar) (m : Message) : OracleComp Ambient Sig := do
  let k ← liftM ($ᵗ Scalar : ProbComp Scalar)
  let r := SchnorrCurve.encode (k • generator)
  let e ← challengeAt m r
  return (r,k + embed e * secret)

/-- An identity commitment is a signing failure. No response scalar
    is released. Freshness counts requests, including this case. -/
def reply (sig : Sig) : Reply := sig.1.map fun r => (r,sig.2)

def recordSign (d : Scalar) (m : Message) : OracleComp Ambient (Reply × List Message) := do
  let sig ← sign d m
  return (reply sig,[m])

/-- The log contains the key and message of each signing call. Public
hash queries never mark a key and message as signed. Passing the signing
operation as an argument lets us prove the logging rule without reducing
the sampler over the entire P-521 scalar field. -/
def nativeWith (P : Point) (d : Scalar)
    (record : Scalar → Message → OracleComp Ambient (Reply × List Message)) :
    QueryImpl (World P) (WriterT (List Message) (OracleComp Ambient)) where
  toFun
  | .inl q => WriterT.mk do
      let x ← query (spec := Ambient) q
      return (x,[])
  | .inr a => WriterT.mk (record (d + a.1.val) (address a))

abbrev native (P : Point) (d : Scalar) := nativeWith P d recordSign

def trial (d : Scalar) (A : Adversary) : OracleComp Ambient Bool := do
  let ((a,r,s),seen) ← (simulateQ (native (d • generator) d) (A (d • generator))).run
  let m := address a
  let e ← challengeAt m (some r)
  return !decide (m ∈ seen) && proto.verify m.1 (some r) e s

def advantage (A : Adversary) : ℝ≥0∞ :=
  Pr{let win ← (($ᵗ Scalar) >>= fun d =>
    (simulateQ Hash.romImpl (trial d A)).run' ∅)}[win = true]

/-- Reuse the *same* hash address as the signer. The wrapper has no
secret key. It asks once more for the challenge used by the signer. -/
def adapt (P : Point) : QueryImpl (World P) (OracleComp Base) where
  toFun
  | .inl q => query (spec := Base) (.inl q)
  | .inr a => do
      let (r,z) ← query (spec := Base) (.inr (address a))
      let e ← query (spec := Base) (.inl (.inr (address a,r)))
      return reply (r,z + embed e * a.1.val)

def submit {P : Point} (out : Output P) : OracleComp Base (Message × Sig) := do
  let (a,r,s) := out
  let e ← query (spec := Base) (.inl (.inr (address a,some r)))
  return (address a,some r,s - embed e * a.1.val)

def reduce (A : Adversary) : SignatureAlg.UnforgeableAdversary scheme where
  main P := simulateQ (adapt P) (A P) >>= submit

theorem verify_shift {P : Point} (a : Request P) (r : Commitment) (s : Scalar) (e : E) :
    proto.verify P r e (s - embed e * a.1.val) =
      proto.verify (address a).1 r e s := by
  change decide ((s - embed e * a.1.val) • generator = codec.lift r + embed e • P) =
    decide (s • generator = codec.lift r + embed e • (P + a.1.val • generator))
  rw [decide_eq_decide,sub_smul,sub_eq_iff_eq_add,mul_smul,smul_add,add_assoc]

/-! ## Accounting for the wrapper's extra queries -/

theorem budget (A : Adversary) (qS qH : ℕ)
    (hs : ∀ P, (A P).IsQueryBoundP (· matches .inr _) qS)
    (hh : ∀ P, (A P).IsQueryBoundP (· matches .inl (.inr _)) qH) (P : Point) :
    FiatShamir.signHashQueryBound (M := Message) (Commit := Commitment)
      (Chal := E) (S' := Sig) ((reduce A).main P) qS (qH + qS + 1) := by
  have both {α : Type} (x : OracleComp (World P) α) {s h : ℕ}
      (bs : x.IsQueryBoundP (· matches .inr _) s)
      (bh : x.IsQueryBoundP (· matches .inl (.inr _)) h) :
      FiatShamir.signHashQueryBound (M := Message) (Commit := Commitment)
        (Chal := E) (S' := Sig) (simulateQ (adapt P) x) s (h + s) := by
    induction x using OracleComp.inductionOn generalizing s h with
    | pure => simp [FiatShamir.signHashQueryBound]
    | query_bind t f ih =>
      rw [isQueryBoundP_query_bind_iff] at bs bh
      rw [simulateQ_bind,simulateQ_spec_query]
      rcases t with ((i|hr)|a)
      · simpa [adapt,FiatShamir.signHashQueryBound,isQueryBoundP_query_bind_iff,
          forall_and] using fun u => ih u (bs.2 u) (bh.2 u)
      · cases h with
        | zero => simp at bh
        | succ h =>
          simpa [adapt,FiatShamir.signHashQueryBound,isQueryBoundP_query_bind_iff,
            Nat.succ_add,forall_and] using fun u => ih u (bs.2 u) (bh.2 u)
      · cases s with
        | zero => simp at bs
        | succ s =>
          simp only [FiatShamir.signHashQueryBound,adapt,QueryImpl.mk_apply,HasQuery.query,
            bind_assoc,isQueryBoundP_query_bind_iff]
          constructor <;> simp <;> intros <;> first
            | exact (ih _ (bs.2 _) (bh.2 _)).1
            | exact (ih _ (bs.2 _) (bh.2 _)).2
  have b := both (A P) (hs P) (hh P)
  exact ⟨isQueryBoundP_bind_le b.1 (m := 0) (fun _ _ => by simp [submit]) (by omega),
    isQueryBoundP_bind_le b.2 (m := 1) (fun _ _ => by simp [submit]) (by omega)⟩

/-! ## Coupling the two signing oracles -/


def logged (d : Scalar) {α : Type} (p : OracleComp Base α) :
    OracleComp Ambient (α × List Message) := do
  let (x,l) ← scheme.runWithSigningOracle (d • generator) d p
  return (x,l.map fun entry => entry.1)

theorem logged_bind (d : Scalar) {α β : Type} (p : OracleComp Base α)
    (k : α → OracleComp Base β) :
    logged d (p >>= k) = (do
      let (a,l) ← logged d p
      let (b,r) ← logged d (k a)
      return (b,l ++ r)) := by
  simp only [logged,SignatureAlg.runWithSigningOracle_def,simulateQ_bind,
    WriterT.run_bind',map_eq_bind_pure_comp,bind_assoc,pure_bind,Prod.map,id_eq,List.map_append,
    Function.comp_apply]

theorem logged_pure (d : Scalar) {α : Type} (x : α) :
    logged d (pure x) = pure (x,[]) := by
  simp [logged,SignatureAlg.runWithSigningOracle_def]

theorem logged_left (d : Scalar) (q : Ambient.Domain) :
    logged d (liftM (Base.query (.inl q))) =
      (do let a ← liftM (Ambient.query q); return (a,[])) := by
  simp [logged,SignatureAlg.runWithSigningOracle_def,QueryImpl.passthrough_add]

theorem logged_sign (d : Scalar) (m : Message) :
    logged d (liftM (Base.query (.inr m))) =
      (do let sig ← sign d m; return (sig,[m])) := by
  have core : scheme.sign (d • generator) d m = sign d m := by
    simp only [FiatShamir,P521.Short.sigma,sign,liftM_bind,liftM_pure,bind_assoc,pure_bind,codec]
    rfl
  simp only [logged,SignatureAlg.runWithSigningOracle_def,simulateQ_spec_query,
    QueryImpl.passthrough_add,QueryImpl.add_apply_inr,SignatureAlg.signingOracle,
    QueryImpl.run_withLogging_apply,core,bind_assoc,pure_bind,List.map_cons,List.map_nil]

/-- Reading the same challenge twice preserves the cache even on an
initial miss. The second read returns the first challenge exactly. -/
theorem reread {α : Type} (t : Hash.Domain) (c : Hash.QueryCache)
    (f : E × Hash.QueryCache → E × Hash.QueryCache → ProbComp α) :
    (do let a ← (Hash.randomOracle t).run c
        let b ← (Hash.randomOracle t).run a.2
        f a b) =
    (do let a ← (Hash.randomOracle t).run c
        f a a) := by
  cases h : c t <;> simp [h,QueryCache.cacheQuery_self]

def adjustedSign (d t : Scalar) (m : Message) : OracleComp Ambient (Reply × List Message) := do
  let sig ← sign d m
  let e ← challengeAt m sig.1
  return (reply (sig.1, sig.2 + embed e * t),[m])

theorem logged_adapt (P : Point) (d : Scalar) (a : Request P) :
    logged d (adapt P (.inr a)) = adjustedSign d a.1.val (address a) := by
  simp only [adapt,QueryImpl.mk_apply,HasQuery.query,logged_bind,logged_sign,
    logged_left,logged_pure,adjustedSign,challengeAt,bind_assoc,pure_bind,List.append_nil]
  rfl

theorem same_sign (d t : Scalar) (m : Message) (c : Hash.QueryCache) :
    (simulateQ Hash.romImpl (adjustedSign d t m)).run c =
    (simulateQ Hash.romImpl (recordSign (d+t) m)).run c := by
  simp only [adjustedSign,recordSign,sign,challengeAt,HasQuery.query,bind_assoc,pure_bind,
    simulateQ_bind,simulateQ_pure,simulateQ_spec_query,StateT.run_bind,
    StateT.run_pure,OracleSpec.romImpl,QueryImpl.add_apply_inr]
  apply bind_congr
  intro z
  let r := SchnorrCurve.encode (z.1 • generator)
  refine (reread (m,r) z.2 (fun x y =>
    pure ((reply (r,z.1 + embed x.1 * d + embed y.1 * t),[m]),y.2))).trans ?_
  simp only [mul_add,add_assoc,r]

private theorem pass_step (P : Point) (d : Scalar) (q : Ambient.Domain) :
    logged d (adapt P (.inl q)) = (native P d (.inl q)).run := by
  simp only [adapt,native,nativeWith,QueryImpl.mk_apply,WriterT.run_mk,HasQuery.query]
  exact logged_left d q

private theorem native_sign (P : Point) (d : Scalar) (a : Request P)
    (record : Scalar → Message → OracleComp Ambient (Reply × List Message)) :
    (nativeWith P d record (.inr a)).run = record (d + a.1.val) (address a) := by
  rfl

private theorem sign_step (P : Point) (d : Scalar) (a : Request P) (c : Hash.QueryCache) :
    (simulateQ Hash.romImpl (logged d (adapt P (.inr a)))).run c =
      (simulateQ Hash.romImpl (native P d (.inr a)).run).run c := by
  rw [native,native_sign,logged_adapt]
  exact same_sign d a.1.val (address a) c

theorem step (P : Point) (d : Scalar) (t : (World P).Domain) (c : Hash.QueryCache) :
    (simulateQ Hash.romImpl (logged d (adapt P t))).run c =
      (simulateQ Hash.romImpl ((native P d t).run)).run c := by
  cases t with
  | inl q => rw [pass_step]
  | inr a => exact sign_step P d a c

/-- For any adaptive caller and any initial cache, the replies agree.
    We also preserve the signing log and the entire final cache. -/
theorem responses (P : Point) (d : Scalar) {α : Type} (x : OracleComp (World P) α)
    (c : Hash.QueryCache) :
    (simulateQ Hash.romImpl (logged d (simulateQ (adapt P) x))).run c =
      (simulateQ Hash.romImpl ((simulateQ (native P d) x).run)).run c := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure x => simp [logged_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,logged_bind,WriterT.run_bind',
      simulateQ_map,StateT.run_map,StateT.run_bind,simulateQ_pure,StateT.run_pure,step]
    apply bind_congr
    intro z
    rw [ih,bind_pure_comp]
    rfl

theorem finish (d : Scalar) (out : Output (d • generator))
    (seen : List Message) (c : Hash.QueryCache) :
    (simulateQ Hash.romImpl (do
      let ((m,sig),extra) ← logged d (submit out)
      let ok ← scheme.verify (d • generator) m sig
      return !decide (m ∈ seen ++ extra) && ok)).run c =
    (simulateQ Hash.romImpl (do
      let m := address out.1
      let e ← challengeAt m (some out.2.1)
      return !decide (m ∈ seen) && proto.verify m.1 (some out.2.1) e out.2.2)).run c := by
  have check (m : Message) (sig : Sig) :
      scheme.verify (d • generator) m sig = (do
        let e ← challengeAt m sig.1
        return proto.verify (d • generator) sig.1 e sig.2) := rfl
  simp only [submit,HasQuery.query,logged_bind,logged_left,logged_pure,check,
    challengeAt,bind_assoc,pure_bind,List.append_nil,simulateQ_bind,simulateQ_pure,
    simulateQ_spec_query,StateT.run_bind,StateT.run_pure,OracleSpec.romImpl,QueryImpl.add_apply_inr]
  refine (reread (address out.1,(some out.2.1)) c (fun x y =>
    pure ((!decide (address out.1 ∈ seen) && proto.verify (d • generator)
      (some out.2.1) y.1 (out.2.2 - embed x.1 * out.1.1.val)),y.2))).trans ?_
  simp only [verify_shift]

def baseTrial (d : Scalar) (A : Adversary) : OracleComp Ambient Bool := do
  let ((m,sig),seen) ← logged d ((reduce A).main (d • generator))
  let ok ← scheme.verify (d • generator) m sig
  return !decide (m ∈ seen) && ok

theorem trial_eq (d : Scalar) (A : Adversary) (c : Hash.QueryCache) :
    (simulateQ Hash.romImpl (baseTrial d A)).run c =
      (simulateQ Hash.romImpl (trial d A)).run c := by
  unfold baseTrial reduce trial
  simp only [logged_bind,bind_assoc,pure_bind,simulateQ_bind,StateT.run_bind,responses]
  apply bind_congr
  intro z
  simpa only [simulateQ_bind,StateT.run_bind] using finish d z.1.1 z.1.2 z.2

private def present (m : Message) (seen : List Message) := decide (m ∈ seen)

open scoped Classical in
theorem advantage_eq (A : Adversary) :
    SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := Commitment) (Chal := E) Message) (reduce A) =
    advantage A := by
  rw [SignatureAlg.unforgeableAdvantage,FiatShamir.runtime_eq_runtimeWithCache_empty,
    FiatShamir.runtimeWithCache_evalDist,← prEvent_eq_evalDist_singleton]
  have key : scheme.keygen = liftM keyGen.gen := rfl
  rw [SignatureAlg.unforgeableExperiment,key,simulateQ_bind,OracleSpec.romImpl,roSim.run'_liftM_bind]
  have eq (d : Scalar) : (simulateQ Hash.romImpl (trial d A)).run' ∅ =
      (simulateQ Hash.romImpl (baseTrial d A)).run' ∅ := by
    rw [StateT.run'_eq,StateT.run'_eq,trial_eq]
  unfold advantage
  simp only [eq,keyGen,dlogGenerable,baseTrial,logged,bind_assoc,pure_bind,
    QueryLog.wasQueried_eq_decide_mem_map_fst,OracleSpec.romImpl]
  have meq : (fun a b : Message => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq Message) := Subsingleton.elim _ _
  have oeq : (fun a b : Commitment => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq Commitment) := Subsingleton.elim _ _
  rw [meq,oeq]
  have canonical (m : Message) (seen : List Message) (inst : Decidable (m ∈ seen)) :
      @decide (m ∈ seen) inst = present m seen := by
    unfold present
    exact decide_eq_decide.mpr Iff.rfl
  simp only [canonical]

/-- For qS adaptive requests and qH challenge queries, the public wrapper
makes at most qS signing calls and qH + qS + 1 hash calls. The outer
Fiat-Shamir theorem accounts separately for its final verification. -/
theorem euf_cma (A : Adversary) (qS qH : ℕ)
    (hs : ∀ P, (A P).IsQueryBoundP (· matches .inr _) qS)
    (hh : ∀ P, (A P).IsQueryBoundP (· matches .inl (.inr _)) qH) :
    let H := qH + qS + 1
    let eps := advantage A - (qS : ℝ≥0∞) * (qS + H) * (n : ℝ≥0∞)⁻¹
    eps * (eps / (H + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞)^256)⁻¹) ≤
      Pr{let x ← (dlogExperiment generator (asDLog (FiatShamir.cmaReduction proto keyGen Message
        (P521.Short.simulator generator codec embed) (reduce A) H)))}[x = true] := by
  dsimp only
  rw [← packed_dlog,← advantage_eq]
  simpa only [ZMod.card,challenge_cost] using P521.Short.euf_cma generator codec embed
    Message generator_bijective inj (reduce A) qS (qH + qS + 1) (budget A qS qH hs hh)

/-! ## Conditioning on a nonzero wallet key -/

abbrev Key := {d : Scalar // d ≠ 0}
local instance : Nonempty Key := ⟨⟨1,one_ne_zero⟩⟩
local instance : SampleableType Key := SampleableType.ofFintype _

def keyAdvantage (A : Adversary) : ℝ≥0∞ :=
  Pr{let win ← (($ᵗ Key) >>= fun d =>
    (simulateQ Hash.romImpl (trial d.val A)).run' ∅)}[win = true]

private theorem nonzero_mass {F : Type} [Fintype F] [SampleableType F] [DecidableEq F]
    (zero : F) [SampleableType {x : F // x ≠ zero}] (f : F → ProbComp Bool)
    (N : ℕ) (width : Fintype.card F = N) (pos : N ≠ 0) :
    ((N - 1 : ℕ) : ℝ≥0∞) *
        Pr{let win ← (($ᵗ {x : F // x ≠ zero}) >>= fun d => f d.val)}[win = true] / N ≤
      Pr{let win ← ($ᵗ F) >>= f}[win = true] := by
  rw [ENNReal.div_le_iff (by exact_mod_cast pos) (by simp),mul_comm _ (N : ℝ≥0∞),← width]
  have size : Fintype.card {x : F // x ≠ zero} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl (fun a => a = zero)]
    simp
  rw [← size,SampleableType.natCast_card_mul_prEvent_uniformSample_bind,
      SampleableType.natCast_card_mul_prEvent_uniformSample_bind]
  let i : {x : F // x ≠ zero} ↪ F := Function.Embedding.subtype _
  change (∑ x, Pr{let y ← f (i x)}[y = true]) ≤ _
  rw [← Finset.sum_map Finset.univ i (fun d => Pr{let y ← f d}[y = true])]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)

theorem nonzero_le (A : Adversary) :
    ((n-1 : ℕ) : ℝ≥0∞) * keyAdvantage A / n ≤ advantage A := by
  exact nonzero_mass (0 : Scalar)
    (fun d => (simulateQ Hash.romImpl (trial d A)).run' ∅) n (ZMod.card n) (by decide)

/-- Sample a nonzero secret as a wallet would. The factor (n-1)/n
    removes the extra zero-key case in the underlying typed experiment.
    This result leaves byte encoding and deterministic nonces open. -/
theorem nonzero_euf_cma (A : Adversary) (qS qH : ℕ)
    (hs : ∀ P, (A P).IsQueryBoundP (· matches .inr _) qS)
    (hh : ∀ P, (A P).IsQueryBoundP (· matches .inl (.inr _)) qH) :
    let H := qH + qS + 1
    let eps := ((n-1 : ℕ) : ℝ≥0∞) * keyAdvantage A / n -
      (qS : ℝ≥0∞) * (qS + H) * (n : ℝ≥0∞)⁻¹
    eps * (eps / (H + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞)^256)⁻¹) ≤
      Pr{let x ← (dlogExperiment generator (asDLog (FiatShamir.cmaReduction proto keyGen Message
        (P521.Short.simulator generator codec embed) (reduce A) H)))}[x = true] := by
  have lower := nonzero_le A
  refine le_trans ?_ (euf_cma A qS qH hs hh)
  gcongr

#print axioms nonzero_euf_cma
end
end P521.Spec.Tweaked
