import MuSigAGMGame
import MuSigBindingCollision

/-!
Separate two query-order obligations from Lemma 3. A released share
cannot use the final challenge address. A binding drawn after the
signature coefficients were fixed can cancel a nonzero first nonce
coefficient only by hitting a specific residue.
-/
namespace P521.Spec.Security.MuSig.AGM

open OracleComp OracleSpec SchnorrCurve OMDL Live.RawChallenge
open Live.RawChallenge.Reservations
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

/-- Aggregate freshness gives the address separation directly, even
    across different rosters and tweak lists. Earlier probes may still
    have read the final challenge. -/
theorem released_address_ne {sp : Profile} {pk : Bytes} {past : Log} {out : Output}
    {k key nonce : PackedPoint} {cmd : Move} {h : Nat} {m z : Bytes}
    (ok : eligible sp pk past out = some k)
    (released : (cmd,Event.released h key.val m z) ∈ past) :
    address sp.id (m,key,nonce) ≠ address sp.id (out.message,k,out.nonce) := by
  intro eq
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (address_injective sp.id eq) |>.imp_right Prod.mk.inj
  unfold eligible at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨g,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,fresh,decoded⟩ := Option.bind_eq_some_iff.mp ok
  have bytes := SchnorrAdapter.decode_bytes decoded
  rw [bytes] at released
  have spent : ∃ c i s, (c,Event.released i g.pk out.message s) ∈ past := ⟨_,_,_,released⟩
  simp [guard,spent] at fresh

namespace Late
open OMDL.Binding
variable {q : Nat}

def hit (f : Form q) (u : ChallengeDraw) : Prop :=
  ∃ i, f.first i ≠ 0 ∧ f.second i = f.first i * reducedChallenge u

theorem hit_bound (f : Form q) :
    Pr{let u ← $ᵗ ChallengeDraw}[hit f u] ≤ q * rate := by
  conv_rhs => rw [← Fintype.card_fin q]
  refine prEvent_exists_le_card_mul _ (fun i u =>
    f.first i ≠ 0 ∧ f.second i = f.first i * reducedChallenge u) fun i => ?_
  refine le_trans ?_ (OMDL.Replay.reduced_hit (f.second i / f.first i))
  apply prEvent_mono
  rintro u ⟨nz,eq⟩
  exact (eq_div_iff nz).mpr ((mul_comm _ _).trans eq.symm)

def newHit (f : Form q) (past t : Reads) : Prop :=
  ∃ entry ∈ t, entry ∉ past ∧ hit f entry.2

private theorem extend_bound (f : Form q) (next : OMDL.Binding.Strategy)
    (k : Nat) (past t : Reads) (clean : ¬ newHit f past t) :
    Pr{let final ← OMDL.Binding.run next k t}[newHit f past final] ≤
      k * (q * rate) := by
  induction k generalizing t with
  | zero => simp [OMDL.Binding.run,clean]
  | succ k ih =>
    rw [OMDL.Binding.run,Nat.cast_succ,add_mul,one_mul,add_comm]
    refine prEvent_bind_le_of_forall_le _ _ _ fun addr => ?_
    split
    · exact (ih t clean).trans le_add_self
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (hit f) _
      (ε := k * (q * rate)) fun u _ miss => ih _ ?_).trans (add_le_add (hit_bound f) le_rfl)
    rintro ⟨entry,mem,new,found⟩
    rcases List.mem_cons.mp mem with rfl | old
    · exact miss found
    exact clean ⟨_,old,new,found⟩

/-- The event only counts a new entry, even when the old table
    already contains a matching residue. -/
theorem newHit_bound (f : Form q) (past : Reads) (next : OMDL.Binding.Strategy)
    (k : Nat) :
    Pr{let t ← OMDL.Binding.run next k past}[newHit f past t] ≤ k * (q * rate) := by
  apply extend_bound f next k past past
  rintro ⟨_,h,ne,_⟩
  exact ne h

/-- A peer can inspect the entire table and choose the slot and address
    after all k reads. A row with zero first coefficient needs no charge. -/
def UsesLater (f : Form q) (past t : Reads) (a : Single.Rows q) : Prop :=
  ∃ i addr u, f.first i ≠ 0 ∧ (addr,u) ∈ t ∧ addr ∉ past.map Prod.fst ∧
    (a i).b = reducedChallenge u

theorem late_bound (f : Form q) (past : Reads) (next : OMDL.Binding.Strategy)
    (k : Nat) (rows : Reads → Single.Rows q) :
    Pr{let t ← OMDL.Binding.run next k past}[
      UsesLater f past t (rows t) ∧ ∀ j, residual f (rows t) j = 0] ≤
      k * (q * rate) := by
  refine le_trans ?_ (extend_bound f next k past past ?_)
  · apply prEvent_mono
    rintro t ⟨⟨i,addr,u,nz,mem,new,eq⟩,dep⟩
    refine ⟨(addr,u),mem,fun h => new (List.mem_map.mpr ⟨_,h,rfl⟩),i,nz,?_⟩
    exact (sub_eq_zero.mp (dep (some i))).trans (congrArg (f.first i * ·) eq)
  rintro ⟨_,h,ne,_⟩
  exact ne h

end Late
end
end P521.Spec.Security.MuSig.AGM
