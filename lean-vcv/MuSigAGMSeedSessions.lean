import MuSigAGMNonceDraw

/-!
For a fixed profile and move function, a uniform seed tape gives the
same log distribution as drawing a seed only on publication. The proof
splits off the last seed before playing the remaining moves. It does
not apply to a profile programmed from the same tape.
-/
namespace P521.Spec.Security.MuSig.AGM.NonceTape

open OracleComp SampleableType Live.RawChallenge.Reservations
noncomputable section

variable {q : Nat}

def sessions (sp : Profile) (d : Forgery.Key) (move : Log → Move) :
    Nat → Log → Book → ProbComp Log
  | 0, log, _ => pure log
  | k+1, log, book => do
    let cmd := move log
    let result ← draftStep sp d.val.val book cmd
    sessions sp d move k ((cmd,result.1) :: log) result.2

private theorem play_snoc (sp : Profile) (d : Forgery.Key) (move : Log → Move)
    (u : Seed) (seeds : Fin q → Seed) (k : Nat) (le : k ≤ q) (log : Log) (book : Book) :
    play sp d (Fin.snoc seeds u : Fin (q+1) → Seed) move k (Nat.le_succ_of_le le) log book =
      play sp d seeds move k le log book := by
  induction k generalizing log book with
  | zero => rfl
  | succ k ih =>
    have read : (Fin.snoc seeds u : Fin (q+1) → Seed) ⟨k,Nat.le_succ_of_le le⟩ =
        seeds ⟨k,le⟩ := Fin.snoc_castSucc (α := fun _ => Seed) u seeds ⟨k,le⟩
    rw [play,play,read]
    exact ih _ _ _

local instance (q : Nat) : SampleableType (Fin q → Seed) := SampleableType.ofFintype _

theorem sessions_eq (sp : Profile) (d : Forgery.Key) (move : Log → Move)
    (q : Nat) (log : Log) (book : Book) :
    (fun seeds => play sp d seeds move q le_rfl log book) <$> seedDraw q =ᵈ
      sessions sp d move q log book := by
  induction q generalizing log book with
  | zero => exact EvalDistEq.map_const _ _
  | succ q ih =>
    let split : Seed × (Fin q → Seed) ≃ (Fin (q+1) → Seed) := Fin.snocEquiv (fun _ => Seed)
    have uniform := map_uniformSample_evalDistEq_of_bijective split.bijective
    let next := fun r : Event × Book => sessions sp d move q ((move log,r.1) :: log) r.2
    rw [sessions]
    refine (uniform.symm.map (fun seeds => play sp d seeds move (q+1) le_rfl log book)).trans ?_
    refine EvalDistEq.trans ?_ ((draftStep_eq sp d book (move log)).bind_left next)
    rw [uniformSample_prod_eq_bind,bind_map_left]
    simp only [map_bind,map_pure]
    apply EvalDistEq.bind_right
    intro u
    have read (seeds : Fin q → Seed) : split (u,seeds) ⟨q,Nat.lt_succ_self q⟩ = u :=
      Fin.snoc_last (α := fun _ => Seed) u seeds
    simp only [play,read,split,Fin.snocEquiv_apply,
      fun seeds => play_snoc sp d move u seeds q le_rfl,← map_eq_pure_bind]
    exact ih _ _

end
end P521.Spec.Security.MuSig.AGM.NonceTape
