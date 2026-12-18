import MuSigAGMCombined
import MuSigAGMReadCount
import MuSigAGMSeedHits

/-!
Run the scheduled cache on the public nonce points associated with
independent draws. At the private nonce addresses retain existing
replies and fill misses from those draws. Repeated seeds and private
address hits are charged on the independent reference path.
-/
namespace P521.Spec.Security.MuSig.AGM.Shared

open OracleComp SchnorrCurve OMDL OMDL.Binding Live.RawChallenge.Reservations Bridge
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {q m l tail : Nat} (a : Schedule q m l tail)

structure World (q : Nat) where
  draws : NonceTape.Draws q
  d : Forgery.Key
  tables : Reads × Reads

def World.history (w : World q) : History q :=
  (w.d,NonceTape.suppliedTape w.draws,w.tables)

def world : ProbComp (World q) := do
  let u ← Menu.rawWeights (q+q)
  let d ← Single.keyDraw
  let p := plan a d (NonceTape.suppliedTape u)
  let z ← sample p a.pre a.post
  return ⟨u,d,z⟩

theorem world_map : World.history <$> world a = WeightFork.reducedDraw (q+q) >>= window a := by
  unfold world window WeightFork.reducedDraw Menu.rawWeights
  simp only [map_bind,map_pure,bind_map_left]
  rfl

theorem reference_bound (peer : Profile → Single.Strategy q) :
    Pr{let w ← world a}[won a peer w.history] ≤ cost a peer := by
  have h := reduced_bound a peer
  rw [← world_map,prEvent_map] at h
  exact h

def capacity := a.initial + a.maxKeys + a.pre + 1 + a.post

theorem capacity_bound (w : World q) (mem : w ∈ support (world a)) :
    w.tables.2.length ≤ capacity a := by
  unfold world at mem
  obtain ⟨u,_,more⟩ := (mem_support_bind_iff _ _ _).mp mem
  obtain ⟨d,_,next⟩ := (mem_support_bind_iff _ _ _).mp more
  obtain ⟨z,hit,last⟩ := (mem_support_bind_iff _ _ _).mp next
  obtain rfl := eq_of_mem_support_pure _ last
  refine (sample_length _ _ _ _ hit).trans ?_
  have prv := a.prior (d.val • generator) (publish ∘ NonceTape.suppliedTape u)
  have sz := a.size (d.val • generator) (publish ∘ NonceTape.suppliedTape u)
  unfold capacity plan
  omega

def link (w : World q) (peer : Profile → Single.Strategy q) : NonceTape.Reference q :=
  let sp := publicProfile a w.history
  ⟨w.d,w.draws,sp,peer sp⟩

/-- Cached bytes take priority even at the signer's private addresses. -/
def complete (r : NonceTape.Reference q) (s : Reads) (seeds : Fin q → Seed) : Profile :=
  ⟨r.profile.id,fun x width => if x ∈ s.map Prod.fst then r.profile.expand x width
    else (NonceTape.program r seeds).expand x width⟩

theorem untouched (r : NonceTape.Reference q) (s : Reads) (seeds : Fin q → Seed)
    (x : Bytes) (away : ∀ i b, x ≠ NonceTape.address r.profile.id r.key (seeds i) b)
    (width : Nat) : (complete r s seeds).expand x width = r.profile.expand x width := by
  have miss : ¬ ∃ p : Fin q × Bool,
      NonceTape.address r.profile.id r.key (seeds p.1) p.2 = x :=
    fun ⟨p,h⟩ => away p.1 p.2 h.symm
  simp only [complete,NonceTape.program,dite_eq_right miss,ite_self]

theorem private_replies (r : NonceTape.Reference q) (s : Reads) (seeds : Fin q → Seed)
    (distinct : Function.Injective seeds) (clean : ¬ NonceTape.Hits r.profile.id r.key s seeds) :
    NonceTape.Replies (complete r s seeds) r.key seeds r.draws := by
  intro i b
  have miss : NonceTape.address r.profile.id r.key (seeds i) b ∉ s.map Prod.fst :=
    fun h => clean ⟨i,b,h⟩
  simp only [complete,ite_eq_right miss]
  exact (NonceTape.programmed_matched r seeds distinct).1 i b

theorem length_play (sp : Profile) (d : Scalar) (uv : Tape q) (move : Log → Move)
    (k : Nat) (le : k ≤ q) (log : Log) (book : Book) :
    (Single.playLog sp d uv move k le log book).length = k + log.length := by
  induction k generalizing log book with
  | zero => simp [Single.playLog]
  | succ k ih => rw [Single.playLog,ih,List.length_cons]; omega

end
end P521.Spec.Security.MuSig.AGM.Shared
