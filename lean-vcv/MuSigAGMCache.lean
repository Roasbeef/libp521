import MuSigAGMStages

/-!
Use the same table for a block of weight reads, a challenge and the
peer's individual probes. An already present address always keeps its
first reply. The final profile also has a fixed continuation for bytes
beyond the sampled prefix and for entries outside the trace.
-/
namespace P521.Spec.Security.MuSig.AGM.Shared

open OracleComp OMDL OMDL.Binding SchnorrCurve Live.RawChallenge
open Live.RawChallenge.Reservations
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

variable {k tail : Nat}

structure Source (tail : Nat) where
  id : String
  rest : Bytes → SchnorrRoute.Raw tail

def get (x : Bytes) : Reads → Option ChallengeDraw
  | [] => none
  | (y,u) :: t => if x = y then some u else get x t

theorem present (x : Bytes) (t : Reads) : x ∈ t.map Prod.fst ↔ ∃ u, get x t = some u := by
  induction t with
  | nil => simp [get]
  | cons y t ih =>
    rcases y with ⟨y,v⟩
    by_cases eq : x = y <;> simp [get,eq,ih]

def Keeps (a b : Reads) : Prop :=
  ∀ x u, get x a = some u → get x b = some u

theorem Keeps.trans {a b c : Reads} (h : Keeps a b) (g : Keeps b c) : Keeps a c :=
  fun x u eq => g x u (h x u eq)

/-- Individual probes can be chosen adaptively, including cache hits. -/
theorem run_keeps (next : Binding.Strategy) (r : Nat) (t s : Reads)
    (mem : s ∈ support (Binding.run next r t)) : Keeps t s := by
  induction r generalizing t with
  | zero =>
    simp only [Binding.run] at mem
    obtain rfl := eq_of_mem_support_pure _ mem
    exact fun _ _ => id
  | succ r ih =>
    rw [Binding.run] at mem
    obtain ⟨x,_,more⟩ := (mem_support_bind_iff _ _ _).mp mem
    split at more
    · exact ih t more
    rename_i fresh
    obtain ⟨u,_,later⟩ := (mem_support_bind_iff _ _ _).mp more
    refine Keeps.trans ?_ (ih _ later)
    intro y v eq
    have ne : y ≠ x := fun h => fresh (h ▸ (present y t).mpr ⟨v,eq⟩)
    simp [get,ne,eq]

def entries (addr : Fin k → Bytes) (u : Fin k → ChallengeDraw) : Reads :=
  List.ofFn fun i => (addr i,u i)

/-- A block consumes independent coins. Discard the coins for cache
    hits. Repeated positions in the block resolve to the first entry. -/
def install (addr : Fin k → Bytes) (u : Fin k → ChallengeDraw) (t : Reads) : Reads :=
  ((entries addr u).filter fun p => decide (p.1 ∉ t.map Prod.fst)) ++ t

private theorem skip (x : Bytes) (front t : Reads)
    (miss : ∀ y v, (y,v) ∈ front → x ≠ y) : get x (front ++ t) = get x t := by
  induction front with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y,v⟩ := p
    rw [List.cons_append,get,ite_eq_right (miss y v List.mem_cons_self)]
    exact ih fun _ _ h => miss _ _ (List.mem_cons_of_mem _ h)

theorem install_keeps (addr : Fin k → Bytes) (u : Fin k → ChallengeDraw) (t : Reads) :
    Keeps t (install addr u t) := by
  intro x v eq
  refine (skip _ _ _ ?_).trans eq
  rintro y w mem rfl
  exact of_decide_eq_true (List.mem_filter.mp mem).2 ((present x t).mpr ⟨v,eq⟩)

private theorem read_unique (x : Bytes) (v : ChallengeDraw) (t : Reads)
    (mem : (x,v) ∈ t) (ok : ∀ u, (x,u) ∈ t → u = v) : get x t = some v := by
  induction t with
  | nil => simp at mem
  | cons p t ih =>
    obtain ⟨y,u⟩ := p
    rw [get]
    split
    · rename_i eq
      subst y
      exact congrArg some (ok u List.mem_cons_self)
    · rename_i ne
      exact ih ((List.mem_cons.mp mem).resolve_left fun eq => ne (Prod.mk.inj eq).1)
        (fun _ h => ok _ (List.mem_cons_of_mem _ h))

theorem install_fresh (addr : Fin k → Bytes) (u : Fin k → ChallengeDraw) (t : Reads)
    (inj : Function.Injective addr) (i : Fin k) (miss : addr i ∉ t.map Prod.fst) :
    get (addr i) (install addr u t) = some (u i) := by
  apply read_unique
  · exact List.mem_append_left _ (List.mem_filter.mpr
      ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,decide_eq_true miss⟩)
  intro v mem
  rcases List.mem_append.mp mem with new | old
  · obtain ⟨j,eq⟩ := List.mem_ofFn.mp (List.mem_filter.mp new).1
    obtain ⟨h,e⟩ := Prod.mk.inj eq
    rw [← e,inj h]
  exact (miss (List.mem_map.mpr ⟨_,old,rfl⟩)).elim

def profile (src : Source tail) (t : Reads) : Profile :=
  streamProfile src.id fun x => ((get x t).getD (src.rest x).1,(src.rest x).2)

theorem expand (src : Source tail) {t : Reads} {x : Bytes} {u : ChallengeDraw}
    (hit : get x t = some u) :
    (profile src t).expand x 66 = (wideBytes u).val := by
  simp only [profile,streamProfile,SchnorrRoute.scalarPrefix,hit,Option.getD_some]
  rfl

def digestAddress (id : String) (keys : List Bytes) :=
  Security.query id 64 "musig/list" [keys.foldl (· ++ ·) #[]]

theorem digest_stable (src : Source tail) {s t : Reads} (keep : Keeps s t) (keys : List Bytes)
    (old : digestAddress src.id keys ∈ s.map Prod.fst) :
    Triple.keyDigest (profile src t) keys = Triple.keyDigest (profile src s) keys := by
  obtain ⟨u,h⟩ := (present _ _).mp old
  let x := digestAddress src.id keys
  change SchnorrRoute.rawPrefix (((get x t).getD (src.rest x).1,(src.rest x).2) :
    SchnorrRoute.Raw tail) 64 = SchnorrRoute.rawPrefix
      (((get x s).getD (src.rest x).1,(src.rest x).2) : SchnorrRoute.Raw tail) 64
  rw [keep _ _ h,h]

end
end P521.Spec.Security.MuSig.AGM.Shared
