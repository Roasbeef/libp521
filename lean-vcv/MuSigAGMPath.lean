import MuSigAGMFamily
import MuSigAGMProbeTrial

/-!
Compare the actual fixed-stream trial to a scheduled experiment.
On the path the live player takes, compare the publication scalars,
roster construction, prepared signing rounds and the final challenge.
No equality on the entire oracle domain is required.
-/
namespace P521.Spec.Security.MuSig.AGM.Transfer

open OracleComp SchnorrCurve OMDL Live.RawChallenge Live.RawChallenge.Reservations Bridge
open SchnorrRoute (Raw)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {q r tail : Nat}

def inputs (sp tp : Profile) (u v : Scalar × Scalar) (book : Book) : Move → Prop
  | .publish => u = v
  | .bind _ ctx _ _ => build sp ctx = build tp ctx
  | .sign h m ps =>
    match book[h]? with
    | some (.ready t) => prepare sp t.group m ps = prepare tp t.group m ps
    | _ => True

theorem draft_eq (sp tp : Profile) (x : Scalar) (u v : Scalar × Scalar)
    (book : Book) (cmd : Move) (ok : inputs sp tp u v book cmd) :
    draft sp x u book cmd = draft tp x v book cmd := by
  cases cmd with
  | publish => rw [show u = v from ok]; rfl
  | bind => simp only [inputs] at ok; simp only [draft,bindPair,ok]
  | sign h m ps =>
    simp only [inputs,draft] at ok ⊢
    split at ok <;> simp_all [attempt,share]

def path (sp tp : Profile) (x : Scalar) (uv xy : Tape q) (f : Log → Move) :
    (k : Nat) → k ≤ q → Log → Book → Prop
  | 0, _, _, _ => True
  | k+1, lt, log, book =>
    let i : Fin q := ⟨k,lt⟩
    let cmd := f log
    let res := draft sp x (uv i) book cmd
    inputs sp tp (uv i) (xy i) book cmd ∧
      path sp tp x uv xy f k (Nat.le_of_succ_le lt) ((cmd,res.1) :: log) res.2

theorem replay (sp tp : Profile) (x : Scalar) (uv xy : Tape q) (f g : Log → Move)
    (k : Nat) (le : k ≤ q) (log : Log) (book : Book)
    (ok : path sp tp x uv xy f k le log book)
    (same : ∀ l e, e :: l <:+ Single.playLog sp x uv f k le log book → g l = f l) :
    Single.playLog sp x uv f k le log book = Single.playLog tp x xy g k le log book := by
  induction k generalizing log book with
  | zero => rfl
  | succ k ih =>
    rw [path] at ok
    rw [Single.playLog] at same
    have start (n : Nat) (lt : n ≤ q) (l : Log) (bk : Book) :
        l <:+ Single.playLog sp x uv f n lt l bk := by
      induction n generalizing l bk with
      | zero => exact ⟨[],rfl⟩
      | succ n ih' =>
        rw [Single.playLog]
        exact (List.suffix_cons _ _).trans (ih' _ _ _)
    have cmd := same log _ (start k _ _ _)
    rw [Single.playLog,Single.playLog,cmd,← draft_eq sp tp x _ _ book _ ok.1]
    exact ih _ _ _ ok.2 same

private theorem seen_cons {head : Move × Event} {log : Log} {i : Fin q}
    (seen : Single.seen (head :: log) i) :
    Single.seen log i ∨ head.1 = .publish ∧ i.val + 1 + log.length = q := by
  obtain ⟨newer,older,h,bytes,eq,idx⟩ := seen
  cases newer with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact .inr ⟨rfl,idx⟩
  | cons e rest => exact .inl ⟨rest,older,h,bytes,(List.cons.inj eq).2,idx⟩

/-- An index enters the visible basis only on a successful publication.
    Equality of the inputs at those moves already fixes its two points. -/
theorem visible (sp tp : Profile) (x : Scalar) (uv xy : Tape q) (f : Log → Move)
    (k : Nat) (le : k ≤ q) (log : Log) (book : Book) (size : k + log.length = q)
    (prev : ∀ i, Single.seen log i → uv i = xy i)
    (ok : path sp tp x uv xy f k le log book) :
    ∀ i, Single.seen (Single.playLog sp x uv f k le log book) i → uv i = xy i := by
  induction k generalizing log book with
  | zero => exact prev
  | succ k ih =>
    rw [path] at ok
    rw [Single.playLog]
    refine ih _ _ _ (by simp only [List.length_cons]; omega) ?_ ok.2
    intro i seen
    rcases seen_cons seen with old | ⟨cmd,idx⟩
    · exact prev i old
    have ii : i = (⟨k,le⟩ : Fin q) := Fin.ext (by change i.val = k; omega)
    have h := ok.1
    change f log = .publish at cmd
    rw [cmd] at h
    rw [ii]
    exact h

structure Input (tail q : Nat) where
  d : Forgery.Key
  id : String
  stream : Bytes → Raw tail
  seeds : Fin q → Seed

variable (b : Probes.Player q r) (z : Input tail q)

def Input.sp (z : Input tail q) := streamProfile z.id z.stream
def Input.pk (z : Input tail q) := pack (base z.d.val.val)
def Input.pairs (z : Input tail q) := NonceTape.tape z.sp z.d z.seeds

def logOf : Log := Single.playLog z.sp z.d.val z.pairs
  ((Probes.strategy b z.sp).move z.pk) q le_rfl [] []

def submission := (Probes.strategy b z.sp).submit z.pk (logOf b z)

def accepted := wins z.sp z.pk (logOf b z) (submission b z).out = true

def declared (declare : FirstUse.Declare q) : Prop :=
  let sub := submission b z
  ∃ agg, eligible z.sp z.pk (logOf b z) sub.out = some agg ∧
    FirstUse.Covered z.sp z.pk (z.d.val • generator) (OMDL.publish ∘ z.pairs)
      (logOf b z) sub declare (Probes.transcript b z.sp z.pk (logOf b z) ++
        Shared.verifierReads z.sp sub.out agg)

structure Agrees (tp : Profile) (xy : Tape q) : Prop where
  probes : ∀ x ∈ Probes.queries b z.sp z.pk (logOf b z), ∀ w, z.sp.expand x w = tp.expand x w
  moves : path z.sp tp z.d.val z.pairs xy
    ((Probes.strategy b z.sp).move z.pk) q le_rfl [] []
  build : build z.sp (submission b z).out.ctx = build tp (submission b z).out.ctx
  challenge : ∀ agg, eligible z.sp z.pk (logOf b z) (submission b z).out = some agg →
    let out := (submission b z).out
    SchnorrCurve.challenge z.sp agg.val out.message out.nonce.val =
      SchnorrCurve.challenge tp agg.val out.message out.nonce.val

theorem transfer (declare : FirstUse.Declare q) (tp : Profile) (xy : Tape q)
    (win : accepted b z) (agm : declared b z declare) (ok : Agrees b z tp xy) :
    Single.Win tp z.d xy (Probes.strategy b tp) := by
  obtain ⟨agg,valid,decl⟩ := agm
  obtain ⟨slot,keys,nonce,supp,sn⟩ := decl.represents
  have agree := Probes.stable b z.sp tp z.pk (logOf b z) ok.probes
  have basis : ∀ i, Single.seen (logOf b z) i →
      (OMDL.publish ∘ z.pairs) i = (OMDL.publish ∘ xy) i := by
    intro i seen
    exact congrArg OMDL.publish (visible z.sp tp z.d.val z.pairs xy
      ((Probes.strategy b z.sp).move z.pk) q le_rfl [] [] rfl
      (fun _ h => by simp [Single.seen] at h) ok.moves i seen)
  have log := replay _ _ _ _ _ _ _ _ _ _ _ ok.moves agree.1
  change logOf b z = _ at log
  let sub := submission b z
  have eligible' : eligible tp z.pk (logOf b z) sub.out = some agg := by
    unfold eligible at valid ⊢
    rw [ok.build] at valid
    exact valid
  unfold Single.Win
  simp only [← show z.pk = pack (base z.d.val.val) from rfl,← log,agree.2]
  refine ⟨?_,slot,?_,?_,supp,sn⟩
  · change wins tp z.pk (logOf b z) sub.out = true
    change wins z.sp z.pk (logOf b z) sub.out = true at win
    rw [wins,show eligible z.sp z.pk (logOf b z) sub.out = some agg from valid] at win
    rw [wins,eligible']
    apply (verify_valid _ _ _ _ _).mpr
    rw [← ok.challenge agg valid]
    exact (verify_valid _ _ _ _ _).mp win
  · intro i ne
    exact ((supp i ne).congr _ basis).symm.trans (keys i ne)
  exact (sn.congr _ basis).symm.trans nonce

end
end P521.Spec.Security.MuSig.AGM.Transfer
