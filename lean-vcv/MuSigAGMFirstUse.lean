import MuSigAGMStages

/-!
A trace interleaves raw reads with completed reservation moves. Its
projection at a read contains only earlier public replies. The caller
supplies the trace, including protocol reads and any earlier probes,
and fixes a declaration rule before running the experiment.
-/
namespace P521.Spec.Security.MuSig.AGM.FirstUse

open SchnorrCurve Live.RawChallenge Live.RawChallenge.Reservations
noncomputable section

set_option exponentiation.threshold 2048

variable {q : Nat}

inductive Step where
  | move (cmd : Move) (result : Event)
  | read (addr reply : Bytes)

/-- The trace is chronological. The reservation log is newest first. -/
def publicLog (t : List Step) : Log :=
  (t.filterMap fun
    | .move cmd result => some (cmd,result)
    | .read _ _ => none).reverse

theorem seen_mono {old log : Log} {i : Fin q} (ext : old <:+ log)
    (mem : Single.seen old i) : Single.seen log i := by
  obtain ⟨later,rfl⟩ := ext
  obtain ⟨newer,older,h,bytes,rfl,pos⟩ := mem
  exact ⟨later ++ newer,older,h,bytes,(List.append_assoc ..).symm,pos⟩

theorem publicLog_suffix {past t : List Step} (pre : past <+: t) :
    publicLog past <:+ publicLog t := by
  obtain ⟨later,rfl⟩ := pre
  exact ⟨publicLog later,by simp [publicLog]⟩

open Classical in
/-- Replace every unpublished pair by the identity pair. -/
def visible (log : Log) (pairs : Fin q → Point × Point) (i : Fin q) : Point × Point :=
  if Single.seen log i then pairs i else (0,0)

theorem point_visible {f : Form q} {log : Log} (supp : f.Supported (Single.seen log))
    (X : Point) (pairs : Fin q → Point × Point) :
    f.point X pairs = f.point X (visible log pairs) :=
  supp.congr X (fun i hi => by simp [visible,hi])

/-- A probe of any weight for this roster fixes all its key forms,
    including the key whose coefficient is one. A probe for another
    message or aggregate can already have used the same packed nonce. -/
def Mentions (sp : Profile) (keys : List Bytes) (p addr : Bytes) : Prop :=
  (p ∈ keys ∧ (addr = query sp.id 64 "musig/list" [keys.foldl (· ++ ·) #[]] ∨
    ∃ i, addr = weightAddress sp keys i)) ∨
  (∃ digest, addr = query sp.id 66 "musig/weight" [digest,p]) ∨
  (∃ m k r, addr = address sp.id (m,k,r) ∧ (p = k.val ∨ p = r.val)) ∨
  ∃ a b k m, addr = query sp.id 66 "musig/binding" [a,b,k,m] ∧ (p = a ∨ p = b ∨ p = k)

theorem Mentions.weight (sp : Profile) (keys : List Bytes) (i j : Fin keys.length) :
    Mentions sp keys keys[j] (weightAddress sp keys i) :=
  Or.inl ⟨List.getElem_mem _,Or.inr ⟨i,rfl⟩⟩

theorem Mentions.challenge (sp : Profile) (keys : List Bytes) (m : Bytes)
    (k r : PackedPoint) : Mentions sp keys r.val (address sp.id (m,k,r)) :=
  Or.inr (Or.inr (Or.inl ⟨m,k,r,rfl,Or.inr rfl⟩))

/-- The rest of the raw table can vary across runs. -/
theorem Mentions.congr {sp tp : Profile} {keys : List Bytes} (p : Bytes)
    (same : sp.id = tp.id) (digest : Triple.keyDigest sp keys = Triple.keyDigest tp keys) :
    Mentions sp keys p = Mentions tp keys p := by
  funext addr
  simp only [Mentions,weightAddress,same,digest]

/-- The declaration sees prior replies and the current address. -/
abbrev Declare (q : Nat) := List Step → Bytes → Bytes → Form q

def First (uses : Bytes → Prop) (t past : List Step) (addr : Bytes) : Prop :=
  (∃ reply later, t = past ++ .read addr reply :: later) ∧ uses addr ∧
    ∀ a b, Step.read a b ∈ past → ¬ uses a

theorem First.unique {uses : Bytes → Prop} {t u v : List Step} {a b : Bytes}
    (left : First uses t u a) (right : First uses t v b) : u = v ∧ a = b := by
  obtain ⟨⟨x,s,rfl⟩,ha,early⟩ := left
  obtain ⟨⟨y,t,eq⟩,hb,prior⟩ := right
  rcases List.append_eq_append_iff.mp eq with ⟨d,rfl,e⟩ | ⟨d,rfl,e⟩
  · cases d with
    | nil => simp_all only [List.nil_append,List.append_nil,List.cons.injEq,Step.read.injEq,
        true_and]
    | cons h d =>
      obtain rfl := (List.cons.inj e).1
      exact (prior a x (by simp) ha).elim
  cases d with
  | nil => simp_all only [List.nil_append,List.append_nil,List.cons.injEq,Step.read.injEq,
      true_and]
  | cons h d =>
    obtain rfl := (List.cons.inj e).1
    exact (early b y (by simp) hb).elim

/-- Changing the answer and the entire continuation at a matching
    read preserves the first use, even when it was an earlier probe. -/
theorem First.replace {uses : Bytes → Prop} {past u t : List Step} {a addr x : Bytes}
    (h : First uses (past ++ .read addr x :: t) u a) (hit : uses addr)
    (y : Bytes) (s : List Step) : First uses (past ++ .read addr y :: s) u a := by
  obtain ⟨⟨b,v,eq⟩,ha,early⟩ := h
  refine ⟨?_,ha,early⟩
  rcases List.append_eq_append_iff.mp eq with ⟨d,rfl,e⟩ | ⟨d,rfl,e⟩
  · cases d with
    | nil =>
      obtain rfl := (Step.read.inj (List.cons.inj e).1).1
      exact ⟨y,s,by simp⟩
    | cons h d =>
      obtain rfl := (List.cons.inj e).1
      exact (early addr x (by simp) hit).elim
  cases d with
  | nil =>
    obtain rfl := (Step.read.inj (List.cons.inj e).1).1
    exact ⟨y,s,by simp⟩
  | cons h d =>
    obtain rfl := (List.cons.inj e).1
    exact ⟨b,d ++ .read addr y :: s,by simp⟩

def Declared (declare : Declare q) (X : Point) (pairs : Fin q → Point × Point)
    (t : List Step) (uses : Bytes → Prop) (p : Bytes) (P : Point) (f : Form q) : Prop :=
  ∃ past addr, First uses t past addr ∧ f = declare past addr p ∧
    f.Supported (Single.seen (publicLog past)) ∧
    f.point X (visible (publicLog past) pairs) = P

theorem Declared.extend {declare : Declare q} {X : Point} {pairs : Fin q → Point × Point}
    {t : List Step} {uses : Bytes → Prop} {p : Bytes} {P : Point} {f : Form q}
    (ok : Declared declare X pairs t uses p P f) (later : List Step) :
    Declared declare X pairs (t ++ later) uses p P f := by
  obtain ⟨past,a,⟨⟨b,s,rfl⟩,hit,first⟩,rest⟩ := ok
  exact ⟨past,a,⟨⟨b,s ++ later,by simp⟩,hit,first⟩,rest⟩

/-- The same prefix and query force the same representation in both
    runs, independent of the reply and of future publications. -/
theorem Declared.fixed {declare : Declare q} {X Y : Point}
    {pairs pairs' : Fin q → Point × Point} {past s t : List Step}
    {uses : Bytes → Prop} {p addr x y : Bytes} {P Q : Point} {f g : Form q}
    (hit : uses addr)
    (left : Declared declare X pairs (past ++ .read addr x :: s) uses p P f)
    (right : Declared declare Y pairs' (past ++ .read addr y :: t) uses p Q g) : f = g := by
  obtain ⟨u,a,first,rfl,_⟩ := left
  obtain ⟨v,b,other,rfl,_⟩ := right
  obtain ⟨rfl,rfl⟩ := (first.replace hit y t).unique other
  rfl

theorem Declared.final {declare : Declare q} {X : Point} {pairs : Fin q → Point × Point}
    {t : List Step} {uses : Bytes → Prop} {p : Bytes} {P : Point} {f : Form q}
    (ok : Declared declare X pairs t uses p P f) :
    f.point X pairs = P ∧ f.Supported (Single.seen (publicLog t)) := by
  obtain ⟨past,addr,⟨⟨reply,later,rfl⟩,_,_⟩,_,supp,eq⟩ := ok
  refine ⟨(point_visible supp X pairs).trans eq,fun i absent => supp i ?_⟩
  exact fun hi => absent (seen_mono (publicLog_suffix ⟨_,rfl⟩) hi)

/-- Coverage is required for the submitted points. Include verifier
    reads when the peer made no earlier queries. Interpreting a
    digest as a roster requires the caller to supply the opening.
    The live execution must still justify the trace. -/
def Covered (sp : Profile) (pk : Bytes) (X : Point) (pairs : Fin q → Point × Point)
    (log : Log) (sub : Single.Submission q) (declare : Declare q) (t : List Step) : Prop :=
  publicLog t = log ∧
    sub.out.ctx.keys[sub.slot] = pk ∧
    (∀ j, j ≠ sub.slot →
      Declared declare X pairs t (Mentions sp sub.out.ctx.keys sub.out.ctx.keys[j])
        sub.out.ctx.keys[j] (Replay.points sub.out.ctx.keys j) (sub.keys j)) ∧
    Declared declare X pairs t (Mentions sp sub.out.ctx.keys sub.out.nonce.val)
      sub.out.nonce.val (SchnorrCurve.point sub.out.nonce) sub.nonce

theorem Covered.represents {sp : Profile} {pk : Bytes} {X : Point}
    {pairs : Fin q → Point × Point} {log : Log} {sub : Single.Submission q}
    {declare : Declare q} {t : List Step}
    (ok : Covered sp pk X pairs log sub declare t) : Single.Represents pk X pairs log sub := by
  obtain ⟨rfl,slot,keys,nonce⟩ := ok
  exact ⟨slot,fun i hi => (keys i hi).final.1,nonce.final.1,
    fun i hi => (keys i hi).final.2,nonce.final.2⟩

end
end P521.Spec.Security.MuSig.AGM.FirstUse
