import MuSigReservations
import MuSigPools

/-!
Allocate one pair per move on a fixed tape. Only publication uses the
pair for that move. Handles count successful publications, so a rejected
publication advances the tape without allocating a handle. The public
book stores the tape index and the context selected at bind time.
-/
namespace P521.Spec.Security.MuSig.Live.RawChallenge.Reservations.Bridge

open SchnorrCurve OracleComp OracleSpec
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {q : Nat}

inductive Cell (q : Nat) where
  | pending (i : Fin q)
  | ready (i : Fin q) (g : Roster) (slot : Nat) (m : Option Bytes)
  | spent

abbrev Public (q : Nat) := List (Cell q)
abbrev Tape (q : Nat) := Fin q → Scalar × Scalar

def owner : Cell q → Option (Fin q)
  | .pending i | .ready i _ _ _ => some i
  | .spent => none

def active (b : Public q) (h : Nat) (i : Fin q) := b[h]?.bind owner = some i

def matchesKey (pk : Bytes) : Cell q → Prop
  | .ready _ g j _ => g.keys[j]? = some pk
  | _ => True

/-- Unused tape positions are available. No two active handles own
    the same position, and every active pair has two encodable points. -/
structure Valid (pk : Bytes) (uv : Tape q) (k : Nat) (b : Public q) (live : Finset (Fin q)) : Prop where
  key : ∀ c ∈ b, matchesKey pk c
  future : ∀ i : Fin q, i.val < k → i ∈ live
  past : ∀ h i, active b h i →
    k ≤ i.val ∧ i ∈ live ∧ (uv i).1 ≠ 0 ∧ (uv i).2 ≠ 0
  unique : ∀ h j i, active b h i → active b j i → h = j

variable {pk : Bytes} {uv : Tape q} {k : Nat} {b : Public q} {live : Finset (Fin q)}

private theorem Valid.skip (v : Valid pk uv (k+1) b live) : Valid pk uv k b live :=
  ⟨v.key,fun i h => v.future i (by omega),fun h i a =>
    ⟨Nat.le_of_succ_le (v.past h i a).1,(v.past h i a).2⟩,v.unique⟩

private theorem Valid.keep (v : Valid pk uv k b live) (c : Public q) (key : ∀ d ∈ c, matchesKey pk d)
    (sub : ∀ h i, active c h i → active b h i) : Valid pk uv k c live :=
  ⟨key,v.future,fun h i a => v.past h i (sub h i a),
    fun h j i a d => v.unique h j i (sub h i a) (sub j i d)⟩

private theorem Valid.change (v : Valid pk uv k b live) (h : Nat) (i : Fin q)
    (a : active b h i) (c : Cell q) (key : matchesKey pk c) (same : owner c = none ∨ owner c = some i) :
    Valid pk uv k (b.set h c) live := by
  apply v.keep
  · intro d mem
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
    by_cases eq : h = j
    · subst j
      rw [List.getElem?_set_self'] at get
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp get
      exact key
    rw [List.getElem?_set_ne eq] at get
    exact v.key _ (List.mem_iff_getElem?.mpr ⟨j,get⟩)
  intro j l e
  by_cases eq : h = j
  · subst j
    have lt : h < b.length := by
      by_contra! bad
      simp [active,List.getElem?_eq_none bad] at a
    simp only [active,List.getElem?_set_self lt,Option.bind_some] at e
    rcases same with s | s
    · simp [s] at e
    rwa [← Option.some.inj (s.symm.trans e)]
  simpa only [active,List.getElem?_set_ne eq] using e

private theorem Valid.use (v : Valid pk uv k b live) (h : Nat) (i : Fin q)
    (a : active b h i) : Valid pk uv k (b.set h .spent) (live.erase i) := by
  have kept := v.change h i a .spent trivial (Or.inl rfl)
  refine ⟨kept.key,fun j lt => Finset.mem_erase.mpr ⟨?_,v.future j lt⟩,?_,kept.unique⟩
  · have := (v.past h i a).1
    intro eq
    subst j
    omega
  intro j l e
  obtain ⟨past,mem,nz⟩ := kept.past j l e
  refine ⟨past,Finset.mem_erase.mpr ⟨?_,mem⟩,nz⟩
  rintro rfl
  by_cases eq : h = j
  · subst j
    simp only [active,List.getElem?_set_self'] at e
    cases hget : b[h]? <;> simp [hget,owner] at e
  exact eq (v.unique h j l a (by simpa only [active,List.getElem?_set_ne eq] using e))

private theorem Valid.add (v : Valid pk uv (k+1) b live) (lt : k < q)
    (nz : (uv ⟨k,lt⟩).1 ≠ 0 ∧ (uv ⟨k,lt⟩).2 ≠ 0) :
    Valid pk uv k (b ++ [.pending ⟨k,lt⟩]) live := by
  have cases' (h i) (a : active (b ++ [.pending ⟨k,lt⟩]) h i) :
      active b h i ∨ (h = b.length ∧ i = ⟨k,lt⟩) := by
    by_cases small : h < b.length
    · exact Or.inl (by simpa only [active,List.getElem?_append_left small] using a)
    right
    by_cases eq : h = b.length
    · subst h
      simp [active,owner] at a
      exact ⟨rfl,a.symm⟩
    have big : (b ++ [Cell.pending ⟨k,lt⟩]).length ≤ h := by simp; omega
    simp [active,List.getElem?_eq_none big] at a
  refine ⟨?_,v.skip.future,?_,?_⟩
  · intro c mem
    rcases List.mem_append.mp mem with old | new
    · exact v.key _ old
    obtain rfl := List.mem_singleton.mp new
    trivial
  · intro h i a
    rcases cases' h i a with old | ⟨_,rfl⟩
    · exact v.skip.past h i old
    exact ⟨le_rfl,v.future _ (Nat.lt_succ_self _),nz⟩
  intro h j i a d
  rcases cases' h i a with old | ⟨rfl,rfl⟩
  · rcases cases' j i d with other | ⟨_,rfl⟩
    · exact v.unique h j i old other
    exact ((Nat.lt_irrefl k) (v.past _ _ old).1).elim
  rcases cases' _ _ d with other | ⟨eq,_⟩
  · exact ((Nat.lt_irrefl k) (v.past _ _ other).1).elim
  exact eq.symm

def unpackCell (pk : Bytes) (uv : Tape q) : Cell q → Entry
  | .pending i => .pending ⟨pk,(uv i).1.val,(uv i).2.val⟩
  | .ready i g j m =>
    let a := (uv i).1.val
    let b := (uv i).2.val
    .ready ⟨a,b,pack (base a) ++ pack (base b),m,g,j⟩
  | .spent => .spent

def supplied (x : Scalar) (p : Scalar × Scalar) : Option Reservation :=
  if p.1 ≠ 0 ∧ p.2 ≠ 0 then some ⟨pack (base x.val),p.1.val,p.2.val⟩ else none

/-- Fix the random tape and use the ordinary reservation state transitions. -/
def draft (sp : Profile) (x : Scalar) (p : Scalar × Scalar) (book : Book) :
    Move → Event × Book
  | .publish => publish book (supplied x p)
  | .bind h ctx j msg => bindPair sp book h ctx j msg
  | .sign h m pairs =>
    match book[h]? with
    | some (.ready t) =>
      release book h t.group.pk m (attempt sp (some t) x.val m pairs).2
    | _ => (.rejected,book)

/-- The public interpreter asks for a share only at a ready handle.
    The checked oracle accounts for invalid messages and peer pairs. -/
def stepPublic {α : Type} (sp : Profile) (pk : Bytes) (pairs : Fin q → Point × Point)
    (i : Fin q) (b : Public q) (cmd : Move)
    (next : Event → Public q → OracleComp ((Fin q × OMDL.SigningRequest) →ₒ Option Bytes) α) :
    OracleComp ((Fin q × OMDL.SigningRequest) →ₒ Option Bytes) α :=
  match cmd with
  | .publish =>
    match raw (pairs i).1,raw (pairs i).2 with
    | some u,some v => next (.published b.length (u ++ v)) (b ++ [.pending i])
    | _,_ => next .rejected b
  | .bind h ctx j msg =>
    match b[h]?,build sp ctx with
    | some (.pending l),some g =>
      if g.keys[j]? = some pk then next .bound (b.set h (.ready l g j msg))
      else next .rejected (b.set h .spent)
    | _,_ => next .rejected b
  | .sign h m ps =>
    match b[h]? with
    | some (.ready l g j msg) => do
      let z ← OracleSpec.query (spec := (Fin q × OMDL.SigningRequest) →ₒ Option Bytes)
        (l,⟨g,j,msg,m,ps⟩)
      next (release [] h g.pk m z).1 (b.set h .spent)
    | _ => next .rejected b

private theorem real_query (sp : Profile) (x : Scalar) (i : Fin q) (mem : i ∈ live)
    (s : OMDL.SigningRequest) (cont : Option Bytes → OMDL.Checked.Requests q) :
    OMDL.Checked.real sp x uv
      (OracleSpec.query (spec := (Fin q × OMDL.SigningRequest) →ₒ Option Bytes)
        (i,s) >>= cont) live =
    OMDL.Checked.real sp x uv (cont (OMDL.Checked.answer sp x (uv i) s)) (live.erase i) := by
  simp only [OMDL.Checked.real,construct_query_bind,mem,ite_true]

private theorem claim_pending (pk : Bytes) (u v : Nat) (g : Roster) (j : Nat)
    (msg : Option Bytes) :
    (claim (some ⟨pk,u,v⟩) g j msg).2 =
      if g.keys[j]? = some pk then
        some ⟨u,v,pack (base u) ++ pack (base v),msg,g,j⟩
      else none := by
  by_cases key : g.keys[j]? = some pk <;> simp [claim,guard,key]

private theorem bind_exact (sp : Profile) (x : Scalar) (pk : Bytes)
    (ok : Valid pk uv k b live) (pairs : Fin q → Point × Point)
    (i : Fin q) (h : Nat) (ctx : Context) (j : Nat) (msg : Option Bytes)
    (next : Event → Public q → OMDL.Checked.Requests q) (rest : Event → Book → Scalar)
    (ih : ∀ e c avail, Valid pk uv k c avail →
      OMDL.Checked.real sp x uv (next e c) avail = rest e (c.map (unpackCell pk uv))) :
    let result := bindPair sp (b.map (unpackCell pk uv)) h ctx j msg
    OMDL.Checked.real sp x uv (stepPublic sp pk pairs i b (.bind h ctx j msg) next) live =
      rest result.1 result.2 := by
    dsimp only
    rw [stepPublic]
    unfold bindPair
    have again := ih .rejected b live ok
    generalize build sp ctx = groupOpt
    rw [List.getElem?_map]
    cases view : b[h]? with
    | none => exact again
    | some c =>
      cases c with
      | spent | ready => exact again
      | pending l =>
        have a : active b h l := by simp [active,view,owner]
        cases groupOpt with
        | none => exact again
        | some group =>
          by_cases key : group.keys[j]? = some pk
          · have v := ok.change h l a (.ready l group j msg) key (Or.inr rfl)
            simp only [Option.map_some,unpackCell,claim_pending,ite_eq_left key]
            rw [ih _ _ _ v,List.map_set,unpackCell]
          · have v := ok.change h l a .spent trivial (Or.inl rfl)
            simp only [Option.map_some,unpackCell,claim_pending,ite_eq_right key]
            rw [ih _ _ _ v,List.map_set,unpackCell]

private theorem step_exact (sp : Profile) (x : Scalar) (hx : x ≠ 0)
    (lt : k < q) (ok : Valid (pack (base x.val)) uv (k+1) b live) (cmd : Move)
    (next : Event → Public q → OMDL.Checked.Requests q) (rest : Event → Book → Scalar)
    (ih : ∀ e c avail, Valid (pack (base x.val)) uv k c avail →
      OMDL.Checked.real sp x uv (next e c) avail = rest e (c.map (unpackCell (pack (base x.val)) uv))) :
    let i : Fin q := ⟨k,lt⟩
    let result := draft sp x (uv i) (b.map (unpackCell (pack (base x.val)) uv)) cmd
    OMDL.Checked.real sp x uv
      (stepPublic sp (pack (base x.val)) (OMDL.publish ∘ uv) i b cmd next) live =
      rest result.1 result.2 := by
  intro i result
  dsimp only [result]
  have again := ih .rejected b live ok.skip
  cases cmd with
  | publish => as_aux_lemma =>
    have vanish : raw ((0 : Scalar) • generator) = none := by rw [zero_smul Scalar generator]; rfl
    by_cases hu : (uv i).1 = 0
    · simp [draft,supplied,publish,stepPublic,OMDL.publish,hu,vanish,again]
    by_cases hv : (uv i).2 = 0
    · simp [draft,supplied,publish,stepPublic,OMDL.publish,hv,vanish,generator_raw _ hu,again]
    simp only [stepPublic,Function.comp_apply,OMDL.publish,generator_raw _ hu,generator_raw _ hv,
      draft,supplied,hu,hv,ne_eq,not_false_eq_true,and_self,ite_true,publish,List.length_map]
    rw [ih _ _ _ (ok.add lt ⟨hu,hv⟩)]
    simp [unpackCell,i]
  | bind h ctx j msg =>
    rw [draft]
    exact bind_exact sp x (pack (base x.val)) ok.skip (OMDL.publish ∘ uv) i h ctx j msg
      next rest ih
  | sign h m ps => as_aux_lemma =>
    simp only [draft,stepPublic,List.getElem?_map]
    cases view : b[h]? with
    | none => simp [again]
    | some c =>
      cases c with
      | spent | pending => simp [unpackCell,again]
      | ready l g j msg =>
        have a : active b h l := by simp [active,view,owner]
        obtain ⟨_,mem,hu,hv⟩ := ok.past h l a
        have v := ok.skip.use h l a
        have key : g.keys[j]? = some (pack (base x.val)) := by
          exact ok.key _ (List.mem_iff_getElem?.mpr ⟨h,view⟩)
        rw [real_query sp x l mem]
        simp only [OMDL.Checked.answer,
          hx,hu,hv,or_self,ite_false,claim_pending,ite_eq_left key,Option.map_some,unpackCell,release]
        rw [ih _ _ _ v,List.map_set,unpackCell]

/-- Fix all other randomness. Each move can depend on the entire
    history, including rejected attempts and the bytes of every share. -/
structure Script where
  move : Log → Move
  finish : Log → Scalar

def requests (sp : Profile) (pk : Bytes) (pairs : Fin q → Point × Point) (a : Script) :
    (j : Nat) → j ≤ q → Log → Public q → OMDL.Checked.Requests q
  | 0, _, log, _ => pure (a.finish log)
  | j+1, lt, log, cells =>
    let cmd := a.move log
    stepPublic sp pk pairs ⟨j,lt⟩ cells cmd fun e next =>
      requests sp pk pairs a j (Nat.le_of_succ_le lt) ((cmd,e) :: log) next

def execute (sp : Profile) (x : Scalar) (uv : Tape q) (a : Script) :
    (j : Nat) → j ≤ q → Log → Book → Scalar
  | 0, _, log, _ => a.finish log
  | j+1, lt, log, book =>
    let cmd := a.move log
    let result := draft sp x (uv ⟨j,lt⟩) book cmd
    execute sp x uv a j (Nat.le_of_succ_le lt) ((cmd,result.1) :: log) result.2

private theorem requests_exact (sp : Profile) (x : Scalar) (hx : x ≠ 0)
    (a : Script) (k : Nat) (le : k ≤ q) (log : Log)
    (v : Valid (pack (base x.val)) uv k b live) :
    OMDL.Checked.real sp x uv
      (requests sp (pack (base x.val)) (OMDL.publish ∘ uv) a k le log b) live =
      execute sp x uv a k le log (b.map (unpackCell (pack (base x.val)) uv)) := by
  induction k generalizing log b live with
  | zero => rfl
  | succ k ih =>
    rw [requests,execute]
    exact step_exact sp x hx le v (a.move log) _
      (fun e book => execute sp x uv a k _ ((a.move log,e) :: log) book)
      (fun _ _ _ valid => ih _ _ valid)

/-- No private scalar is an input of the compiled peer. -/
def peer (sp : Profile) (a : Script) : OMDL.Checked.Peer q := fun X pairs =>
  requests sp ((raw X).getD #[]) pairs a q le_rfl [] []

theorem compile_exact (sp : Profile) (x : Scalar) (hx : x ≠ 0)
    (uv : Tape q) (a : Script) :
    OMDL.sign x uv
      (OMDL.Checked.translate sp (peer sp a) (x • generator) (OMDL.publish ∘ uv))
      (fun _ => .unused) = execute sp x uv a q le_rfl [] [] := by
  have start : Valid (pack (base x.val)) uv q [] Finset.univ := by
    constructor <;> simp [active]
  unfold OMDL.Checked.translate peer
  rw [generator_raw x hx,OMDL.Checked.compile_exact _ _ _ _ _ _ (fun _ _ => rfl)]
  exact requests_exact sp x hx a q le_rfl [] start

/-- Interpret both early nonce draws at their actual framed addresses. -/
def drawAt (sp : Profile) (x : Scalar) (seed : Bytes) : Scalar × Scalar :=
  let fields := [seed,be 66 x.val,pack (base x.val)]
  (hash sp (earlyLabel false) fields,hash sp (earlyLabel true) fields)

theorem supplied_eq_reserve (sp : Profile) (x : Scalar) (hx : x ≠ 0)
    (seed : Bytes) (size : seed.size = 32) :
    supplied x (drawAt sp x seed) = reserve sp x.val seed := by
  have pos : 0 < x.val := Nat.pos_of_ne_zero (by simpa using hx)
  have canon (label : String) (fields : List Bytes) :
      (↑(hash sp label fields) : Scalar).val = hash sp label fields := by
    rw [ZMod.val_natCast,hash,Nat.mod_mod]
  have nz (label : String) (fields : List Bytes) :
      (↑(hash sp label fields) : Scalar) ≠ 0 ↔ hash sp label fields ≠ 0 := by
    rw [← ZMod.val_ne_zero,canon]
  simp only [supplied,drawAt,nz,canon,reserve,pos,x.val_lt,size,and_self,guard_true,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  split
  · rename_i valid
    rw [guard,ite_eq_left valid]
    rfl
  · rename_i invalid
    rw [guard,ite_eq_right invalid]
    rfl

/-- The second script may depend on the first output. Both scripts
    start with empty books and share a tape. The solver keeps its equations. -/
structure ReplayScripts where
  first : Script
  second : Scalar → Script
  join : Scalar → Scalar → Scalar

def ReplayScripts.pair (a : ReplayScripts) (sp tp : Profile) :
    OMDL.TwoRuns.PeerPair q := fun X pairs =>
  ⟨peer sp a.first X pairs,fun d => peer tp (a.second d) X pairs,a.join⟩

def ReplayScripts.result (a : ReplayScripts) (sp tp : Profile)
    (x : Scalar) (uv : Tape q) :=
  let d := execute sp x uv a.first q le_rfl [] []
  a.join d (execute tp x uv (a.second d) q le_rfl [] [])

theorem pair_exact (a : ReplayScripts) (sp tp : Profile) (x : Scalar) (hx : x ≠ 0)
    (uv : Tape q) :
    (a.pair sp tp (x • generator) (OMDL.publish ∘ uv)).output sp tp x uv =
      a.result sp tp x uv := by
  have start : Valid (pack (base x.val)) uv q [] Finset.univ := by
    constructor <;> simp [active]
  simp only [ReplayScripts.pair,OMDL.TwoRuns.Pair.output,peer,generator_raw x hx,
    Option.getD_some,ReplayScripts.result]
  rw [requests_exact sp x hx a.first q le_rfl [] start]
  rw [requests_exact tp x hx _ q le_rfl [] start]
  rfl

open OMDL.Pools

/-- The same public key appears in all four histories. The first two
    histories share the left half of the tape and the others share the right. -/
def plan (a b : ReplayScripts) (s t u v : Profile) (join : Scalar → Scalar → Scalar) :
    OMDL.Pools.Plan q :=
  ⟨⟨s,t,a.pair s t⟩,⟨u,v,b.pair u v⟩,join⟩

theorem four_histories (a b : ReplayScripts) (s t u v : Profile)
    (join : Scalar → Scalar → Scalar) (x : Scalar) (hx : x ≠ 0)
    (uv : Tape (q+q)) (clean : (plan a b s t u v join).clean x uv) :
    (simulateQ (OMDL.logs (x • generator) (OMDL.publish ∘ uv))
      (OMDL.solver (plan a b s t u v join).run (x • generator) (OMDL.publish ∘ uv))).run =
      (x,List.ofFn uv) ↔
    join (a.result s t x (uv ∘ left q)) (b.result u v x (uv ∘ right q)) = x := by
  rw [solve_iff _ _ _ clean]
  exact iff_of_eq (congrArg (· = x)
    (congrArg₂ join (pair_exact a s t x hx (uv ∘ left q))
      (pair_exact b u v x hx (uv ∘ right q))))

end
end P521.Spec.Security.MuSig.Live.RawChallenge.Reservations.Bridge
