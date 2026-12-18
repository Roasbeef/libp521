import MuSigAGMNonceTape

/-!
The supplied experiment draws the key, nonce bytes and public player
independently. A second sampler can use all three to produce a profile,
seeds and player for the reservation game. Changing private nonce entries
preserves every public hash used by the signer and verifier.
-/
namespace P521.Spec.Security.MuSig.AGM.NonceTape

open SchnorrCurve OracleComp Live.RawChallenge.Reservations Bridge
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {q : Nat} {sp tp : Profile}

def address (id : String) (d : Forgery.Key) (seed : Seed) (second : Bool) : Bytes :=
  Security.query id 66 (earlyLabel second)
    [be 32 seed.val,be 66 d.val.val,pack (base d.val.val)]

structure PublicReads (sp tp : Profile) : Prop where
  digest : ∀ xs, derive sp 64 "musig/list" xs = derive tp 64 "musig/list" xs
  weight : ∀ xs, hash sp "musig/weight" xs = hash tp "musig/weight" xs
  binding : ∀ xs, hash sp "musig/binding" xs = hash tp "musig/binding" xs
  challenge : ∀ xs, shortChallenge sp xs = shortChallenge tp xs

/-- Domain separation suffices even for malformed payloads. -/
theorem public_of_private (d : Forgery.Key) (seeds : Fin q → Seed) (id : sp.id = tp.id)
    (away : ∀ x w, (∀ i b, x ≠ address tp.id d (seeds i) b) → sp.expand x w = tp.expand x w) :
    PublicReads sp tp := by
  have eq (w : Nat) (l : String) (xs : List Bytes) (short : (text l).size < 2^64)
      (fits : w < 2^64) (diff : ∀ b, l ≠ earlyLabel b) :
      derive sp w l xs = derive tp w l xs := by
    rw [derive_eq,derive_eq,id]
    apply away
    intro i b same
    exact diff b (domain_inj short (by cases b <;> decide) fits (by decide) same).1
  constructor
  · exact fun xs => eq _ _ xs (by decide) (by decide) (by intro b; cases b <;> decide)
  all_goals
    intro xs
    simp only [hash,shortChallenge]
    rw [eq _ _ xs (by decide) (by decide) (by intro b; cases b <;> decide)]

theorem PublicReads.build_eq (h : PublicReads sp tp) (ctx : Context) :
    build sp ctx = build tp ctx := by
  simp only [build,roster,h.digest,h.weight]

theorem PublicReads.draft_eq (h : PublicReads sp tp) (d : Forgery.Key)
    (uv : Scalar × Scalar) (book : Book) (cmd : Move) :
    draft sp d.val uv book cmd = draft tp d.val uv book cmd := by
  cases cmd with
  | publish => rfl
  | bind => simp only [draft,bindPair,h.build_eq]
  | sign => simp only [draft,attempt,share,prepare,h.binding,h.challenge]

theorem PublicReads.wins_eq (h : PublicReads sp tp) (pk : Bytes) (log : Log) (out : Output) :
    wins sp pk log out = wins tp pk log out := by
  simp only [wins,eligible,h.build_eq,verify,equation,h.challenge]

abbrev Draws (q : Nat) := Fin (q+q) → ChallengeDraw

def suppliedTape (u : Draws q) : Tape q := Single.pairs (Menu.weightsOf u)

def Replies (sp : Profile) (d : Forgery.Key) (seeds : Fin q → Seed) (u : Draws q) : Prop :=
  ∀ i b, sp.expand (address sp.id d (seeds i) b) 66 =
    (wideBytes (u (if b then Fin.natAdd q i else Fin.castAdd q i))).val

theorem Replies.tape_eq {d : Forgery.Key} {seeds : Fin q → Seed} {u : Draws q}
    (h : Replies sp d seeds u) : tape sp d seeds = suppliedTape u := by
  funext i
  apply Prod.ext
  · exact congrArg (fun bytes => ((num bytes % 2^521 % n : Nat) : Scalar)) (h i false)
  · exact congrArg (fun bytes => ((num bytes % 2^521 % n : Nat) : Scalar)) (h i true)

private theorem suffix (sp : Profile) (d : Forgery.Key) (uv : Tape q) (move : Log → Move)
    (k : Nat) (le : k ≤ q) (log : Log) (book : Book) :
    log <:+ Single.playLog sp d.val uv move k le log book := by
  induction k generalizing log book with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    rw [Single.playLog]
    exact (List.suffix_cons _ _).trans (ih _ _ _)

/-- A log is newest first. Check the peer's next move only at histories
    where it was called, and its submission only at the end. -/
def SamePeer (pk : Bytes) (a b : Single.Strategy q) (past : Log) : Prop :=
  (∀ log entry, entry :: log <:+ past → a.move pk log = b.move pk log) ∧
    a.submit pk past = b.submit pk past

theorem PublicReads.play_eq (h : PublicReads sp tp) (d : Forgery.Key) (uv : Tape q)
    (f g : Log → Move) (k : Nat) (le : k ≤ q) (log : Log) (book : Book)
    (same : ∀ l e, e :: l <:+ Single.playLog sp d.val uv f k le log book → f l = g l) :
    Single.playLog sp d.val uv f k le log book = Single.playLog tp d.val uv g k le log book := by
  induction k generalizing log book with
  | zero => rfl
  | succ k ih =>
    rw [Single.playLog] at same
    have cmd := same log _ (suffix sp d uv f k _ _ _)
    rw [Single.playLog,Single.playLog,← cmd,← h.draft_eq d]
    exact ih _ _ _ same

structure Reference (q : Nat) where
  key : Forgery.Key
  draws : Draws q
  profile : Profile
  peer : Single.Strategy q

structure Real (q : Nat) where
  profile : Profile
  seeds : Fin q → Seed
  peer : Single.Strategy q

def Matched (r : Reference q) (s : Real q) : Prop :=
  let pk := pack (base r.key.val.val)
  let log := play s.profile r.key s.seeds (s.peer.move pk) q le_rfl [] []
  Replies s.profile r.key s.seeds r.draws ∧ PublicReads s.profile r.profile ∧
    SamePeer pk s.peer r.peer log

theorem Matched.win {r : Reference q} {s : Real q} (ok : Matched r s)
    (won : Win s.profile r.key s.seeds s.peer) :
    Single.Win r.profile r.key (suppliedTape r.draws) r.peer := by
  obtain ⟨replies,pub,moves,submit⟩ := ok
  have win := (win_iff _ _ _ _).mp won
  rw [play_eq] at moves submit
  unfold Single.Win at win ⊢
  let pk := pack (base r.key.val.val)
  have log := pub.play_eq r.key (tape s.profile r.key s.seeds)
    (s.peer.move pk) (r.peer.move pk) q le_rfl [] [] moves
  dsimp only [pk] at log
  rw [← replies.tape_eq]
  dsimp only
  rw [← log,← submit,← pub.wins_eq]
  exact win

def reference (coins : ProbComp (Profile × Single.Strategy q)) : ProbComp (Reference q) := do
  let u ← Menu.rawWeights (q+q)
  let d ← Single.keyDraw
  let p ← coins
  return ⟨d,u,p.1,p.2⟩

def joint (coins : ProbComp (Profile × Single.Strategy q))
    (sample : Reference q → ProbComp (Real q)) : ProbComp (Reference q × Real q) := do
  let r ← reference coins
  let s ← sample r
  return (r,s)

private theorem marginal (coins : ProbComp (Profile × Single.Strategy q))
    (sample : Reference q → ProbComp (Real q)) :
    Pr{let (r,_) ← joint coins sample}[
      Single.Win r.profile r.key (suppliedTape r.draws) r.peer] =
    Pr{let (d,uv,tp,b) ← WeightFork.reducedDraw (q+q) >>= Single.experiment coins}[
      Single.Win tp d uv b] := by
  have keep : Prod.fst <$> joint coins sample =ᵈ reference coins := by
    simp only [joint,map_bind,map_pure]
    refine (EvalDistEq.bind_right (reference coins) (g := fun r => pure r) ?_).trans ?_
    · intro r
      rw [← map_eq_pure_bind]
      exact EvalDistEq.map_const _ _
    rw [bind_pure]
  have h := keep.prEvent_eq (fun r => Single.Win r.profile r.key (suppliedTape r.draws) r.peer)
  rw [prEvent_map] at h
  refine h.trans ?_
  simp only [reference,Menu.rawWeights,WeightFork.reducedDraw,Single.experiment,bind_map_left,
    map_bind,map_pure,suppliedTape]
  rfl

/-- Only a mismatch on a winning reservation path contributes to the error. -/
theorem comparison (coins : ProbComp (Profile × Single.Strategy q))
    (sample : Reference q → ProbComp (Real q)) :
    let ideal := WeightFork.draw (q+q) >>= Single.experiment coins
    let game := joint coins sample
    Pr{let (r,s) ← game}[Win s.profile r.key s.seeds s.peer] ≤
      Pr{let (d,uv,tp,b) ← ideal}[Single.Solved tp d uv b] +
      Pr{let (d,uv,tp,b) ← ideal}[Single.Win tp d uv b ∧ ¬ Single.fullRank tp d uv b] +
      ↑(2*q) * drawEpsilon +
      Pr{let (r,s) ← game}[Win s.profile r.key s.seeds s.peer ∧ ¬ Matched r s] := by
  intro ideal game
  refine le_trans ?_ (add_le_add (Single.reduced_game_bound coins) le_rfl)
  rw [← marginal coins sample]
  refine le_trans ?_ (prEvent_or_le game _ _)
  apply prEvent_mono
  rintro ⟨r,s⟩ won
  by_cases ok : Matched r s
  · exact Or.inl (ok.win won)
  exact Or.inr ⟨won,ok⟩

theorem address_injective (id : String) (d : Forgery.Key) {seeds : Fin q → Seed}
    (distinct : Function.Injective seeds) :
    Function.Injective (fun p : Fin q × Bool => address id d (seeds p.1) p.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ same
  have short (a : Bool) : (text (earlyLabel a)).size < 2^64 := by cases a <;> decide
  have fits (u : Seed) : ∀ x ∈ [be 32 u.val,be 66 d.val.val,pack (base d.val.val)],
      x.size < 2^64 := by
    intro x mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [pack,be]
  obtain ⟨label,_,parts⟩ := query_inj (short b) (short c) (by decide) (by decide)
    (fits (seeds i)) (fits (seeds j)) same
  have seed := congrArg num (List.cons.inj parts).1
  rw [Triple.num_be _ _ (seeds i).isLt,Triple.num_be _ _ (seeds j).isLt] at seed
  have slot : b = c := by cases b <;> cases c <;> first | rfl | contradiction
  exact Prod.ext (distinct (Fin.ext seed)) slot

/-- Replace only the first 66 bytes at the two early addresses per move. -/
def program (r : Reference q) (seeds : Fin q → Seed) : Profile := by
  classical
  exact ⟨r.profile.id,fun x w =>
    if h : ∃ p : Fin q × Bool, address r.profile.id r.key (seeds p.1) p.2 = x then
      let p := h.choose
      let u := r.draws (if p.2 then Fin.natAdd q p.1 else Fin.castAdd q p.1)
      (wideBytes u).val.extract 0 w ++ (r.profile.expand x w).extract 66 w
    else r.profile.expand x w⟩

def programmed (r : Reference q) (seeds : Fin q → Seed) : Real q :=
  ⟨program r seeds,seeds,r.peer⟩

theorem programmed_matched (r : Reference q) (seeds : Fin q → Seed)
    (distinct : Function.Injective seeds) : Matched r (programmed r seeds) := by
  refine ⟨?_,public_of_private r.key seeds rfl ?_,fun _ _ _ => rfl,rfl⟩
  · change Replies (program r seeds) r.key seeds r.draws
    intro i b
    have hit : ∃ p : Fin q × Bool, address r.profile.id r.key (seeds p.1) p.2 =
        address r.profile.id r.key (seeds i) b := ⟨(i,b),rfl⟩
    have eq : hit.choose = (i,b) := address_injective r.profile.id r.key distinct hit.choose_spec
    have size (u : ChallengeDraw) : (wideBytes u).val.size ≤ 66 := (wideBytes u).property.le
    simp only [program,dite_eq_left hit,eq,Array.extract_eq_empty_of_le (min_le_left 66 _),
      Array.append_empty,Array.extract_eq_self_of_le (size _)]
  intro x w miss
  have away : ¬ ∃ p : Fin q × Bool, address r.profile.id r.key (seeds p.1) p.2 = x :=
    fun ⟨p,h⟩ => miss p.1 p.2 h.symm
  simp only [programmed,program,dite_eq_right away]

/-- For this explicit programming experiment, only a repeated seed
    can prevent matching. Its relation to a shared random oracle still
    depends on how the real peer obtains its oracle replies. -/
theorem programmed_bound (coins : ProbComp (Profile × Single.Strategy q))
    (seeds : ProbComp (Fin q → Seed)) :
    let ideal := WeightFork.draw (q+q) >>= Single.experiment coins
    let game := joint coins (fun r => programmed r <$> seeds)
    Pr{let (r,s) ← game}[Win s.profile r.key s.seeds s.peer] ≤
      Pr{let (d,uv,tp,b) ← ideal}[Single.Solved tp d uv b] +
      Pr{let (d,uv,tp,b) ← ideal}[Single.Win tp d uv b ∧ ¬ Single.fullRank tp d uv b] +
      ↑(2*q) * drawEpsilon +
      Pr{let u ← seeds}[¬ Function.Injective u] := by
  intro ideal game
  refine (comparison coins _).trans (add_le_add le_rfl ?_)
  unfold joint
  refine prEvent_bind_le_of_forall_le _ _ _ fun r => ?_
  rw [bind_map_left,← map_eq_pure_bind,prEvent_map]
  apply prEvent_mono
  exact fun u h distinct => h.2 (programmed_matched r u distinct)

open SampleableType

local instance (q : Nat) : SampleableType (Fin q → Seed) := SampleableType.ofFintype _

def seedDraw (q : Nat) : ProbComp (Fin q → Seed) := $ᵗ (Fin q → Seed)

private theorem repeat_pair (i j : Fin q) (lt : i < j) :
    Pr{let u ← seedDraw q}[u i = u j] ≤ (↑(256^32 : Nat) : ℝ≥0∞)⁻¹ := by
  let swap := fun t : (Fin q → Seed) × Seed => (Function.update t.1 i t.2,t.1 i)
  have perm : Function.Bijective swap := by
    apply Function.Involutive.bijective
    rintro ⟨u,a⟩
    simp [swap]
  unfold seedDraw
  rw [← prEvent_uniformSample_fst (β := Seed) (fun u : Fin q → Seed => u i = u j),
    ← prEvent_uniformSample_comp_of_bijective perm]
  refine prEvent_uniformSample_prod_le_of_forall_fst _ fun u => ?_
  simp only [swap,Function.update_self,Function.update_of_ne lt.ne',
    prEvent_uniformSample_eq_singleton,Seed,Fintype.card_fin,le_refl]

/-- Count each unordered pair of move indices once, even if neither
    move publishes a nonce. -/
theorem seed_bound (q : Nat) :
    Pr{let u ← seedDraw q}[¬ Function.Injective u] ≤
      ↑(q.choose 2) * (↑(256^32 : Nat) : ℝ≥0∞)⁻¹ := by
  let I := {ij : Fin q × Fin q // ij.1 < ij.2}
  have card : Fintype.card I = q.choose 2 := by
    rw [Fintype.card_subtype,Fintype.card_product_filter_lt,Fintype.card_fin]
  rw [← card]
  refine le_trans ?_ (prEvent_exists_le_card_mul (seedDraw q) (fun p : I => fun u =>
    u p.val.1 = u p.val.2) (fun p => repeat_pair _ _ p.property))
  apply prEvent_mono
  intro u bad
  by_contra none
  apply bad
  intro i j eq
  rcases lt_trichotomy i j with lt | same | gt
  · exact (none ⟨⟨(i,j),lt⟩,eq⟩).elim
  · exact same
  exact (none ⟨⟨(j,i),gt⟩,eq.symm⟩).elim


end
end P521.Spec.Security.MuSig.AGM.NonceTape
