import MuSigIssued
import MuSigAdaptiveBound
import SessionExact

/-!
Follow an honest signer's handles from the public history alone. The
strategy determines each command from the preceding replies. A start
publishes the pair and fixes its roster slot. Every finish consumes the
handle, including a failed attempt. No seed or secret scalar is in the
public record.
-/
namespace P521.Spec.Security.MuSig

open OracleComp SchnorrCurve

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

abbrev Handles := List (Option Issued)

/-- A rejected start allocates nothing. A finish clears an existing
    entry before a subsequent command can use the handle. -/
def updateHandles (slots : Handles) : Command → Reply → Handles
  | .begin g i bound, .began _ pair => slots ++ [some ⟨g,i,bound,pair⟩]
  | .finish h _ _, _ => slots.set h none
  | .probe _ _ _, _ => slots
  | .begin _ _ _, _ => slots

def handles (a : Strategy) : List Reply → Handles
  | [] => []
  | r :: past => updateHandles (handles a past) (a past) r

/-- This checks the origin of successful shares. In particular, rejection
    carries no reason, and we do not check the contents of probe replies. -/
def Allowed (sp : Profile) (pk : Bytes) (slots : Handles) : Command → Reply → Prop
  | .begin g i _, .began h _ => h = slots.length ∧ g.keys[i]? = some pk
  | .finish h m pairs, .finished z =>
      ∃ t, slots[h]? = some (some t) ∧ t.Checked sp pk m pairs z
  | .probe _ _ _, .answer _ => True
  | .begin _ _ _, .rejected | .finish _ _ _, .rejected => True
  | _, _ => False

def Authorized (sp : Profile) (pk : Bytes) (a : Strategy) : List Reply → Prop
  | [] => True
  | r :: past => Authorized sp pk a past ∧ Allowed sp pk (handles a past) (a past) r

private def publicPart (t : Secrets) : Issued :=
  ⟨t.group,t.position,t.message,t.pair⟩

private def publicHandles (st : State) : Handles :=
  st.handles.map (Option.map publicPart)

private theorem passed {p : Prop} [Decidable p] {u : Unit}
    (ok : (guard p : Option Unit) = some u) : p := by
  by_contra h
  simp [guard,h] at ok

private theorem checked_share (sp : Profile) (d : Nat) (t : Secrets) (m : Bytes)
    (pairs : List Bytes) (z : Bytes) (ok : share sp t d m pairs = some z) :
    (publicPart t).Checked sp (pack (base d)) m pairs z := by
  unfold share at ok
  obtain ⟨_,msg,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,slot,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,key,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,prep,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨w,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨s,accepted,out⟩ := Option.bind_eq_some_iff.mp rest
  rw [← Option.some.inj out]
  refine ⟨(passed key).2.2,passed msg,passed slot,r,prep,?_⟩
  rw [← (checkShare_value _ _ _ _ _ accepted).2.2]
  exact accepted

-- A cache hit and a fresh draw may return different bytes. Both
-- algorithms attach the same public session fields to the secrets.
private theorem nonce_origin (nonce : NonceAlgorithm) (game : nonce = run ∨ nonce = fresh)
    (sp : Profile) (s : Session) (valid : s.valid) (c : Cache) (t : Secrets) (out : Cache)
    (mem : (some t,out) ∈ support (nonce sp s c)) :
    publicPart t = ⟨s.group,s.index,s.message,t.pair⟩ := by
  have draws : ∃ x y, sampled s x y = some t := by
    rcases game with rfl | rfl
    · rw [run_eq_replacement _ _ _ valid] at mem
      unfold replacement at mem
      obtain ⟨x,_,rest⟩ := mem_support_bind_peel _ _ mem
      obtain ⟨y,_,last⟩ := mem_support_bind_peel _ _ rest
      exact ⟨x,y,(Prod.mk.inj (eq_of_mem_support_pure _ last)).1.symm⟩
    · unfold fresh at mem
      obtain ⟨x,_,rest⟩ := mem_support_bind_peel _ _ mem
      obtain ⟨y,_,last⟩ := mem_support_bind_peel _ _ rest
      exact ⟨x,y,(Prod.mk.inj (eq_of_mem_support_pure _ last)).1.symm⟩
  obtain ⟨x,y,eq⟩ := draws
  unfold sampled at eq
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp eq
  rw [← Option.some.inj result]
  rfl

private theorem check_step (nonce : NonceAlgorithm) (game : nonce = run ∨ nonce = fresh)
    (sp : Profile) (d : Nat) (cmd : Command) (st : State) (z : Reply × State)
    (mem : z ∈ support (step nonce sp d cmd st)) :
    Allowed sp (pack (base d)) (publicHandles st) cmd z.1 ∧
      updateHandles (publicHandles st) cmd z.1 = publicHandles z.2 := by
  cases cmd with
  | probe mode j fields =>
    obtain ⟨⟨x,t⟩,_,rest⟩ := mem_support_bind_peel _ _ mem
    rw [eq_of_mem_support_pure _ rest]
    exact ⟨trivial,rfl⟩
  | finish h m pairs =>
    rw [eq_of_mem_support_pure _ mem]
    refine ⟨?_,?_⟩
    · cases result : (attempt sp (st.handles[h]?.join) d m pairs).2 with
      | none => exact trivial
      | some z =>
        obtain ⟨t,atHandle,signed⟩ := Option.bind_eq_some_iff.mp result
        have live : st.handles[h]? = some (some t) := by
          cases hit : st.handles[h]? <;> simp [hit] at atHandle ⊢
          exact atHandle
        exact ⟨publicPart t,by simp [publicHandles,live],checked_share sp d t m pairs z signed⟩
    · simp only [updateHandles,State.consume,publicHandles,List.map_set]
      rfl
  | begin g i bound =>
    simp only [step] at mem
    split at mem
    · rw [eq_of_mem_support_pure _ mem]
      exact ⟨trivial,rfl⟩
    · split at mem
      · rename_i valid
        obtain ⟨⟨out,c⟩,made,rest⟩ := mem_support_bind_peel _ _ mem
        cases out with
        | none =>
          rw [eq_of_mem_support_pure _ rest]
          exact ⟨trivial,rfl⟩
        | some t =>
          have origin := nonce_origin nonce game sp _ valid _ t c made
          rw [eq_of_mem_support_pure _ rest]
          refine ⟨⟨by simp [publicHandles],valid.2⟩,?_⟩
          simp only [updateHandles,publicHandles,List.map_append,List.map_cons,List.map_nil,
            Option.map_some,origin]
      · rw [eq_of_mem_support_pure _ mem]
        exact ⟨trivial,rfl⟩

private theorem next_handle (nonce : NonceAlgorithm) (game : nonce = run ∨ nonce = fresh)
    (sp : Profile) (d : Nat) (a : Strategy) (past : List Reply) (st : State)
    (valid : Authorized sp (pack (base d)) a past) (same : handles a past = publicHandles st)
    (r : Reply) (next : State) (mem : (r,next) ∈ support (step nonce sp d (a past) st)) :
    Authorized sp (pack (base d)) a (r :: past) ∧ handles a (r :: past) = publicHandles next := by
  obtain ⟨ok,update⟩ := check_step nonce game sp d _ _ _ mem
  rw [Authorized,handles,same]
  exact ⟨⟨valid,ok⟩,update⟩

/-- For any seed tape the public handle list recovers exactly the
    occupied slots, including earlier sessions left open by the caller. -/
theorem play_handles (nonce : NonceAlgorithm) (game : nonce = run ∨ nonce = fresh)
    (sp : Profile) (d : Nat) (a : Strategy) (steps : Nat) (tape : List Seed)
    (z : List Reply × State)
    (mem : z ∈ support (play nonce sp d a steps [] ⟨∅,tape,[]⟩)) :
    Authorized sp (pack (base d)) a z.1 ∧
    handles a z.1 = z.2.handles.map (Option.map fun t => ⟨t.group,t.position,t.message,t.pair⟩) := by
  suffices ∀ past st, Authorized sp (pack (base d)) a past → handles a past = publicHandles st →
      z ∈ support (play nonce sp d a steps past st) →
      Authorized sp (pack (base d)) a z.1 ∧ handles a z.1 = publicHandles z.2 from
    this [] ⟨∅,tape,[]⟩ trivial rfl mem
  clear mem
  induction steps with
  | zero =>
    intro past st valid same hz
    rw [eq_of_mem_support_pure _ hz]
    exact ⟨valid,same⟩
  | succ n ih =>
    intro past st valid same hz
    obtain ⟨⟨r,next⟩,one,rest⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨ok,update⟩ := next_handle nonce game sp d a past st valid same r next one
    exact ih _ _ ok update rest

/-- The public game draws a seed after each adaptive choice. The
    conclusion holds on the entire support, even on a prior hit. -/
theorem transcript_authorized (nonce : NonceAlgorithm) (game : nonce = run ∨ nonce = fresh)
    (sp : Profile) (d : Nat) (a : Strategy) (steps : Nat) (history : List Reply)
    (mem : history ∈ support (transcript nonce sp d a steps [] ⟨∅,[],[]⟩)) :
    Authorized sp (pack (base d)) a history := by
  suffices ∀ past st, Authorized sp (pack (base d)) a past → handles a past = publicHandles st →
      history ∈ support (transcript nonce sp d a steps past st) →
      Authorized sp (pack (base d)) a history from
    this [] ⟨∅,[],[]⟩ trivial rfl mem
  clear mem
  induction steps with
  | zero =>
    intro past st valid _ hz
    rwa [eq_of_mem_support_pure _ hz]
  | succ n ih =>
    intro past st valid same hz
    obtain ⟨u,_,draw⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨⟨r,next⟩,one,rest⟩ := mem_support_bind_peel _ _ draw
    obtain ⟨ok,update⟩ := next_handle nonce game sp d a past {st with seeds := [u]}
      valid same r next one
    exact ih _ _ ok update rest

/-- There was a matching Begin and no later Finish of this handle.
    A finish on another handle can occur between these two calls. -/
inductive Pending (a : Strategy) (h : Nat) (t : Issued) : List Reply → Prop
  | issued (past : List Reply) (cmd : a past = .begin t.group t.slot t.bound)
      (index : h = (handles a past).length) : Pending a h t (.began h t.pair :: past)
  | keep (r : Reply) (past : List Reply) (active : Pending a h t past)
      (other : ∀ m pairs, a past ≠ .finish h m pairs) : Pending a h t (r :: past)

private theorem active_origin (sp : Profile) (pk : Bytes) (a : Strategy)
    (history : List Reply) (valid : Authorized sp pk a history) (h : Nat) (t : Issued)
    (live : (handles a history)[h]? = some (some t)) : Pending a h t history := by
  induction history with
  | nil => simp [handles] at live
  | cons r past ih =>
    rw [Authorized] at valid
    obtain ⟨earlier,stepOK⟩ := valid
    rw [handles] at live
    cases cmd : a past with
    | finish j m pairs =>
      rw [cmd,updateHandles] at live
      by_cases eq : j = h
      · subst j
        simp [List.getElem?_set] at live
      rw [List.getElem?_set_ne eq] at live
      exact .keep r past (ih earlier live) (by simp [cmd,eq])
    | probe mode j xs =>
      rw [cmd,updateHandles] at live
      exact .keep r past (ih earlier live) (by simp [cmd])
    | begin g i bound =>
      rw [cmd] at live stepOK
      cases r with
      | rejected =>
        exact .keep _ past (ih earlier live) (by simp [cmd])
      | began k pair =>
        rw [updateHandles] at live
        by_cases old : h < (handles a past).length
        · rw [List.getElem?_append_left old] at live
          exact .keep _ past (ih earlier live) (by simp [cmd])
        rw [List.getElem?_append_right (by omega)] at live
        have endpos : h = (handles a past).length := by
          have lt := List.getElem?_eq_some_iff.mp live |>.choose
          simp only [List.length_singleton] at lt
          omega
        rw [Allowed] at stepOK
        rw [endpos,Nat.sub_self] at live
        simp only [List.getElem?_cons_zero,Option.some.injEq] at live
        rw [stepOK.1,endpos,← live]
        exact .issued past cmd rfl
      | finished | answer => contradiction

private theorem prior {sp : Profile} {pk : Bytes} {a : Strategy}
    (later past : List Reply) (ok : Authorized sp pk a (later ++ past)) :
    Authorized sp pk a past := by
  induction later with
  | nil => exact ok
  | cons r rest ih =>
    rw [List.cons_append,Authorized] at ok
    exact ih ok.1

/-- Select any successful reply, even if the caller has since made
    further requests. Its pair was issued by a matching earlier Begin
    and the scalar passed the share check at that same roster slot. -/
theorem Authorized.share {sp : Profile} {pk : Bytes} {a : Strategy}
    {later past : List Reply} {z : Bytes}
    (ok : Authorized sp pk a (later ++ .finished z :: past)) :
    ∃ h m pairs t, a past = .finish h m pairs ∧ (handles a past)[h]? = some (some t) ∧
      Pending a h t past ∧ t.Checked sp pk m pairs z := by
  have good := prior later _ ok
  rw [Authorized] at good
  obtain ⟨valid,allowed⟩ := good
  cases cmd : a past with
  | begin | probe => rw [cmd] at allowed; contradiction
  | finish h m pairs =>
    rw [cmd,Allowed] at allowed
    obtain ⟨t,live,checked⟩ := allowed
    exact ⟨h,m,pairs,t,rfl,live,active_origin sp pk a past valid h t live,checked⟩

-- Once a handle has existed, new entries can only appear after it.
private theorem still_spent (a : Strategy) (later past : List Reply) (h : Nat)
    (spent : (handles a past)[h]? = some none) :
    (handles a (later ++ past))[h]? = some none := by
  induction later with
  | nil => exact spent
  | cons r rest ih =>
    rw [List.cons_append,handles]
    have lt := List.getElem?_eq_some_iff.mp ih |>.choose
    cases a (rest ++ past) with
    | probe => exact ih
    | begin =>
      cases r <;> try exact ih
      rw [updateHandles,List.getElem?_append_left lt]
      exact ih
    | finish j m pairs =>
      rw [updateHandles]
      by_cases eq : j = h
      · subst j
        exact List.getElem?_set_self lt
      rwa [List.getElem?_set_ne eq]

/-- A failed first attempt also consumes an allocated handle. An
    out-of-range attempt cannot reserve a future slot. -/
theorem Authorized.retry {sp : Profile} {pk : Bytes} {a : Strategy}
    {between past : List Reply} {first second : Reply} {h : Nat} {m m' : Bytes}
    {pairs pairs' : List Bytes}
    (ok : Authorized sp pk a (second :: (between ++ first :: past)))
    (allocated : h < (handles a past).length) (one : a past = .finish h m pairs)
    (two : a (between ++ first :: past) = .finish h m' pairs') :
    second = .rejected := by
  have spent : (handles a (first :: past))[h]? = some none := by
    rw [handles,one,updateHandles]
    exact List.getElem?_set_self allocated
  have gone := still_spent a between _ h spent
  rw [Authorized,two] at ok
  obtain ⟨_,ok⟩ := ok
  cases second with
  | rejected => rfl
  | began | answer => contradiction
  | finished z =>
    obtain ⟨_,live,_⟩ := ok
    rw [gone] at live
    cases Option.some.inj live

/-- Recover the share equation before any peer has supplied a share.
    The caller supplies the strategy and the replies preceding Finish. -/
def readShare (sp : Profile) (a : Strategy) (past : List Reply) (z : Bytes) :
    Option ShareRow := do
  let .finish h m pairs := a past | none
  let t ← (handles a past)[h]?.join
  let r ← prepare sp t.group m pairs
  return ⟨t.group,r,t.slot,z⟩

/-- The draft's checked share and its group equation refer to
    the same handle, the same issued bytes and the same roster slot. -/
theorem Authorized.equation {sp : Profile} {pk : Bytes} {a : Strategy}
    {later past : List Reply} {z : Bytes}
    (ok : Authorized sp pk a (later ++ .finished z :: past)) :
    ∃ h m pairs t row p u v, a past = .finish h m pairs ∧ Pending a h t past ∧
      readShare sp a past z = some row ∧ row.group = t.group ∧ row.slot = t.slot ∧
      row.raw = z ∧ prepare sp t.group m pairs = some row.round ∧
      unpack pk = some (affinePoint p) ∧
      unpack (t.pair.extract 0 66) = some (affinePoint u) ∧
      unpack (t.pair.extract 66 132) = some (affinePoint v) ∧
      row.accepts p u v ∧
      row.value • generator = u + row.binding • v + row.coefficient • p := by
  obtain ⟨h,m,pairs,t,cmd,live,pending,check⟩ := ok.share
  obtain ⟨r,p,u,v,prep,key,first,second,accept⟩ := Issued.accepts check
  refine ⟨h,m,pairs,t,⟨t.group,r,t.slot,z⟩,p,u,v,cmd,pending,?_,rfl,rfl,rfl,prep,key,
    first,second,accept,ShareRow.equation accept⟩
  simp [readShare,cmd,live,prep]

/-- A successful local session trace satisfies the same public check.
    Both nonce modes use the captured signer position. -/
theorem session_checked (sp : Profile) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (m pair z : Bytes) (pairs shares : List Bytes) (sig : Bytes)
    (trace : Triple.sessionTrace sp g i sk fresh bound m pair z pairs shares sig) :
    (Issued.mk g i bound pair).Checked sp (pack (base (num sk))) m pairs z := by
  obtain ⟨_,⟨t,started,_,signed⟩,_⟩ := Triple.session_exact _ _ _ _ _ _ _ _ _ _ _ _ trace
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,init,_⟩ := trace
  rw [Triple.start_exact _ _ _ _ _ _ _ _ _ init,Option.map_some] at started
  obtain rfl := Option.some.inj started.symm
  exact checked_share sp (num sk) _ m pairs z (congrArg Prod.snd signed)

/-- If the caller builds its rosters from ordered keys, the same
    reconstruction succeeds for every outstanding handle. -/
theorem Pending.roster {sp : Profile} {a : Strategy} {h : Nat} {t : Issued}
    {past : List Reply} (active : Pending a h t past)
    (built : ∀ history g i bound, a history = .begin g i bound →
      Spec.roster sp g.keys = some g) :
    Spec.roster sp t.group.keys = some t.group := by
  induction active with
  | issued past cmd _ => exact built _ _ _ _ cmd
  | keep _ _ _ _ ih => exact ih

/-- Add a local pair and share to any compatible public history.
    Registering peer pairs occurs between the two commands in Go.
    The game receives the complete pair list at Finish. -/
theorem session_authorized (sp : Profile) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (m pair z : Bytes) (pairs shares : List Bytes) (sig : Bytes)
    (trace : Triple.sessionTrace sp g i sk fresh bound m pair z pairs shares sig)
    (a : Strategy) (past : List Reply) (h : Nat) (next : h = (handles a past).length)
    (valid : Authorized sp (pack (base (num sk))) a past)
    (beginCmd : a past = .begin g i bound)
    (finishCmd : a (.began h pair :: past) = .finish h m pairs) :
    Authorized sp (pack (base (num sk))) a (.finished z :: .began h pair :: past) ∧
    handles a (.finished z :: .began h pair :: past) = handles a past ++ [none] := by
  have ok := session_checked _ _ _ _ _ _ _ _ _ _ _ _ trace
  rw [Authorized,Authorized,handles,handles,finishCmd,beginCmd,updateHandles,updateHandles]
  refine ⟨⟨⟨valid,next,ok.1⟩,⟨⟨g,i,bound,pair⟩,?_,ok⟩⟩,?_⟩
  · rw [next,List.getElem?_append_right (le_refl _),Nat.sub_self]
    rfl
  · rw [handles,beginCmd,updateHandles,next,List.set_append_right _ _ (le_refl _),Nat.sub_self]
    rfl

end P521.Spec.Security.MuSig
