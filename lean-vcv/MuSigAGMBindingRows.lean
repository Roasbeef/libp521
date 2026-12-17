import MuSigAGMStages

/-!
A signing row comes from a successful request. Its binding input
contains two aggregate nonce points, the aggregate key and the message.
The signer weight comes from a separate roster lookup.
-/
namespace P521.Spec.Security.MuSig.AGM

open OMDL SchnorrCurve
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

structure BindingRow (sp : Profile) where
  request : SigningRequest
  X : Point
  pair : Point × Point
  coeff : Coeff
  accepted : request.coefficients sp X pair = some coeff

namespace BindingRow

variable {sp : Profile} {m q : Nat}

private theorem success (r : BindingRow sp) :
    ∃ t w, prepare sp r.request.group r.request.msg r.request.pairs = some t ∧
      r.request.group.weights[r.request.slot]? = some w ∧
      r.coeff = ⟨t.binding,t.challenge*w⟩ := by
  have ok := r.accepted
  unfold SigningRequest.coefficients at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,t,prep,w,wt,out⟩ := ok
  exact ⟨t,w,prep,wt,(Option.some.inj out).symm⟩

def round (r : BindingRow sp) : Round := r.success.choose

def weight (r : BindingRow sp) : Scalar := r.success.choose_spec.choose

theorem prepared (r : BindingRow sp) :
    prepare sp r.request.group r.request.msg r.request.pairs = some r.round :=
  r.success.choose_spec.choose_spec.1

theorem weight_eq (r : BindingRow sp) :
    r.weight = ((r.request.group.weights[r.request.slot]?).getD 0 : Nat) := by
  rw [r.success.choose_spec.choose_spec.2.1]
  rfl

def first (r : BindingRow sp) := plus (r.round.pairs.map Prod.fst)
def second (r : BindingRow sp) := plus (r.round.pairs.map Prod.snd)

def address (r : BindingRow sp) : Bytes :=
  query sp.id 66 "musig/binding"
    [pack r.first,pack r.second,r.request.group.pk,r.request.msg]

private theorem fields (r : BindingRow sp) :
    r.round.binding = num (sp.expand r.address 66) % n ∧
    r.round.nonce = plus [r.first,times r.round.binding r.second] ∧
    r.round.challenge = hash sp "schnorr/challenge"
      [pack r.round.nonce,r.request.group.pk,r.request.msg] := by
  have h := r.prepared
  unfold prepare at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  unfold address first second
  rw [← Option.some.inj h]
  exact ⟨rfl,rfl,rfl⟩

private theorem coeff_eq (r : BindingRow sp) :
    r.coeff = ⟨r.round.binding,(r.round.challenge : Scalar) * r.weight⟩ := by
  rw [r.success.choose_spec.choose_spec.2.2]
  simp only [round,weight]

theorem binding_eq (r : BindingRow sp) {u : ChallengeDraw}
    (reply : sp.expand r.address 66 = (wideBytes u).val) :
    r.coeff.b = reducedChallenge u := by
  rw [r.coeff_eq]
  change (r.round.binding : Scalar) = _
  rw [r.fields.1,reply]
  rfl

theorem weighted_eq (r : BindingRow sp) :
    r.coeff.ea = challenge sp r.request.group.pk r.request.msg (pack r.round.nonce) *
      r.weight := by
  rw [r.coeff_eq,r.fields.2.2]
  rfl

private theorem parsed_sums {xs : List Bytes} {ps : List (J × J)}
    (parsed : xs.mapM (fun pair => do
      guard (pair.size = 132)
      return (← unpack (pair.extract 0 66), ← unpack (pair.extract 66 132))) = some ps) :
    ∃ us vs : List Point, ps.map Prod.fst = us.map affinePoint ∧
      ps.map Prod.snd = vs.map affinePoint := by
  replace parsed := List.mapM_eq_some_iff_forall₂.mp parsed
  induction parsed with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons h _ ih =>
    obtain ⟨us,vs,hu,hv⟩ := ih
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,left,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,right,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,y,p,u⟩ := (unpack_sound _ _ left).2
    obtain ⟨z,w,q,v⟩ := (unpack_sound _ _ right).2
    refine ⟨.some x y p :: us,.some z w q :: vs,?_⟩
    rw [← Option.some.inj h,u,v]
    simp only [List.map_cons,hu,hv,affinePoint,and_self]

private theorem decode_sum (us : List Point) (nz : (plus (us.map affinePoint)).z ≠ 0) :
    unpack (pack (plus (us.map affinePoint))) = some (plus (us.map affinePoint)) := by
  rw [plus_correct] at nz ⊢
  cases e : us.sum with
  | zero => rw [e] at nz; exact (nz rfl).elim
  | some x y h => exact unpack_pack _ _ h

private theorem decoded (r : BindingRow sp) :
    unpack (pack r.first) = some r.first ∧ unpack (pack r.second) = some r.second := by
  have h := r.prepared
  unfold prepare at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ps,parsed,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,live,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨us,vs,hu,hv⟩ := parsed_sums parsed
  have nz : (plus (ps.map Prod.fst)).z ≠ 0 ∧ (plus (ps.map Prod.snd)).z ≠ 0 := by
    by_contra bad
    simp [guard,bad] at live
  unfold first second
  rw [← Option.some.inj h]
  change unpack (pack (plus (ps.map Prod.fst))) = some (plus (ps.map Prod.fst)) ∧
    unpack (pack (plus (ps.map Prod.snd))) = some (plus (ps.map Prod.snd))
  rw [hu,hv] at nz ⊢
  exact ⟨decode_sum us nz.1,decode_sum vs nz.2⟩

def Fits (r : BindingRow sp) : Prop :=
  r.request.group.pk.size < 2^64 ∧ r.request.msg.size < 2^64

/-- The binding input fixes the aggregate points even when two requests
    supplied different lists of nonce pairs. -/
theorem same_address {r s : BindingRow sp} (hr : r.Fits) (hs : s.Fits)
    (eq : r.address = s.address) :
    r.first = s.first ∧ r.second = s.second ∧ r.request.group.pk = s.request.group.pk ∧
      r.request.msg = s.request.msg := by
  have sizes (t : BindingRow sp) (fit : t.Fits) :
      ∀ x ∈ [pack t.first,pack t.second,t.request.group.pk,t.request.msg], x.size < 2^64 := by
    simpa [pack,be,Fits] using fit
  have parts := (query_inj (by decide) (by decide) (by decide) (by decide)
    (sizes r hr) (sizes s hs) eq).2.2
  simp only [List.cons.injEq,and_true] at parts
  obtain ⟨u,v,pk,msg⟩ := parts
  exact ⟨Option.some.inj (r.decoded.1.symm.trans ((congrArg unpack u).trans s.decoded.1)),
    Option.some.inj (r.decoded.2.symm.trans ((congrArg unpack v).trans s.decoded.2)),pk,msg⟩

theorem same_challenge {r s : BindingRow sp} (hr : r.Fits) (hs : s.Fits)
    (eq : r.address = s.address) : r.round.challenge = s.round.challenge := by
  obtain ⟨u,v,pk,msg⟩ := same_address hr hs eq
  rw [r.fields.2.2,s.fields.2.2,pk,msg,r.fields.2.1,s.fields.2.1,r.fields.1,s.fields.1,eq,u,v]

theorem same_weighted {r s : BindingRow sp} (hr : r.Fits) (hs : s.Fits)
    (eq : r.address = s.address) (weight : r.weight = s.weight) : r.coeff.ea = s.coeff.ea := by
  rw [r.coeff_eq,s.coeff_eq,same_challenge hr hs eq,weight]

/-- A read carries the complete bytes used by the profile. -/
def Recorded (r : BindingRow sp) (t : Binding.Reads) : Prop :=
  ∃ u, (r.address,u) ∈ t ∧ sp.expand r.address 66 = (wideBytes u).val

theorem consistent (table : Fin m → BindingRow sp) {t : Binding.Reads}
    (recorded : ∀ i, (table i).Recorded t) (unique : Binding.Unique t)
    (same : ∀ i j, (table i).address = (table j).address →
      (table i).coeff.ea = (table j).coeff.ea) :
    Menu.Consistent (fun i => (table i).coeff) := by
  intro i j eq
  obtain ⟨u,hu,eu⟩ := recorded i
  obtain ⟨v,hv,ev⟩ := recorded j
  exact same i j (unique _ _ _ _ hu hv
    (((table i).binding_eq eu).symm.trans (eq.trans ((table j).binding_eq ev))))

theorem consistent_of_weights (table : Fin m → BindingRow sp) {t : Binding.Reads}
    (recorded : ∀ i, (table i).Recorded t) (unique : Binding.Unique t)
    (fit : ∀ i, (table i).Fits)
    (weights : ∀ i j, (table i).address = (table j).address →
      (table i).weight = (table j).weight) :
    Menu.Consistent (fun i => (table i).coeff) :=
  consistent table recorded unique fun i j eq =>
    same_weighted (fit i) (fit j) eq (weights i j eq)

/-- Earlier reads must already have a representative in the table.
    A later read supplies the fresh alternative directly. -/
theorem available (table : Fin m → BindingRow sp) {past t : Binding.Reads}
    (r : BindingRow sp) (recorded : r.Recorded t)
    (covered : r.address ∈ past.map Prod.fst → ∃ j, r.address = (table j).address ∧
      r.coeff.ea = (table j).coeff.ea) :
    Menu.Available (fun j => (table j).coeff) past t r.coeff := by
  by_cases old : r.address ∈ past.map Prod.fst
  · obtain ⟨j,eq,ea⟩ := covered old
    have b : r.coeff.b = (table j).coeff.b := by
      rw [r.coeff_eq,(table j).coeff_eq,r.fields.1,(table j).fields.1,eq]
    exact .inl ⟨j,congrArg₂ Coeff.mk b ea⟩
  obtain ⟨u,mem,reply⟩ := recorded
  exact .inr ⟨_,u,mem,old,r.binding_eq reply⟩

theorem available_of_weights (table : Fin m → BindingRow sp) {past t : Binding.Reads}
    (r : BindingRow sp) (recorded : r.Recorded t) (fit : r.Fits)
    (sizes : ∀ j, (table j).Fits)
    (covered : r.address ∈ past.map Prod.fst → ∃ j, r.address = (table j).address ∧
      r.weight = (table j).weight) :
    Menu.Available (fun j => (table j).coeff) past t r.coeff := by
  apply available table r recorded
  intro old
  obtain ⟨j,eq,wt⟩ := covered old
  exact ⟨j,eq,same_weighted fit (sizes j) eq wt⟩

open OracleComp Single

variable {α : Type}

/-- A row belongs to a live request on the path determined by the
    actual replies. Its acceptance proof rules out failed attempts. -/
def Issued (x : Scalar) (uv : Fin q → Scalar × Scalar) (p : Single.Requests q α)
    (live : Finset (Fin q)) (i : Fin q) (r : BindingRow sp) : Prop :=
  OracleComp.construct (spec := (Fin q × SigningRequest) →ₒ Option Bytes)
    (C := fun _ => Finset (Fin q) → Prop)
    (fun _ _ => False)
    (fun req _ next free =>
      if req.1 ∈ free then
        (i = req.1 ∧ r.request = req.2 ∧ r.X = x • generator ∧ r.pair = publish (uv i)) ∨
          next (Checked.answer sp x (uv req.1) req.2) (free.erase req.1)
      else next none free) p live

/-- A released coefficient was present at entry or came from a
    successful request on that handle. Padding needs no witness. -/
theorem history_rows (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (p : Single.Requests q α) (live : Finset (Fin q)) (a : Single.Rows q)
    (owed : Finset (Fin q)) :
    let h := history sp x uv p live a owed
    ∀ i, i ∉ h.2.2 → (i ∉ owed ∧ a i = h.2.1 i) ∨
      ∃ r : BindingRow sp, Issued x uv p live i r ∧ r.coeff = h.2.1 i := by
  induction p using OracleComp.inductionOn generalizing live a owed with
  | pure d => exact fun _ hi => .inl ⟨hi,rfl⟩
  | query_bind req k ih =>
    simp only [history,Issued,construct_query_bind]
    by_cases free : req.1 ∈ live
    · simp only [free,ite_true]
      split
      · intro i hi
        rcases ih _ _ _ _ i hi with old | ⟨r,step,eq⟩
        · exact .inl old
        exact .inr ⟨r,.inr step,eq⟩
      · rename_i c ok
        intro i hi
        rcases ih _ _ _ _ i hi with ⟨prev,eq⟩ | ⟨r,step,eq⟩
        · by_cases same : i = req.1
          · subst i
            rw [Function.update_self] at eq
            exact .inr ⟨⟨req.2,_,_,c,ok⟩,.inl ⟨rfl,rfl,rfl,rfl⟩,eq⟩
          rw [Function.update_of_ne same] at eq
          exact .inl ⟨fun mem => prev (Finset.mem_erase.mpr ⟨same,mem⟩),eq⟩
        exact .inr ⟨r,.inr step,eq⟩
    simp only [free,ite_false]
    exact ih _ _ _ _

open Live.RawChallenge.Reservations Bridge

def Released (x : Scalar) (uv : Tape q) (move : Log → Move) (i : Fin q)
    (r : BindingRow sp) : Prop :=
  Issued x uv (trace sp (pack (base x.val)) (OMDL.publish ∘ uv) move q le_rfl [] [])
    Finset.univ i r

theorem recorded_rows (sp : Profile) (x : Scalar) (uv : Tape q) (move : Log → Move) :
    let h := Single.recorded sp x uv move
    ∀ i, i ∉ h.2.2 → ∃ r : BindingRow sp, Released x uv move i r ∧ r.coeff = h.2.1 i := by
  intro h i hi
  exact (history_rows sp x uv _ _ _ _ i hi).resolve_left fun old => old.1 (Finset.mem_univ i)

/-- The caller supplies the binding reads and the old address and
    weight pairs at the cut. Only actual releases need coverage. -/
theorem recorded_available (table : Fin m → BindingRow sp) {past t : Binding.Reads}
    (x : Scalar) (uv : Tape q) (move : Log → Move)
    (sizes : ∀ j, (table j).Fits)
    (covered : ∀ i (r : BindingRow sp), Released x uv move i r →
      r.Fits ∧ r.Recorded t ∧ (r.address ∈ past.map Prod.fst →
        ∃ j, r.address = (table j).address ∧ r.weight = (table j).weight)) :
    let h := Single.recorded sp x uv move
    ∀ i, i ∉ h.2.2 → Menu.Available (fun j => (table j).coeff) past t (h.2.1 i) := by
  intro h i hi
  obtain ⟨r,issued,eq⟩ := recorded_rows sp x uv move i hi
  obtain ⟨fit,mem,old⟩ := covered i r issued
  rw [← eq]
  exact available_of_weights table r mem fit sizes old

end BindingRow
end
end P521.Spec.Security.MuSig.AGM
