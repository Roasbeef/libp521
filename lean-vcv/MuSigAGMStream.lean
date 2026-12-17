import MuSigAGMTransfer

/-!
Read the scheduled cache as a single bounded stream. On a private
miss we replace exactly the first 66 bytes. In particular, a longer
probe still reads the original suffix. This gives a concrete joint
experiment. Its live marginal remains a separate distributional goal.
-/
namespace P521.Spec.Security.MuSig.AGM.Transfer

open OracleComp SchnorrCurve Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw rawPrefix rawBytes)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {q r tail m l : Nat}

theorem splice (v : Raw tail) (u : ChallengeDraw) (width : Nat) :
    rawPrefix (u,v.2) width =
      (wideBytes u).val.extract 0 width ++ (rawPrefix v width).extract 66 width := by
  change _ = (be 66 u.val).extract 0 width ++ _
  simp only [rawPrefix,rawBytes,Array.extract_extract,Nat.zero_add,min_self,
    Array.extract_append]
  have size (i : Nat) : (be 66 i).size = 66 := by simp [be]
  simp [size,Array.extract_eq_empty_of_le]

variable (a : Shared.Schedule q m l tail) (b : Probes.Player q r)

/-- On a hit the table takes priority. On a miss use the same
    choice of private position as the scheduled game, even when
    seeds repeat. All three cases share the source's suffix. -/
def realize (h : Scheduled q) : Input tail q := by
  classical
  let w := h.1
  let src := (Shared.plan a w.d w.history.2.1).src
  let ref := Shared.link a w (Probes.strategy b)
  let stream := fun x =>
    let old := ((Shared.get x w.tables.2).getD (src.rest x).1,(src.rest x).2)
    if x ∈ w.tables.2.map Prod.fst then old
    else if hit : ∃ p : Fin q × Bool,
        NonceTape.address ref.profile.id ref.key (h.2 p.1) p.2 = x then
      let p := hit.choose
      let u := w.draws (if p.2 then Fin.natAdd q p.1 else Fin.castAdd q p.1)
      (u,old.2)
    else old
  exact ⟨w.d,src.id,stream,h.2⟩

theorem realize_profile (h : Scheduled q) :
    (realize a b h).sp = Shared.privateProfile a b h.1 h.2 := by
  classical
  simp only [Input.sp,realize,Shared.privateProfile,Shared.complete,NonceTape.program,streamProfile]
  congr 1
  funext x width
  split
  · rfl
  let src := (Shared.plan a h.1.d (NonceTape.suppliedTape h.1.draws)).src
  let ref := Shared.link a h.1 (Probes.strategy b)
  by_cases hit : ∃ p : Fin q × Bool, NonceTape.address ref.profile.id ref.key (h.2 p.1) p.2 = x
  · rw [dite_eq_left hit,dite_eq_left hit]
    exact splice ((Shared.get x h.1.tables.2).getD (src.rest x).1,(src.rest x).2) _ _
  rw [dite_eq_right hit,dite_eq_right hit]
  rfl

private theorem same_path (sp : Profile) (x : Scalar) (uv : Bridge.Tape q)
    (f : Log → Move) (k : Nat) (le : k ≤ q) (log : Log) (book : Book) :
    path sp sp x uv uv f k le log book := by
  induction k generalizing log book with
  | zero => trivial
  | succ k ih =>
    rw [path]
    refine ⟨?_,ih _ _ _⟩
    cases f log <;> simp only [inputs]
    split <;> trivial

theorem realize_linked (h : Scheduled q) : linked b a (realize a b h) h := by
  refine ⟨rfl,?_⟩
  rw [← realize_profile a b h]
  exact ⟨fun _ _ _ => rfl,same_path _ _ _ _ _ _ _ _,rfl,fun _ _ => rfl⟩

variable (declare : FirstUse.Declare q)

/-- The two runs agree for every scheduled sample. This says
    nothing yet about independence of the stream from the seeds. -/
def jointStream := (fun h => (realize a b h,h)) <$> Shared.game a

theorem no_mismatch : mismatch b a declare (jointStream a b) = 0 := by
  rw [mismatch,jointStream,prEvent_map]
  exact prEvent_eq_zero_of_forall_mem_support _ _ fun h _ win =>
    win.2.2 (realize_linked a b h)

theorem stream_bound :
    Pr{let z ← realize a b <$> Shared.game a}[accepted b z ∧ declared b z declare] ≤
      Shared.cost a (Probes.strategy b) + Shared.seedCost a r := by
  rw [prEvent_map]
  refine le_trans ?_ (Shared.shared_bound a b)
  exact prEvent_mono _ _ _ fun h win =>
    linked_success b a declare _ h win.1 win.2 (realize_linked a b h)

theorem live_of_law (id : String) (streams : ProbComp (Bytes → Raw tail))
    (law : (realize a b <$> Shared.game a) =ᵈ inputsDraw id streams q) :
    Pr{let win ← live b id streams}[win = true] ≤
      Shared.cost a (Probes.strategy b) + Shared.seedCost a r +
        missing b id streams declare := by
  rw [live_eq,prEvent_eq_prEvent_and_add_prEvent_and_not _ _ (declared b · declare)]
  apply add_le_add _ le_rfl
  rw [← law.prEvent_eq]
  exact stream_bound a b declare

end
end P521.Spec.Security.MuSig.AGM.Transfer
