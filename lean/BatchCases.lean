import DraftBatch

namespace P521.Spec.Batch

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private theorem failed {α β : Type} (f : α → Option β) (xs : List α)
    (x : α) (mem : x ∈ xs) (bad : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · rw [bad]
      rfl
    · rw [ih later]
      cases f y <;> rfl

theorem empty_batch (sp : Profile) (draws : List Bytes) :
    batch sp [] draws = some false := by
  rfl

theorem malformed (sp : Profile) (items : List WireItem) (draws : List Bytes)
    (pk m sig : Bytes) (mem : (pk,m,sig) ∈ items) (bad : equation sp pk m sig = none) :
    batch sp items draws = some false := by
  have h := failed (fun (k,m,sig) => equation sp k m sig) items _ mem bad
  unfold batch
  rw [h]
  split <;> rfl

-- Go verifies one signature directly. The draft assigns weight one
-- and consumes no draws, even if the caller supplied extra bytes.
theorem singleton (sp : Profile) (pk m r s : Bytes) (draws : List Bytes)
    (width : pk.size = 66) (hr : r.size = 66) (hs : s.size = 66) :
    batch sp [(pk,m,r ++ s)] draws = some (verify sp pk m (r ++ s)) := by
  have eq := draft_prepare sp pk m r s width hr hs
  cases h : prepare sp pk m r s with
  | none =>
    rw [h] at eq
    rw [malformed sp _ draws pk m _ (by simp) eq,verify,eq]
    rfl
  | some row =>
    rw [h] at eq
    have parsed : [(pk,m,r ++ s)].mapM (fun (k,m,sig) => equation sp k m sig) =
        some ([(row,1)].map (draftRow ∘ Prod.fst)) := by
      rw [List.mapM_cons]
      simp only [eq]
      rfl
    rw [batch_result sp _ draws [] [(row,1)] rfl parsed (by simp) rfl]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [verify_iff _ _ _ _ _ width hr hs,(prepared_valid _ _ _ _ _ hr row 1 h).2]
    simp [interpret,residual,valid,sub_eq_zero]

private theorem map_size {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (ok : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [← ok]
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases h : f x with
    | none => simp [h] at ok
    | some y =>
      cases g : xs.mapM f with
      | none => simp [h,g] at ok
      | some zs =>
        simp [h,g] at ok
        rw [← ok,List.length_cons,List.length_cons,ih _ g]

-- Only the required prefix matters. A short prefix or a rejected
-- coefficient has no batch result, unlike a malformed signature.
theorem draw_failure (sp : Profile) (items : List WireItem) (draws : List Bytes)
    (eqs : List Equation) (live : items.isEmpty = false)
    (parsed : items.mapM (fun (k,m,sig) => equation sp k m sig) = some eqs) :
    batch sp items draws = none ↔ draws.length + 1 < items.length ∨
      ∃ d ∈ draws.take (items.length-1), coefficient d = none := by
  have len := map_size _ _ _ parsed
  have positive : 0 < items.length := by cases items <;> simp_all
  unfold batch
  simp only [live,Bool.false_eq_true,ite_false,parsed,len,Option.bind_eq_bind]
  cases h : (draws.take (items.length-1)).mapM coefficient with
  | none =>
    have witness (ds : List Bytes) (bad : ds.mapM coefficient = none) :
        ∃ d ∈ ds, coefficient d = none := by
      induction ds with
      | nil => contradiction
      | cons d ds ih =>
        rw [List.mapM_cons] at bad
        cases c : coefficient d with
        | none => exact ⟨d,by simp,c⟩
        | some a =>
          cases rest : ds.mapM coefficient with
          | some ws => simp [c,rest] at bad
          | none =>
            obtain ⟨x,hx,b⟩ := ih rest
            exact ⟨x,by simp [hx],b⟩
    exact ⟨fun _ => Or.inr (witness _ h),fun _ => rfl⟩
  | some ws =>
    have count := map_size _ _ _ h
    rw [List.length_take] at count
    have good : ¬ ∃ d ∈ draws.take (items.length-1), coefficient d = none := by
      rintro ⟨d,mem,bad⟩
      rw [failed coefficient _ _ mem bad] at h
      contradiction
    simp only [good,or_false,Option.bind_some,guard]
    split
    · simp
      omega
    · simp
      omega

end P521.Spec.Batch


open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.empty_batch, ``P521.Spec.Batch.malformed,
      ``P521.Spec.Batch.singleton, ``P521.Spec.Batch.draw_failure] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
