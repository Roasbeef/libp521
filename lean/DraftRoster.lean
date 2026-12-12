import DraftRound

namespace P521.Spec.Triple
open WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

noncomputable def keyBytes (xs : List RawSigner) :=
  xs.map (fun s => pack (materialize s.key))

def keyDigest (sp : Profile) (keys : List Bytes) :=
  derive sp 64 "musig/list" [keys.foldl (· ++ ·) #[]]

def coefficients (sp : Profile) (keys : List Bytes) :=
  keys.zipIdx.map fun (key,i) =>
    if i = 1 then 1 else hash sp "musig/weight" [keyDigest sp keys,key]

-- Verify both the point for each compressed key and its position
-- relative to the coefficient list. A partial sum may be infinity.
private theorem unpack_keys (xs : List RawSigner) (ok : ∀ s ∈ xs, parsed s.key) :
    (keyBytes xs).mapM unpack = some (xs.map (fun s => materialize s.key)) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    change (pack (materialize s.key) :: keyBytes xs).mapM unpack = _
    rw [List.mapM_cons,parsed_unpack _ (ok s (by simp)),ih (fun t ht => ok t (by simp [ht]))]
    rfl

private theorem weighted_keys (xs : List RawSigner) :
    List.zipWith times (xs.map RawSigner.coefficient) (xs.map fun s => materialize s.key) =
      (xs.map fun s => s.coefficient • Batch.value s.key).map affinePoint := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.map_cons,List.map_cons,List.zipWith_cons_cons,ih,materialize,times_correct]
    rfl

private theorem key_sum (xs : List RawSigner)
    (ok : ∀ s ∈ xs, parsed s.key ∧ s.coefficient < n) :
    let q := rawSum xs fun s => s.key.scanDigits s.coefficient 130
    represents q.coords (xs.map fun s => s.coefficient • Batch.value s.key).sum ∧ q.z < p := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨⟨1,one_ne_zero,?_⟩,(by decide : 0 < p)⟩
    simp [rawSum,coords,Projective.scale,xyz]
  | append_singleton xs s ih =>
    have prev := (ih (fun t ht => ok t (by simp [ht]))).1
    obtain ⟨parse,small⟩ := ok s (by simp)
    have term := mul_correct _ (parsed_finite _ parse).1 s.coefficient (lt_trans small (by decide))
    simp only [rawSum,List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append,
      List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact ⟨sum_correct _ _ prev term,Nat.mod_lt _ (by decide)⟩

private theorem roster_fields (sp : Profile) (ks : List Bytes) (points : List J)
    (ws : List Nat) (x y : Nat)
    (len : 2 ≤ ks.length) (distinct : ks.eraseDups = ks)
    (parse : ks.mapM unpack = some points) (hashes : coefficients sp ks = ws)
    (weights : ws.contains 0 = false)
    (sum : plus (List.zipWith times ws points) = ⟨x,y,1⟩) :
    roster sp ks = some ⟨ks,ws.map (signed · y),keyDigest sp ks,be 66 x⟩ := by
  unfold roster
  simp only [len,distinct,and_self,guard_true,pure_bind,parse]
  unfold coefficients keyDigest at hashes
  simp only [Option.bind_eq_bind,Option.bind_some,hashes,weights,sum,keyDigest]
  rfl

-- Start from the unadjusted coefficients of the ordered key list.
-- Recover the x-only key and every signed coefficient used by combine.
theorem roster_round (sp : Profile) (pk m rx : Bytes) (xs : List RawSigner)
    (b e odd total : Nat)
    (size : 2 ≤ xs.length) (distinct : (keyBytes xs).eraseDups = keyBytes xs)
    (hashes : coefficients sp (keyBytes xs) = xs.map RawSigner.coefficient)
    (nz : ∀ s ∈ xs, s.coefficient ≠ 0)
    (checked : checkedRound sp pk m rx xs b e odd total) :
    roster sp (keyBytes xs) =
      some ⟨keyBytes xs,xs.map RawSigner.weight,keyDigest sp (keyBytes xs),pk⟩ := by
  obtain ⟨live,parent,_,ready,_⟩ := checked
  let q := rawSum xs fun s => s.key.scanDigits s.coefficient 130
  let sum := (xs.map fun s => s.coefficient • Batch.value s.key).sum
  have valid : ∀ s ∈ xs, s.ready (q.y*q.z^(p-2)%p) b e odd := ready
  have parsedKeys : ∀ s ∈ xs, parsed s.key := fun s hs => (valid s hs).1
  obtain ⟨rep,small⟩ := key_sum xs (fun s hs => ⟨parsedKeys s hs,(valid s hs).2.2.2.1⟩)
  obtain ⟨x,y,h,eq,hx,hy⟩ := finite_coords q sum rep small live
  have adjust : (xs.map RawSigner.coefficient).map (signed · y.val) = xs.map RawSigner.weight := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s hs
    have signedWeight := (valid s hs).2.2.2.2.1
    rw [hy] at signedWeight
    exact signedWeight.symm
  have len : 2 ≤ (keyBytes xs).length := by simpa only [keyBytes,List.length_map] using size
  have weights : (xs.map RawSigner.coefficient).contains 0 = false := by
    simp
    exact nz
  have result := roster_fields sp (keyBytes xs) _ _ x.val y.val len distinct
    (unpack_keys xs parsedKeys) hashes weights
  have scaled : plus (List.zipWith times (xs.map RawSigner.coefficient)
      (xs.map fun s => materialize s.key)) = ⟨x.val,y.val,1⟩ := by
    rw [weighted_keys,plus_correct]
    unfold sum at eq
    rw [eq]
    rfl
  have enc : pk = be 66 x.val := parent.trans (congrArg (be 66) hx)
  rw [result scaled,adjust,enc]

-- The checked equations supply the aggregate key, adjusted weights
-- and accepted signature. Only the original ordered coefficient rule
-- and the roster and nonce admission checks remain as inputs.
theorem checked_combination (sp : Profile) (pk m rx : Bytes) (xs : List RawSigner)
    (b e odd total : Nat)
    (size : 2 ≤ xs.length) (distinct : (keyBytes xs).eraseDups = keyBytes xs)
    (hashes : coefficients sp (keyBytes xs) = xs.map RawSigner.coefficient)
    (nz : ∀ s ∈ xs, s.coefficient ≠ 0)
    (unique : (xs.map pairBytes).eraseDups = xs.map pairBytes)
    (checked : checkedRound sp pk m rx xs b e odd total) :
    (roster sp (keyBytes xs)).bind (fun g =>
      combine sp g m (xs.map pairBytes) (xs.map responseBytes)) =
        some (rx ++ be 66 total) := by
  rw [roster_round sp pk m rx xs b e odd total size distinct hashes nz checked,
    Option.bind_some]
  exact combine_round sp _ m rx xs b e odd total rfl rfl unique checked

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.roster_round, ``P521.Spec.Triple.checked_combination] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
