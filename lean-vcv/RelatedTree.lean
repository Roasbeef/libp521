import TreeExposure
import DraftHD

/-!
An observer can hand the wallet any packed extended public key it has
learned, including the result of a previous request. Each normal step
uses the same 130-byte oracle as the signing wallet. Exposing a private
node still requires a hardened first edge below the master.
-/
namespace P521.Spec.HDOracle.Multi

open OracleComp SchnorrCurve DiffieHellman
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

def xpub (p : Node) : HD.Wire := (packedParent p.1,p.2)

private def normalAddress (id : String) (p : HD.Wire) (i : Nat) :=
  Security.query id 130 "hd/normal" [p.2,p.1,be 4 i]

-- A zero tweak is allowed. Only a point at infinity fails here.
private def applyAnswer (q : J) (buf : Bytes) : Option HD.Wire := do
  let (t,c) := decode buf
  let r := plus [q,base t]
  guard (r.z ≠ 0)
  return (pack r,c)

def watchChild (s : Profile) (p : HD.Wire) (i : Nat) : Option HD.Wire := do
  guard (i < 2^31)
  let q ← unpack p.1
  applyAnswer q (s.expand (normalAddress s.id p i) 130)

theorem watch_child (s : Profile) (p : Node) (i : Nat) (good : HD.valid p)
    (low : i < 2^31) :
    watchChild s (xpub p) i = (privateChild s p i).map xpub := by
  let buf := s.expand (normalAddress s.id (xpub p) i) 130
  let k := (p.1 + (decode buf).1)%n
  have high : i < 2^32 := lt_trans low (by decide)
  have next : child s p i = (k,(decode buf).2) := by
    simp only [child,ite_eq_right (Nat.not_le.mpr low)]
    rfl
  have finite : (base k).z ≠ 0 ↔ k ≠ 0 := by
    by_cases zero : k = 0
    · rw [zero,base_infinity 0 (by decide) (zero_nsmul _)]
    obtain ⟨_,x,y,h,eq,_⟩ := Triple.publicKey_correct k (Nat.mod_lt _ prime_n.pos) zero
    rw [base_affine _ (Nat.mod_lt _ prime_n.pos),eq]
    simp [affinePoint,zero]
  have parsed : unpack (xpub p).1 = some (base p.1) := unpack_base _ good.1 good.2
  simp only [watchChild,low,guard_true,pure_bind,parsed,privateChild,high,next]
  change (do
    guard ((plus [base p.1,base (decode buf).1]).z ≠ 0)
    return (pack (plus [base p.1,base (decode buf).1]),(decode buf).2)) =
    (do
      guard (k ≠ 0)
      return (k,(decode buf).2) : Option Node).map xpub
  rw [normal_sum p.1 (decode buf).1 good.1 (Nat.mod_lt _ prime_n.pos)]
  unfold guard
  by_cases zero : k = 0
  · rw [ite_eq_right (mt finite.mp (not_not.mpr zero)),ite_eq_right (not_not.mpr zero)]
    rfl
  rw [ite_eq_left (finite.mpr zero),ite_eq_left zero]
  rfl

-- The first failed index is observable in the executable specification.
theorem watch_path (s : Profile) (p : Node) (path : List Nat) (good : HD.valid p)
    (normal : ∀ i ∈ path, i < 2^31) :
    Spec.walk (watchChild s) (xpub p) path =
      (Spec.walk (privateChild s) p path).map xpub := by
  induction path generalizing p with
  | nil => rfl
  | cons i tail ih =>
    have low := normal i (by simp)
    rw [Spec.walk,Spec.walk,watch_child s p i good low]
    cases step : privateChild s p i with
    | none => rfl
    | some next =>
      have valid : HD.valid next := by
        have high : i < 2^32 := lt_trans low (by decide)
        simp only [privateChild,high,guard_true,pure_bind] at step
        unfold guard at step
        split at step
        · rename_i nz
          have eq : child s p i = next := Option.some.inj step
          rw [← eq]
          exact ⟨Nat.mod_lt _ prime_n.pos,nz⟩
        contradiction
      exact ih next valid (fun j hj => normal j (by simp [hj]))

-- A public lookup charges no seed guess. With a raw query the caller
-- may of course submit any address, including a guessed master input.
def Tree.watch (id : String) (p : HD.Wire) (path : List Nat)
    (next : Except Nat HD.Wire → Tree) : Tree :=
  match path with
  | [] => next (.ok p)
  | i :: rest =>
    if i < 2^31 then
      match unpack p.1 with
      | none => next (.error i)
      | some q => .ask (normalAddress id p i) 130 fun buf =>
        match applyAnswer q buf with
        | none => next (.error i)
        | some child => watch id child rest next
    else next (.error i)

theorem Tree.watch_fits (id : String) (p : HD.Wire) (path : List Nat)
    (next : Except Nat HD.Wire → Tree) (q : Nat) (bound : ∀ x, (next x).SeedFits id q) :
    (watch id p path next).SeedFits id q := by
  induction path generalizing p with
  | nil => exact bound _
  | cons i rest ih =>
    rw [watch]
    split
    · split
      · exact bound _
      rw [SeedFits]
      refine Or.inr ⟨fun seed eq => ?_,fun buf => ?_⟩
      · exact absurd (Security.domain_inj (l := "hd/normal") (r := "hd/master")
          (by decide) (by decide) (by decide : 130 < 2^64) (by decide : 130 < 2^64) eq).1
          (by decide)
      · split
        · exact bound _
        · exact ih _
    · exact bound _

-- The caller sees the ordinary draft result. The solver additionally
-- gets the raw queries, including the read that produced infinity.
theorem play_watch {α : Type} (fresh : Fresh α) (s : Profile)
    (p : HD.Wire) (path : List Nat) (log : List Bytes) (cache : Cache)
    (coins : List α) (next : Except Nat HD.Wire → Tree) :
    ∃ reads : List Bytes, reads.length ≤ path.length ∧
      guesses s (reads ++ log) = guesses s log ∧
      play fresh s log cache coins ((Tree.watch s.id p path next).compile s.id) =
      play fresh s (reads ++ log) cache coins
        ((next (Spec.walk (watchChild s) p path)).compile s.id) := by
  induction path generalizing p log with
  | nil => exact ⟨[],Nat.le_refl _,rfl,rfl⟩
  | cons i tail ih =>
    rw [Tree.watch,Spec.walk]
    by_cases low : i < 2^31
    · simp only [low,ite_true,watchChild,guard_true,pure_bind]
      cases parsed : unpack p.1 with
      | none => exact ⟨[],Nat.zero_le _,rfl,rfl⟩
      | some q =>
        let m := normalAddress s.id p i
        have miss : guesses s (m :: log) = guesses s log :=
          guesses_cons s log m fun seed => other_label s seed "hd/normal" _ (by decide) (by decide)
        simp only [Tree.compile,play,Option.bind,Bind.bind]
        cases answer : applyAnswer q (s.expand (normalAddress s.id p i) 130) with
        | none => exact ⟨[m],Nat.succ_le_succ (Nat.zero_le _),miss,rfl⟩
        | some child =>
          obtain ⟨rs,le,gs,eq⟩ := ih child (m :: log)
          refine ⟨rs ++ [m],by simp [le],?_,?_⟩
          · rw [List.append_assoc,List.singleton_append,gs,miss]
          · rw [List.append_assoc,List.singleton_append]
            exact eq
    · simp only [low,ite_false,watchChild,guard]
      exact ⟨[],Nat.zero_le _,rfl,rfl⟩

local instance : SampleableType Scalar := SampleableType.ofFintype _

theorem related_tree (w : Nat) (length : 32 ≤ w ∧ w ≤ 64)
    (cc : Block 64) (setup : PublicTree) (k q : Nat)
    (bound : ∀ pub, ∀ t ∈ support (setup pub), t.strategy.SeedFits t.table.id q) :
    let a := lowerTree setup
    let sim := parents >>= fun d => simulate (packedParent d.val,cc.val) a k
    ENNReal.absDiff Pr{let b ← coupledMaster w cc a k}[b.1 = true]
      Pr{let b ← sim}[b.1 = true] ≤
      (q : ℝ≥0∞) / (256^w : Nat) +
      ((Security.drawEpsilon + 1 / (n : ℝ≥0∞)) + ((k : ℝ≥0∞) * prefixLoss +
        Pr{let ok ← dlogExperiment generator (solver cc.val a k)}[ok = true])) :=
  shared_of_guesses w length cc (lowerTree setup) k q (seed_budget cc setup k q bound)

end
end P521.Spec.HDOracle.Multi
