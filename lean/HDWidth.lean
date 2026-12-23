import MasterExact

namespace P521

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
-- The squeeze loop appends exactly one byte on both sides of
-- the block boundary, independently of the permutation state.
private theorem squeeze_size (f : Nat → Array UInt64 × Bytes → Id (ForInStep (Array UInt64 × Bytes)))
    (step : ∀ i s, ∃ t, f i s = ForInStep.yield t ∧ t.2.size = s.2.size + 1)
    (is : List Nat) (s : Array UInt64 × Bytes) :
    (forIn is s f).snd.size = s.2.size + is.length := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨t,h,sz⟩ := step i s
    simp only [List.forIn_cons,h,bind]
    rw [ih,sz,List.length_cons]
    omega

theorem shake_size (msg : Bytes) (size : Nat) : (shake256 msg size).size = size := by
  -- Expose the shared sponge loop at the SHAKE256 rate.
  unfold shake256
  conv => lhs; arg 1; whnf
  rw [Std.Legacy.Range.forIn_eq_forIn_range',squeeze_size]
  · simp [Std.Legacy.Range.size]
  intro i s
  split <;> exact ⟨_,rfl,Array.size_push _⟩

namespace Spec

theorem split_size (label : String) (parts : List Bytes) :
    (split shake label parts).2.size = 64 := by
  simp [split,derive,shake,shake_size]

namespace HD

-- A successful private result can serve as the parent of either
-- kind of child, including one that needs its compressed point.
def ready (root : Wire) : Prop :=
  root.1.size = 66 ∧ root.2.size = 64 ∧ root.1 ≠ Array.replicate 66 (0 : UInt8) ∧
  (num root.1 < n ∧ num root.1 ≠ 0) ∧ (Triple.accumulate (num root.1) 105).z ≠ 0

private theorem wire_ready (node : Node) (good : valid node) (width : node.2.size = 64) :
    ready (wire (be 66) node) := by
  obtain ⟨finite,_⟩ := Triple.publicKey_correct node.1 good.1 good.2
  have decoded := Triple.num_be 66 node.1 (lt_trans good.1 (by decide))
  simp only [ready,wire,decoded]
  exact ⟨by simp [be],width,mt (zero_encoding _ good.1).mp good.2,good,finite⟩

theorem master_ready (seed : Bytes) (root : Wire)
    (trace : Triple.masterTrace shake seed (some root)) : ready root := by
  obtain ⟨eq,good⟩ := master_exact _ _ _ trace
  cases h : master shake seed with
  | none => simp [h] at eq
  | some node =>
    rw [h] at eq
    cases Option.some.inj eq
    apply wire_ready node (good _ h)
    unfold master at h
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
    rw [← Option.some.inj out]
    exact split_size _ _

theorem private_ready (root next : Wire) (i : Nat) (parent : ready root)
    (step : privateStep shake root i (some next)) : ready next := by
  obtain ⟨width,_,_,⟨small,nz⟩,_⟩ := parent
  have result := Triple.privateTrace_exact shake root.1 root.2 i (some next) width small nz step
  dsimp only at result
  split at result
  · contradiction
  rename_i live
  cases Option.some.inj result
  apply wire_ready
  · exact ⟨Nat.mod_lt _ prime_n.pos,live⟩
  · unfold child
    exact split_size _ _

-- A successful public step returns a compressed key whose prefix
-- is nonzero, so Go will stay on the public branch at the next step.
theorem public_ready (tag : UInt8) (bs cc : Bytes) (i : Nat) (next : Wire)
    (step : Triple.publicTrace shake tag bs cc i (some next)) :
    ∃ (head : UInt8) (tail : Bytes), next.1 = #[head] ++ tail ∧ head ≠ 0 ∧ tail.size = 66 ∧
      next.2.size = 64 := by
  obtain ⟨t,chain,_,last,result⟩ := step
  dsimp only at result
  split at result
  · generalize hq : Triple.sum _ _ = q at result
    unfold Triple.withChain at result
    split at result
    · contradiction
    cases Option.some.inj result
    refine ⟨_,_,rfl,?_,by simp [be],?_⟩
    · have parity (y : Nat) : UInt8.ofNat (2 + y%2) ≠ 0 := by
        have bit : y%2 = 0 ∨ y%2 = 1 := by omega
        rcases bit with h | h <;> rw [h] <;> decide
      exact parity _
    · simp only [last]
      exact split_size _ _
  contradiction

end HD
end Spec
end P521

open Lean Elab Command in
run_cmd do
  for name in [``P521.shake_size, ``P521.Spec.split_size, ``P521.Spec.HD.master_ready,
      ``P521.Spec.HD.private_ready, ``P521.Spec.HD.public_ready] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
