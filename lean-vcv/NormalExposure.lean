import RelatedTree

/-!
A normal-only branch cannot be simulated by replacing its final secret
with an independent uniform scalar. Its public derivation is already
fixed by the parent's xpub and the shared byte table.
-/
namespace P521.Spec.HDOracle.Multi

open OracleComp SchnorrCurve
open scoped ENNReal
noncomputable section

local instance : Nonempty Parent := ⟨⟨1,one_ne_zero⟩⟩
local instance : SampleableType Parent := SampleableType.ofFintype _

-- The comparison sees public bytes only. The simulator can even
-- keep the right chain code when it substitutes the scalar.
def consistent (s : Profile) (parent : HD.Wire) (path : List Nat) (node : Node) : Prop :=
  (Spec.walk (watchChild s) parent path).toOption = some (xpub node)

theorem normal_consistent (s : Profile) (parent : Node) (path : List Nat)
    (good : HD.valid parent) (normal : ∀ i ∈ path, i < 2^31) (out : Node)
    (ok : Spec.walk (privateChild s) parent path = .ok out) :
    consistent s (xpub parent) path out := by
  rw [consistent,watch_path s parent path good normal,ok]
  rfl

private theorem unique_match (s : Profile) (key : HD.Wire) (path : List Nat)
    (cc : Bytes) (a b : Parent)
    (ha : consistent s key path ((parentSecret a).val,cc))
    (hb : consistent s key path ((parentSecret b).val,cc)) : a = b := by
  have eq := congrArg Prod.fst (Option.some.inj (ha.symm.trans hb))
  have same := exact_log b (parentSecret a).val
    ⟨(parentSecret a).property.1,(parentSecret a).property.2,eq⟩
  exact Subtype.ext ((ZMod.natCast_zmod_val a.val).symm.trans same)

private theorem single_hit {A : Type} [Fintype A] [SampleableType A]
    (test : A → Prop) (uniq : ∀ x y, test x → test y → x = y) :
    Pr{let d ← $ᵗ A}[test d] ≤ 1 / (Fintype.card A : ℝ≥0∞) := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  gcongr
  norm_cast
  exact Finset.card_le_one.mpr fun a ha b hb =>
    uniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

private theorem card_nonzero {A : Type} [Fintype A] [DecidableEq A] (z : A) :
    Fintype.card {x : A // x ≠ z} = Fintype.card A - 1 := by
  rw [Fintype.card_subtype_compl (fun x => x = z)]
  simp

theorem independent_normal (s : Profile) (key : HD.Wire) (path : List Nat) (cc : Bytes) :
    Pr{let d ← parents}[consistent s key path (d.val,cc)] ≤ 1 / ((n-1 : Nat) : ℝ≥0∞) := by
  have size : Fintype.card Parent = n-1 := by
    rw [card_nonzero (0 : Scalar),show Fintype.card Scalar = n from ZMod.card n]
  rw [parents,prEvent_map,← size]
  exact single_hit _ (unique_match s key path cc)

end
end P521.Spec.HDOracle.Multi
