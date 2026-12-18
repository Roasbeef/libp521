import MuSigAGMNonceDraw
import MuSigAGMCache

/-!
Fix the table before drawing the seed tape. Even a table chosen with
knowledge of the key identifies at most one seed per entry, counting
both early nonce labels together.
-/
namespace P521.Spec.Security.MuSig.AGM.NonceTape

open OracleComp SampleableType
open scoped ENNReal
noncomputable section

variable {q : Nat}

def Hits (id : String) (d : Forgery.Key) (t : OMDL.Binding.Reads) (seeds : Fin q → Seed) : Prop :=
  ∃ i b, address id d (seeds i) b ∈ t.map Prod.fst

local instance (q : Nat) : SampleableType (Fin q → Seed) := SampleableType.ofFintype _

private theorem guess (i : Fin q) (a : Seed) :
    Pr{let seeds ← seedDraw q}[seeds i = a] ≤ (↑(256^32 : Nat) : ℝ≥0∞)⁻¹ := by
  let swap := fun t : (Fin q → Seed) × Seed => (Function.update t.1 i t.2,t.1 i)
  have perm : Function.Bijective swap := by
    apply Function.Involutive.bijective
    rintro ⟨u,x⟩
    simp [swap]
  unfold seedDraw
  rw [← prEvent_uniformSample_fst (β := Seed) (fun u : Fin q → Seed => u i = a),
    ← prEvent_uniformSample_comp_of_bijective perm]
  refine prEvent_uniformSample_prod_le_of_forall_fst _ fun u => ?_
  simp only [swap,Function.update_self,prEvent_uniformSample_eq_singleton,Seed,
    Fintype.card_fin,le_refl]

theorem hits_bound (q : Nat) (id : String) (d : Forgery.Key) (t : OMDL.Binding.Reads) :
    Pr{let seeds ← seedDraw q}[Hits id d t seeds] ≤
      ↑(q * t.length) * (↑(256^32 : Nat) : ℝ≥0∞)⁻¹ := by
  let addr := fun p : Seed × Bool => address id d p.1 p.2
  have inj : Function.Injective addr :=
    address_injective id d (seeds := fun u : Seed => u) Function.injective_id
  let candidate := fun j : Fin t.length => (Function.invFun addr (t.get j).1).1
  have card : Fintype.card (Fin q × Fin t.length) = q * t.length := by simp
  rw [← card]
  refine le_trans ?_ (prEvent_exists_le_card_mul (seedDraw q)
    (fun p : Fin q × Fin t.length => fun u => u p.1 = candidate p.2)
    (fun p => guess p.1 (candidate p.2)))
  apply prEvent_mono
  rintro u ⟨i,b,mem⟩
  obtain ⟨entry,existsEntry,eq⟩ := List.mem_map.mp mem
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp existsEntry
  refine ⟨(i,j),?_⟩
  change u i = (Function.invFun addr (t.get j).1).1
  rw [eq]
  exact (congrArg Prod.fst (Function.leftInverse_invFun inj (u i,b))).symm

end
end P521.Spec.Security.MuSig.AGM.NonceTape
