import PublicAll
import MasterWalk

namespace P521.Spec.HD

set_option exponentiation.threshold 2048

-- A successful prefix may contain hardened components. Each new
-- parent comes from the previous child trace.
theorem account_ready (seed : Bytes) (root account : Wire) (path : List Nat)
    (start : Triple.masterTrace shake seed (some root))
    (steps : walk (privateStep shake) root path (some account)) : ready account := by
  have valid := master_ready seed root start
  clear start
  induction path generalizing root with
  | nil =>
    have eq : some account = some root := steps
    exact (Option.some.inj eq).symm ▸ valid
  | cons i tail ih =>
    obtain ⟨next,step,rest⟩ := steps
    cases next with
    | none => contradiction
    | some node => exact ih node rest (private_ready root node i valid step)

-- Start from the actual account bytes and compute the watch-only
-- parent from them. Both branches include the entire chain code.
theorem account_branches (seed : Bytes) (root account : Wire) (path branch : List Nat)
    (priv pub : Option Wire) (bound : ∀ i ∈ path, i < 2^32)
    (normal : ∀ i ∈ branch, i < 2^31)
    (start : Triple.masterTrace shake seed (some root))
    (steps : walk (privateStep shake) root path (some account))
    (secret : walk (privateStep shake) account branch priv)
    (watch : walk (publicStep shake) (neuter (num account.1,account.2)) branch pub) :
    pub = priv.map (fun node => neuter (num node.1,node.2)) ∧
    pub = ((master shake seed).bind fun node =>
      (Spec.walk (privateChild shake) node (path ++ branch)).toOption).map neuter := by
  obtain ⟨size,_,_,good,_⟩ := account_ready _ _ _ _ start steps
  let parent : Node := (num account.1,account.2)
  have wireEq : wire (be 66) parent = account := by
    simp only [wire,parent,← size,Triple.be_num]
  have privTrace : walk (privateStep shake) (wire (be 66) parent) branch priv :=
    by rw [wireEq]; exact secret
  have agree := neuter_path shake parent branch priv pub good normal privTrace watch
  refine ⟨agree,?_⟩
  have joined : walk (privateStep shake) root (path ++ branch) priv := by
    clear start
    induction path generalizing root with
    | nil =>
      have eq : some account = some root := steps
      rw [← Option.some.inj eq]
      exact secret
    | cons i tail ih =>
      obtain ⟨next,step,rest⟩ := steps
      cases next with
      | none => contradiction
      | some node =>
        exact ⟨some node,step,ih node (fun j hj => bound j (by simp [hj])) rest⟩
  have indices : ∀ i ∈ path ++ branch, i < 2^32 := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact bound i h
    · exact lt_trans (normal i h) (by decide)
  rw [agree,master_path _ _ _ _ _ start indices joined]
  obtain ⟨_,valid⟩ := master_exact _ _ _ start
  cases h : master shake seed with
  | none => rfl
  | some node =>
    change ((derivePath shake node (path ++ branch)).map (wire (be 66))).map
      (fun w => (compressed (num w.1),w.2)) =
        (Spec.walk (privateChild shake) node (path ++ branch)).toOption.map neuter
    rw [← walk_result _ _ _ indices]
    cases done : derivePath shake node (path ++ branch) with
    | none => rfl
    | some child =>
      have small := (path_valid _ _ _ _ (valid _ h) done).1
      simp only [Option.map_some,wire,Triple.num_be 66 child.1 (lt_trans small (by decide))]
      rfl

end P521.Spec.HD

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.HD.account_ready, ``P521.Spec.HD.account_branches] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
