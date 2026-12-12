import HDExact
import PublicExact

namespace P521.Spec.HD
open Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

abbrev Node := Nat × Bytes
abbrev Wire := Bytes × Bytes
abbrev Step := Wire → Nat → Option Wire → Prop

-- The first zero child terminates the walk. The caller must choose
-- another index explicitly if it wants to continue derivation.
def derivePath (sp : Profile) (parent : Node) : List Nat → Option Node
  | [] => some parent
  | i :: tail =>
    let next := child sp parent i
    if next.1 = 0 then none else derivePath sp next tail

def walk (step : Step) (parent : Wire) : List Nat → Option Wire → Prop
  | [], out => out = some parent
  | i :: tail, out =>
    ∃ result, step parent i result ∧
      match result with
      | none => out = none
      | some next => walk step next tail out

def privateStep (sp : Profile) : Step :=
  fun parent i => privateTrace sp parent.1 parent.2 i

def publicStep (sp : Profile) : Step :=
  fun parent i out =>
    if i < 2^31 then
      ∃ tag bs, parent.1 = #[tag] ++ bs ∧ publicTrace sp tag bs parent.2 i out
    else out = none

def wire (encode : Nat → Bytes) (node : Node) : Wire :=
  (encode node.1,node.2)

def valid (node : Node) := node.1 < n ∧ node.1 ≠ 0

private theorem walk_exact (sp : Profile) (step : Step) (encode : Nat → Bytes)
    (allowed : Nat → Prop)
    (one : ∀ p i out, valid p → allowed i → step (wire encode p) i out →
      out = if (child sp p i).1 = 0 then none else some (wire encode (child sp p i)))
    (parent : Node) (path : List Nat) (out : Option Wire)
    (good : valid parent) (indices : ∀ i ∈ path, allowed i)
    (trace : walk step (wire encode parent) path out) :
    out = (derivePath sp parent path).map (wire encode) := by
  induction path generalizing parent with
  | nil => exact trace
  | cons i tail ih =>
    obtain ⟨result,first,rest⟩ := trace
    rw [one parent i result good (indices i (by simp)) first] at rest
    rw [derivePath]
    by_cases zero : (child sp parent i).1 = 0
    · rw [ite_eq_left zero] at rest ⊢
      exact rest
    rw [ite_eq_right zero] at rest ⊢
    exact ih _ ⟨Nat.mod_lt _ prime_n.pos,zero⟩ (fun j hj => indices j (by simp [hj])) rest

theorem private_path (sp : Profile) (parent : Node) (path : List Nat) (out : Option Wire)
    (good : valid parent) (indices : ∀ i ∈ path, i < 2^32)
    (trace : walk (privateStep sp) (wire (be 66) parent) path out) :
    out = (derivePath sp parent path).map (wire (be 66)) := by
  apply walk_exact sp _ _ _ _ parent path out good indices trace
  intro p i result valid _ step
  have decode := num_be 66 p.1 (lt_trans valid.1 (by decide))
  have eq := privateTrace_exact sp (be 66 p.1) p.2 i result (by simp [be])
    (by rw [decode]; exact valid.1) (by rw [decode]; exact valid.2) step
  rw [decode] at eq
  exact eq

theorem public_path (sp : Profile) (parent : Node) (path : List Nat) (out : Option Wire)
    (good : valid parent) (normal : ∀ i ∈ path, i < 2^31)
    (trace : walk (publicStep sp) (wire compressed parent) path out) :
    out = (derivePath sp parent path).map (wire compressed) := by
  apply walk_exact sp _ _ _ _ parent path out good normal trace
  intro p i result valid low step
  rw [publicStep,ite_eq_left low] at step
  obtain ⟨tag,bs,bytes,h⟩ := step
  exact publicTrace_exact sp p.1 tag bs p.2 i result valid.1 valid.2 low bytes h

theorem path_valid (sp : Profile) (parent : Node) (path : List Nat) (result : Node)
    (good : valid parent) (done : derivePath sp parent path = some result) : valid result := by
  induction path generalizing parent with
  | nil =>
    rw [derivePath,Option.some.injEq] at done
    exact done ▸ good
  | cons i tail ih =>
    rw [derivePath] at done
    split at done
    · contradiction
    exact ih _ ⟨Nat.mod_lt _ prime_n.pos,by assumption⟩ done

-- Compare the final chain codes as well as the keys. Both sides
-- return none if any intermediate scalar vanishes.
theorem neuter_path (sp : Profile) (parent : Node) (path : List Nat)
    (priv pub : Option Wire) (good : valid parent) (normal : ∀ i ∈ path, i < 2^31)
    (secret : walk (privateStep sp) (wire (be 66) parent) path priv)
    (publicTracePath : walk (publicStep sp) (wire compressed parent) path pub) :
    pub = priv.map (fun node => (compressed (num node.1),node.2)) := by
  have indices : ∀ i ∈ path, i < 2^32 := fun i h => lt_trans (normal i h) (by decide)
  rw [private_path _ _ _ _ good indices secret,public_path _ _ _ _ good normal publicTracePath]
  cases done : derivePath sp parent path with
  | none => rfl
  | some node =>
    have small := (path_valid sp parent path node good done).1
    simp only [Option.map_some,wire,num_be 66 node.1 (lt_trans small (by decide))]

-- A public path cannot skip a hardened index and resume with
-- a later normal child.
theorem public_hardened (sp : Profile) (parent : Wire) (path : List Nat) (out : Option Wire)
    (hard : ∃ i ∈ path, 2^31 ≤ i)
    (trace : walk (publicStep sp) parent path out) : out = none := by
  induction path generalizing parent with
  | nil => simp at hard
  | cons i tail ih =>
    obtain ⟨result,step,rest⟩ := trace
    unfold publicStep at step
    split at step
    · rename_i low
      obtain ⟨j,hj,hi⟩ := hard
      have mem : j ∈ tail := (List.mem_cons.mp hj).resolve_left (by omega)
      cases result with
      | none => exact rest
      | some next => exact ih next ⟨j,mem,hi⟩ rest
    · rw [step] at rest
      exact rest

theorem master_valid (sp : Profile) (seed d chain : Bytes)
    (wire : d = be 66 (split sp "hd/master" [seed]).1)
    (tail : chain = (split sp "hd/master" [seed]).2) :
    (num d,chain) = split sp "hd/master" [seed] ∧
      (valid (num d,chain) ↔ d ≠ Array.replicate 66 (0 : UInt8)) := by
  obtain ⟨eq,small⟩ := split_tweak _ _ _ _ wire
  have canonical : be 66 (num d) = d := (congrArg (be 66) eq).trans wire.symm
  have zero := zero_encoding _ small
  rw [canonical] at zero
  exact ⟨Prod.ext eq tail,by simp only [valid,small,true_and,ne_eq,zero]⟩

end P521.Spec.HD

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.HD.private_path, ``P521.Spec.HD.public_path,
      ``P521.Spec.HD.neuter_path, ``P521.Spec.HD.public_hardened, ``P521.Spec.HD.master_valid] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
