import PointBridge

/-!
The observer sees which scalar limbs and table entries we read, the
cross-limb branch, and the sequence of point operations. Selection is
a mask on already loaded values. Arithmetic, selection, point operations
and a single point load are opaque primitives. This model does not
observe the field code, the compiler, caches or wall-clock time.
-/
namespace P521.Spec.Triple.Trace

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1400000

inductive Event where
  | limb (word : Nat)
  | cross (taken : Bool)
  | read (row slot : Nat)
  | select
  | negate
  | add
  | double
  | tangent
  deriving DecidableEq, Repr

abbrev Run := Triple × List Event

-- A table contains positive multiples. At a zero digit none matches.
-- Both inputs of a mask are available before it selects a result.
def masked (b : Bool) (yes no : Triple) : Triple := if b then yes else no

def lookup (p : Triple) (rowIndex digit : Nat) : Nat → Run
  | 0 => (⟨0,1,0⟩, [])
  | j+1 =>
    let (v,t) := lookup p rowIndex digit j
    (masked (digit == j+1) (p.row (j+1)) v,
      t ++ [.read rowIndex j, .select])

def reads (rowIndex : Nat) : Nat → List Event
  | 0 => []
  | j+1 => reads rowIndex j ++ [.read rowIndex j, .select]

theorem lookup_run (p : Triple) (i d n : Nat) :
    lookup p i d n = (p.row (if d ≤ n then d else 0), reads i n) := by
  induction n with
  | zero =>
    have z : (if d ≤ 0 then d else 0) = 0 := by split <;> omega
    rw [z,lookup,reads, show p.row 0 = ⟨0,1,0⟩ by rw [row]; simp]
  | succ j ih =>
    rw [lookup, ih, reads]
    by_cases eq : d = j+1
    · subst d
      simp [masked]
    · have le : d ≤ j+1 ↔ d ≤ j := by omega
      simp [masked,eq,le]

-- Generator rows use zero-based slots. The variable-base table has
-- an unused slot at zero. In that table only slots 1 through 15 are read.
def variableEvent : Event → Event
  | .read i j => .read i (j+1)
  | other => other

def digitReads (offset : Nat) : List Event :=
  let word := offset/64
  let crosses := decide (offset%64 > 59)
  [.limb word, .cross crosses] ++ if crosses then [.limb (word+1)] else []

-- The mask for the sign is applied even when we return the identity.
def fixed (k : Nat) : Nat → Run
  | 0 => (⟨0,1,0⟩, [])
  | i+1 =>
    let (a,t) := fixed k i
    let x := k/32^i
    let d := magnitude x (carryIn k i)
    let (q,u) := lookup (generatorPower i) i d 16
    let neg : Triple := ⟨q.x,(p-q.y%p)%p,q.z⟩
    let r := masked (signBit x == 0) q neg
    (a.sum r, t ++ digitReads (5*i) ++ [.select] ++ u ++ [.negate, .select, .add])

def fixedSchedule : Nat → List Event
  | 0 => []
  | i+1 => fixedSchedule i ++ digitReads (5*i) ++ [.select] ++ reads i 16 ++ [.negate, .select, .add]

theorem fixed_run (k n : Nat) :
    fixed k n = (accumulate k n, fixedSchedule n) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [fixed,ih,fixedSchedule,accumulate]
    dsimp only
    rw [lookup_run]
    have h := magnitude_bound (k/32^i) (carryIn k i) (carry_bound k i)
    simp only [ite_eq_left h, masked, beq_iff_eq, signedRow]

-- The variable-base loop reads its digits from most to least significant.
-- The offset is explicit so the limb address follows the actual loop index.
def variableLoop (q : Triple) (short : Bool) (offset k : Nat) : Nat → Run
  | 0 => if short then (⟨0,1,0⟩, []) else
      (masked (k == 0) ⟨0,1,0⟩ q, [.limb 8, .select])
  | j+1 =>
    let (acc,t) := variableLoop q short (offset+4) (k/16) j
    let (r,u) := lookup q 0 (k%16) 15
    let shifted := if short then acc.fourDoubles else acc.twice.twice.twice.twice
    let steps : List Event := if short then [.tangent] else [.double,.double,.double,.double]
    (shifted.sum r, t ++ [.limb (offset/64)] ++ steps ++ u.map variableEvent ++ [.add])

def variableSchedule (short : Bool) (offset : Nat) : Nat → List Event
  | 0 => if short then [] else [.limb 8, .select]
  | n+1 => variableSchedule short (offset+4) n ++ [.limb (offset/64)] ++
    (if short then [.tangent] else [.double,.double,.double,.double]) ++
    (reads 0 15).map variableEvent ++ [.add]

theorem variable_run (q : Triple) (short : Bool) (offset k n : Nat) :
    variableLoop q short offset k n =
      (if short then q.windows k n else q.scanDigits k n, variableSchedule short offset n) := by
  induction n generalizing k offset with
  | zero => cases short <;> simp [variableLoop,variableSchedule,masked,windows,scanDigits]
  | succ i ih =>
    rw [variableLoop, ih, lookup_run,variableSchedule]
    cases short <;> simp [windows, scanDigits, show k%16 ≤ 15 by omega]

theorem fixed_noninterference (k l : Nat) :
    (fixed k 105).2 = (fixed l 105).2 := by rw [fixed_run,fixed_run]

theorem variable_noninterference (q r : Triple) (k l : Nat) (short : Bool) :
    let n := if short then 64 else 130
    (variableLoop q short 0 k n).2 = (variableLoop r short 0 l n).2 := by
  intro n
  rw [variable_run,variable_run]

theorem fixed_result (k : Nat) (hk : k < 2^521) :
    represents (fixed k 105).1.coords (k • generator) := by
  rw [fixed_run]
  exact mulBase_correct k hk

theorem variable_result (q : Triple) {P : curve.Point} (hq : represents q.coords P)
    (k : Nat) (hk : k < 2^521) :
    represents (variableLoop q false 0 k 130).1.coords (k • P) := by
  rw [variable_run]
  exact mul_correct q hq k hk

theorem short_result (q : Triple) {P : curve.Point} (hq : represents q.coords P)
    (k : Nat) (hk : k < 2^256) :
    represents (variableLoop q true 0 k 64).1.coords (k • P) := by
  rw [variable_run]
  exact mulChallenge_correct q hq k hk

end P521.Spec.Triple.Trace

open Lean Elab Command P521.Spec.Triple.Trace in
run_cmd do
  for name in [``lookup_run, ``fixed_run, ``variable_run, ``fixed_noninterference,
      ``variable_noninterference, ``fixed_result, ``variable_result, ``short_result] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
