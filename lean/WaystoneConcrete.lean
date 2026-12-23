import WaystoneRefinement

/-! Export the fully applied rule. The generic power and list lookup instances
    pull runtime error reporting into the export. Use their arithmetic and
    list definitions directly. The equality proof below checks every change. -/
namespace P521.Waystone.Refinement

open Spec hiding unpack

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

noncomputable def cdiv (x y : ℤ) := x * (Int.pow y (p - 2) % p)

-- The recursive step halves x, so x + 1 steps suffice on every input.
def bitsAux (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0 => fun _ _ => 0
  | k+1 => fun x y =>
    if x = 0 then if f false true then y else 0
    else if y = 0 then if f true false then x else 0
    else
      let r := bitsAux f k (x/2) (y/2)
      if f (x%2 = 1) (y%2 = 1) then r+r+1 else r+r

def bits (f : Bool → Bool → Bool) (x y : Nat) := bitsAux f (x+1) x y

theorem bits_eq (f : Bool → Bool → Bool) : bits f = Nat.bitwise f := by
  have aux (k x y : Nat) (h : x < k) : bitsAux f k x y = Nat.bitwise f x y := by
    induction k generalizing x y with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      rw [bitsAux, Nat.bitwise.eq_def]
      by_cases hx : x = 0
      · simp only [hx, ite_true]
      · simp only [ih (x/2) (y/2) (Nat.lt_of_lt_of_le (Nat.bitwise_rec_lemma hx) (Nat.le_of_lt_succ h))]
  funext x y
  exact aux (x+1) x y (Nat.lt_succ_self _)

/-- Rocq imports this predicate with every operation fixed. -/
noncomputable def concrete : List Nat → List Nat → List Nat → Prop :=
  WaystoneDecision.accepts id Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.pow
    [] (fun x => [x]) List.append List.foldl And Exists (· ≤ ·) (· < ·) Eq Eq
    (Nat.cast : Nat → ℤ) (· - ·) (· * ·) cdiv none Integral.aff Integral.view
    Integral.ifEq Integral.iter Eq
    (· % (Nat.pow 2 32)) id (fun x y => (x+y) % (Nat.pow 2 32)) (bits bne) (bits and) (bits or)
    (fun x => (Nat.pow 2 32) - 1 - x) (· >>> ·) (fun x n => (x <<< n) % (Nat.pow 2 32))
    List.length List.replicate (fun b i j => (b.drop i).take (j-i))
    [] (fun a x => a ++ [x]) (fun a i => (a.drop i).head?.getD 0) (fun n f => (List.range n).map f)
    List.zipWith List.foldl ListHash.loop

theorem concrete_eq : concrete = decision := by
  have lookup : (fun (a : List Nat) (i : Nat) => (a.drop i).head?.getD 0) =
      fun a i => a[i]?.getD 0 := by
    funext a i
    rw [List.head?_drop]
  unfold concrete
  rw [bits_eq,bits_eq,bits_eq,lookup]
  rfl

/-- Lean checks the executable verifier against the predicate exported to Rocq. -/
theorem verify_concrete (pk m sig : List Nat) (hp : ByteLists.octets pk)
    (hm : ByteLists.octets m) (hs : ByteLists.octets sig) :
    verify (ByteLists.pack pk) (ByteLists.pack m) (ByteLists.pack sig) = true ↔
      concrete pk m sig := by
  rw [concrete_eq]
  exact verify_lists pk m sig hp hm hs

end P521.Waystone.Refinement
