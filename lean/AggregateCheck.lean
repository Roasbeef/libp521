import ShareCheck
import Response

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

-- Pair each decoded triple with its interpretation on the curve.
-- The scalar weight already incorporates the aggregate key parity.
structure Participant where
  key : Triple
  first : Triple
  second : Triple
  q : curve.Point
  u : curve.Point
  v : curve.Point
  weight : Nat
  z : Nat

def Participant.checked (s : Participant) (b e odd : Nat) :=
  represents s.key.coords s.q ∧ represents s.first.coords s.u ∧
  represents s.second.coords s.v ∧ s.z < n ∧
  shareCheck s.key s.first s.second s.z b e s.weight odd

def Participant.share (s : Participant) (b odd : Nat) : Share :=
  ⟨s.z,if odd = 0 then s.u + b • s.v else -(s.u + b • s.v),s.weight • s.q⟩

private theorem total_response (xs : List Participant) (a : Nat) (ha : a < n) :
    xs.foldl (fun z s => (z+s.z)%n) a = (a + (xs.map Participant.z).sum)%n := by
  induction xs generalizing a with
  | nil => simp [Nat.mod_eq_of_lt ha]
  | cons s xs ih =>
    rw [List.foldl_cons,ih _ (Nat.mod_lt _ prime_n.pos),Nat.mod_add_mod,
      List.map_cons,List.sum_cons,add_assoc]

-- The final challenge is common to every signer. Summing the checked
-- equations applies the supplied sign to the total nonce.
theorem combine_equation (xs : List Participant) (b e odd : Nat) (small : b < n)
    (checked : ∀ s ∈ xs, s.checked b e odd) :
    let k := xs.foldl (fun z s => (z+s.z)%n) 0
    let r := (xs.map Participant.u).sum + b • (xs.map Participant.v).sum
    k • generator - e • (xs.map fun s => s.weight • s.q).sum =
      if odd = 0 then r else -r := by
  have valid := aggregate_verified (xs.map fun s => s.share b odd) e (by
    intro item hi
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hk,ha,hc,hz,test⟩ := checked s hs
    have eq := (share_check_correct _ _ _ _ _ _ _ _ hk ha hc hz small).mp test
    rw [mul_smul] at eq
    exact eq)
  have nonces : ((xs.map fun s => s.share b odd).map Share.nonce).sum =
      if odd = 0 then (xs.map Participant.u).sum + b • (xs.map Participant.v).sum
      else -((xs.map Participant.u).sum + b • (xs.map Participant.v).sum) := by
    clear valid checked
    induction xs with
    | nil => simp
    | cons s xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold Participant.share
      split <;> simp only [nsmul_add] <;> abel
  rw [nonces] at valid
  simp only [List.map_map,Function.comp_def,Participant.share] at valid
  dsimp only
  rw [total_response _ _ prime_n.pos,zero_add]
  exact valid

open WeierstrassCurve.Affine

-- The round has already rejected an infinite aggregate key or nonce.
-- The two affine x coordinates supply the exact bytes in the challenge.
theorem combine_accepted (sp : Profile) (m : Bytes) (xs : List Participant)
    (b : Nat) (small : b < n) (x y u v : K)
    (hk : curve.Nonsingular x y) (hr : curve.Nonsingular u v)
    (key : (xs.map fun s => s.weight • s.q).sum = .some x y hk)
    (even : y.val%2 = 0)
    (nonce : (xs.map Participant.u).sum + b • (xs.map Participant.v).sum = .some u v hr)
    (checked : ∀ s ∈ xs, s.checked b
      (hash sp "schnorr/challenge" [be 66 u.val,be 66 x.val,m]) (v.val%2)) :
    accepts sp (be 66 x.val) m (be 66 u.val)
      (be 66 (xs.foldl (fun z s => (z+s.z)%n) 0)) := by
  let k := xs.foldl (fun z s => (z+s.z)%n) 0
  have bound : k < n := by
    unfold k
    rw [total_response _ _ prime_n.pos]
    exact Nat.mod_lt _ prime_n.pos
  have fits (z : K) : z.val < p := modulus_eq ▸ z.val_lt
  have decode (z : K) : num (be 66 z.val) = z.val :=
    num_be _ _ (lt_trans (fits z) (by decide))
  have eq := combine_equation xs b _ (v.val%2) small checked
  dsimp only at eq
  rw [key,nonce] at eq
  apply (accepts_correct sp _ _ _ (be 66 k)).mpr
  rw [num_be _ _ (lt_trans bound (by decide)),decode x,decode u,ZMod.natCast_zmod_val]
  refine ⟨fits x,fits u,bound,y,hk,even,?_⟩
  unfold k
  rw [eq]
  by_cases odd : v.val%2 = 0
  · rw [ite_eq_left odd]
    exact ⟨odd,rfl⟩
  · rw [ite_eq_right odd]
    have nv : v ≠ 0 := y_nonzero (.some u v hr) (all_killed _)
    rw [Point.neg_some]
    refine ⟨?_,rfl⟩
    rw [neg_y,parity_flip v nv]
    omega

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.combine_equation, ``P521.Spec.Triple.combine_accepted] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
