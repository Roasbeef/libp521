import ShareCheck
import Response

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

-- Pair each decoded triple with its interpretation on the curve.
structure Participant where
  key : Triple
  first : Triple
  second : Triple
  q : curve.Point
  u : curve.Point
  v : curve.Point
  weight : Nat
  z : Nat

def Participant.checked (s : Participant) (b e : Nat) :=
  represents s.key.coords s.q ∧ represents s.first.coords s.u ∧
  represents s.second.coords s.v ∧ s.z < n ∧
  shareCheck s.key s.first s.second s.z b e s.weight

def Participant.share (s : Participant) (b : Nat) : Share :=
  ⟨s.z,s.u + b • s.v,s.weight • s.q⟩

private theorem total_response (xs : List Participant) (a : Nat) (ha : a < n) :
    xs.foldl (fun z s => (z+s.z)%n) a = (a + (xs.map Participant.z).sum)%n := by
  induction xs generalizing a with
  | nil => simp [Nat.mod_eq_of_lt ha]
  | cons s xs ih =>
    rw [List.foldl_cons,ih _ (Nat.mod_lt _ prime_n.pos),Nat.mod_add_mod,
      List.map_cons,List.sum_cons,add_assoc]

-- The final challenge is common to every signer. Summing the checked
-- equations gives the aggregate nonce.
theorem combine_equation (xs : List Participant) (b e : Nat) (small : b < n)
    (checked : ∀ s ∈ xs, s.checked b e) :
    let k := xs.foldl (fun z s => (z+s.z)%n) 0
    let r := (xs.map Participant.u).sum + b • (xs.map Participant.v).sum
    k • generator - e • (xs.map fun s => s.weight • s.q).sum = r := by
  have valid := aggregate_verified (xs.map fun s => s.share b) e (by
    intro item hi
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hk,ha,hc,hz,test⟩ := checked s hs
    have eq := (share_check_correct _ _ _ _ _ _ _ hk ha hc hz small).mp test
    rw [mul_smul] at eq
    exact eq)
  have nonces : ((xs.map fun s => s.share b).map Share.nonce).sum =
      (xs.map Participant.u).sum + b • (xs.map Participant.v).sum := by
    clear valid checked
    induction xs with
    | nil => simp
    | cons s xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold Participant.share
      simp only [nsmul_add]
      abel
  rw [nonces] at valid
  simp only [List.map_map,Function.comp_def,Participant.share] at valid
  dsimp only
  rw [total_response _ _ prime_n.pos,zero_add]
  exact valid

open WeierstrassCurve.Affine

-- The round has already rejected an infinite aggregate key or nonce.
-- The two packed points supply the exact bytes in the challenge.
theorem combine_accepted (sp : Profile) (m : Bytes) (xs : List Participant)
    (b : Nat) (small : b < n) (x y u v : K)
    (hk : curve.Nonsingular x y) (hr : curve.Nonsingular u v)
    (key : (xs.map fun s => s.weight • s.q).sum = .some x y hk)
    (nonce : (xs.map Participant.u).sum + b • (xs.map Participant.v).sum = .some u v hr)
    (checked : ∀ s ∈ xs, s.checked b
      (hash sp "schnorr/challenge" [pack ⟨u.val,v.val,1⟩,pack ⟨x.val,y.val,1⟩,m])) :
    accepts sp (pack ⟨x.val,y.val,1⟩) m (pack ⟨u.val,v.val,1⟩)
      (be 66 (xs.foldl (fun z s => (z+s.z)%n) 0)) := by
  let k := xs.foldl (fun z s => (z+s.z)%n) 0
  have bound : k < n := by
    unfold k
    rw [total_response _ _ prime_n.pos]
    exact Nat.mod_lt _ prime_n.pos
  have eq := combine_equation xs b _ small checked
  dsimp only at eq
  rw [key,nonce] at eq
  exact accepts_of_eq sp m k bound x y u v hk hr eq

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.combine_equation, ``P521.Spec.Triple.combine_accepted] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
