import PointBridge

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000

-- Peeling the last byte divides the remaining prefix by 256.
private theorem be_step (w x : Nat) :
    be (w+1) x = (be w (x/256)).push x.toUInt8 := by
  apply Array.ext
  · simp [be]
  intro i hi hj
  by_cases h : i < w
  · rw [Array.getElem_push_lt (by simpa [be] using h)]
    simp only [be,Array.getElem_map,Array.getElem_range,Nat.shiftRight_eq_div_pow]
    rw [Nat.div_div_eq_div_mul,show 256 * 2^(8*(w-1-i)) = 2^(8*(w+1-1-i)) by
      rw [show 8*(w+1-1-i) = 8+8*(w-1-i) by omega,pow_add,show 2^8 = (256 : Nat) by rfl]]
  · simp [be] at hi
    have eq : i = w := by omega
    subst i
    simp [be,Array.getElem_push]

theorem num_be (w x : Nat) (small : x < 256^w) : num (be w x) = x := by
  induction w generalizing x with
  | zero =>
    have : x = 0 := by simp at small; omega
    subst x
    have empty : be 0 0 = #[] := by apply Array.ext <;> simp [be]
    rw [empty]
    simp [num]
  | succ w ih =>
    rw [be_step,num,Array.foldl_push]
    have lt : x/256 < 256^w := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa only [pow_succ] using small
    change num (be w (x/256))*256+x.toUInt8.toNat = x
    rw [ih _ lt,show x.toUInt8.toNat = x%256 by rfl]
    omega

-- In the other direction the width comes from the byte string.
-- Keeping that width preserves every leading zero of the input.
theorem be_num (bs : Bytes) : be bs.size (num bs) = bs := by
  rw [← (show bs.toList.toArray = bs from Array.toArray_toList)]
  generalize bs.toList = xs
  induction xs using List.reverseRecOn with
  | nil => apply Array.ext <;> simp [be]
  | append_singleton xs b ih =>
    let bs := xs.toArray
    rw [show (xs ++ [b]).toArray = bs.push b by apply Array.toList_inj.mp; simp [bs]]
    change be (bs.push b).size (num (bs.push b)) = bs.push b
    change be bs.size (num bs) = bs at ih
    have val : num (bs.push b) = num bs * 256 + b.toNat := by
      rw [num,Array.foldl_push]
      rfl
    have bound : b.toNat < 256 := b.toNat_lt
    rw [Array.size_push,val,be_step,show (num bs * 256 + b.toNat)/256 = num bs by omega,ih]
    congr 1
    apply UInt8.toNat_inj.mp
    change (num bs * 256 + b.toNat)%256 = b.toNat
    omega

open WeierstrassCurve.Affine

-- EvenResult in the Go proof returns these two values after one
-- multiplication and a conditional scalar negation.
def evenEncoding (d a : Nat) (pk : Bytes) : Prop :=
  let q := accumulate d 105
  a = signed d (q.y*q.z^(p-2)%p) ∧ pk = be 66 (q.x*q.z^(p-2)%p)

theorem even_correct (d a : Nat) (pk : Bytes) (small : d < n) (nz : d ≠ 0)
    (enc : evenEncoding d a pk) :
    ∃ x y : K, ∃ h : curve.Nonsingular x y,
      a • generator = .some x y h ∧ y.val%2 = 0 ∧ pk = be 66 x.val := by
  obtain ⟨_,x,y,h,eq,res⟩ := publicKey_correct d small nz
  simp only [Prod.mk.injEq] at res
  unfold evenEncoding at enc
  dsimp only at enc
  rw [res.1,res.2] at enc
  rw [enc.1,normalize_key d _ small,eq]
  split
  · exact ⟨x,y,h,rfl,by assumption,enc.2⟩
  · rename_i odd
    have ny : y ≠ 0 := y_nonzero (.some x y h) (all_killed _)
    rw [Point.neg_some]
    refine ⟨x,curve.negY x y,(nonsingular_neg x y).mpr h,rfl,?_,enc.2⟩
    rw [neg_y,parity_flip y ny]
    omega

-- The verifier must accept the exact candidate constructed before
-- Go runs its self-check. This holds for any expansion profile.
theorem response_accepted (sp : Profile) (pk m r : Bytes) (d a k b : Nat)
    (hd : d < n) (dn : d ≠ 0) (hk : k < n) (kn : k ≠ 0)
    (key : evenEncoding d a pk) (nonce : evenEncoding k b r) :
    let e := hash sp "schnorr/challenge" [r,pk,m]
    accepts sp pk m r (be 66 (response b e a)) := by
  intro e
  obtain ⟨x,y,h,q,even,hpk⟩ := even_correct _ _ _ hd dn key
  obtain ⟨u,v,j,t,parity,hr⟩ := even_correct _ _ _ hk kn nonce
  have fits (z : K) : z.val < p := modulus_eq ▸ z.val_lt
  have decode (z : K) : num (be 66 z.val) = z.val :=
    num_be _ _ (lt_trans (fits z) (by decide))
  have small : response b e a < n := Nat.mod_lt _ (by decide)
  have hx : num pk = x.val := hpk ▸ decode x
  have hu : num r = u.val := hr ▸ decode u
  apply (accepts_correct sp pk m r (be 66 (response b e a))).mpr
  rw [num_be _ _ (lt_trans small (by decide)),hx,hu,ZMod.natCast_zmod_val]
  refine ⟨fits x,fits u,small,y,h,even,?_⟩
  rw [← q,schnorr_response,t]
  exact ⟨parity,hr.symm⟩

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.be_num, ``P521.Spec.Triple.num_be, ``P521.Spec.Triple.even_correct,
      ``P521.Spec.Triple.response_accepted] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
