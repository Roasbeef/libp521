import Jacobian

namespace P521.Spec
set_option exponentiation.threshold 2048
set_option maxRecDepth 6000

-- After i steps the loop has consumed the i highest bits. This
-- invariant works for both square-and-multiply and double-and-add.
private theorem scan_bits {α : Type} (k : Nat) (small : k < 2^521) (init : α)
    (dbl inc : α → α) (R : α → Nat → Prop)
    (zero : R init 0) (twice : ∀ a n, R a n → R (dbl a) (2*n))
    (next : ∀ a n, R a n → R (inc a) (n+1)) :
    R ((List.range' 0 521).foldl (fun a i =>
      if k.testBit (520-i) then inc (dbl a) else dbl a) init) k := by
  suffices highBits : ∀ i ≤ 521, R ((List.range' 0 i).foldl (fun a j =>
      if k.testBit (520-j) then inc (dbl a) else dbl a) init) (k/2^(521-i)) by
    simpa only [Nat.sub_self,pow_zero,Nat.div_one] using highBits 521 (by decide)
  intro i bound
  induction i with
  | zero =>
    rw [Nat.sub_zero,Nat.div_eq_of_lt small]
    exact zero
  | succ i ih =>
    rw [List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.zero_add]
    have h := twice _ _ (ih (by omega))
    rw [show 521-i = 520-i+1 by omega,pow_succ,← Nat.div_div_eq_div_mul] at h
    rw [show 521-(i+1) = 520-i by omega,Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    generalize k/2^(520-i) = x at *
    split
    · have eq : 2*(x/2)+1 = x := by omega
      exact eq ▸ next _ _ h
    · have eq : 2*(x/2) = x := by omega
      exact eq ▸ h

theorem inverse_eq (x : Nat) : inverse x = x^(p-2)%p := by
  have step (a : Prop) [Decidable a] (b c : Nat) :
      (if a then pure (ForInStep.yield b) else pure (ForInStep.yield c) : Id _) =
        pure (ForInStep.yield (if a then b else c)) := by split <;> rfl
  simp only [inverse,Std.Legacy.Range.forIn_eq_forIn_range',step,List.forIn_pure_yield_eq_foldl,
    pure_bind,Id.run_pure]
  apply scan_bits (p-2) (by decide) 1 (fun z => z*z%p) (fun z => z*x%p)
    (fun z k => z = x^k%p)
  · rfl
  · rintro _ k rfl
    rw [two_mul,pow_add,Nat.mul_mod_mod,Nat.mod_mul_mod]
  · rintro _ k rfl
    rw [pow_succ,Nat.mod_mul_mod]

private def runBase (k : Nat) :=
  (List.range' 0 521).foldl (fun a i =>
    if k.testBit (520-i) then addG (double a) else double a) (⟨1,1,0⟩ : J)

private theorem run_correct (k : Nat) (small : k < 2^521) :
    (runBase k).encodes (k • generator) := by
  apply scan_bits k small _ double addG (fun a z => a.encodes (z • generator))
  · rw [zero_nsmul]
    exact ⟨by decide,rfl⟩
  · intro a z h
    rw [two_mul,add_smul]
    exact J.double_correct a _ h
  · intro a z h
    rw [succ_nsmul]
    exact J.addG_correct a _ h

private theorem base_eq (k : Nat) :
    let a := runBase k
    let z := inverse a.z
    base k = ⟨a.x*z^2%p,a.y*z^3%p,a.z*z%p⟩ := by
  have step (a : Prop) [Decidable a] (b c : J) :
      (if a then pure (ForInStep.yield b) else pure (ForInStep.yield c) : Id _) =
        pure (ForInStep.yield (if a then b else c)) := by split <;> rfl
  simp only [base,Std.Legacy.Range.forIn_eq_forIn_range',step,List.forIn_pure_yield_eq_foldl,
    pure_bind,Id.run_pure]
  rfl

-- Convert the Jacobian normalization to ordinary field division.
private theorem normalize (x z j : Nat) :
    x*(inverse z)^j%p = ((x : K)/(z : K)^j).val := by
  have inv : (z : K)^(p-2) = (z : K)⁻¹ := by
    by_cases hz : (z : K) = 0
    · rw [hz,zero_pow (by decide : p-2 ≠ 0),inv_zero]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,show p-2+1 = modulus-1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hz
  have h : (inverse z : K) = (z : K)⁻¹ := by
    rw [inverse_eq,← modulus_eq,ZMod.natCast_mod,Nat.cast_pow]
    rw [← modulus_eq] at inv
    exact inv
  rw [div_eq_mul_inv,← inv_pow,← h,← Nat.cast_pow,← Nat.cast_mul,ZMod.val_natCast,modulus_eq]

theorem base_correct (k : Nat) (small : k < 2^521) (x y : K)
    (h : curve.Nonsingular x y) (point : k • generator = .some x y h) :
    base k = ⟨x.val,y.val,1⟩ := by
  have rep := run_correct k small
  rw [point] at rep
  obtain ⟨bound,eq⟩ := rep
  split at eq
  · simp [xyz] at eq
  rename_i live
  simp only [xyz,Projective.XYZ.mk.injEq] at eq
  have nz : ((runBase k).z : K) ≠ 0 := by
    intro zero
    apply live
    simpa only [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt bound,ZMod.val_zero]
      using congrArg ZMod.val zero
  have last := normalize (runBase k).z (runBase k).z 1
  rw [pow_one,pow_one,div_self nz,ZMod.val_one] at last
  have expand := base_eq k
  dsimp only at expand
  rw [expand,normalize,normalize,← eq.1,← eq.2.1,last]

-- The generator is the same in both models. For every legal
-- secret the compressed encoding agrees, including its prefix.
theorem compressed_agreement (d : Nat) (small : d < n) (nonzero : d ≠ 0) :
    Triple.compressedBytes (Triple.accumulate d 105) = some (compressed d) := by
  obtain ⟨finite,x,y,h,point,eq⟩ := Triple.publicKey_correct d small nonzero
  simp only [Prod.mk.injEq] at eq
  rw [Triple.compressedBytes,ite_eq_right finite,eq.1,eq.2,compressed,
    base_correct d (lt_trans small (by decide)) x y h point]
  congr 2
  apply Array.ext
  · simp
  intro i hi _
  simp at hi
  obtain rfl : i = 0 := by omega
  simp

theorem normal_agreement (sp : Profile) (d : Nat) (cc pk t chain : Bytes) (i : Nat)
    (small : d < n) (nz : d ≠ 0) (normal : i < 2^31)
    (parent : Triple.compressedBytes (Triple.accumulate d 105) = some pk)
    (wire : t = be 66 (split sp "hd/normal" [cc,pk,be 4 i]).1)
    (tail : chain = (split sp "hd/normal" [cc,pk,be 4 i]).2) :
    child sp (d,cc) i = ((d+num t)%n,chain) := by
  have result := normal_child sp d cc pk t chain i small nz normal parent wire tail
  exact result.2.2.2.1 (Option.some.inj (parent.symm.trans (compressed_agreement d small nz)))

theorem base_infinity (k : Nat) (small : k < 2^521) (zero : k • generator = 0) :
    base k = ⟨0,0,0⟩ := by
  have rep := (run_correct k small).2
  rw [zero,WeierstrassCurve.Affine.Point.zero_def] at rep
  have hz : (runBase k).z = 0 := by
    split at rep
    · assumption
    simp [xyz] at rep
  have expand := base_eq k
  dsimp only at expand
  have vanish (x k : Nat) (hx : x = 0) (hk : k ≠ 0) : x^k%p = 0 := by
    rw [hx,zero_pow hk,Nat.zero_mod]
  have inv : inverse (runBase k).z = 0 :=
    (inverse_eq _).trans (vanish _ _ hz (by decide : p-2 ≠ 0))
  rw [expand,inv]
  simp

theorem oracle_even (d : Nat) (small : d < n) (nz : d ≠ 0) :
    Triple.evenEncoding d (signed d (base d).y) (be 66 (base d).x) := by
  obtain ⟨_,x,y,h,point,eq⟩ := Triple.publicKey_correct d small nz
  simp only [Prod.mk.injEq] at eq
  rw [base_correct d (lt_trans small (by decide)) x y h point]
  simp only [Triple.evenEncoding,eq.1,eq.2,and_self]

-- The vector generator has no failure result. Restrict the theorem
-- to the signing path that has a valid secret and a nonzero nonce.
theorem oracle_signature (sp : Profile) (d : Nat) (m aux : Bytes)
    (small : d < n) (nz : d ≠ 0) :
    let pk := be 66 (base d).x
    let a := signed d (base d).y
    let mask := derive sp 66 "schnorr/aux" [aux]
    let masked := (be 66 a).zipWith (· ^^^ ·) mask
    let k := hash sp "schnorr/nonce" [masked,pk,m]
    k ≠ 0 → ∃ r s : Bytes, r.size = 66 ∧ s.size = 66 ∧
      schnorr sp d m aux = r ++ s ∧ Triple.accepts sp pk m r s := by
  intro pk a mask masked k nonzero
  let r := be 66 (base k).x
  let e := hash sp "schnorr/challenge" [r,pk,m]
  let b := signed k (base k).y
  have bound : k < n := Nat.mod_lt _ prime_n.pos
  refine ⟨r,be 66 (response b e a),by simp [r,be],by simp [be],rfl,?_⟩
  exact Triple.response_accepted sp pk m r d a k b small nz bound nonzero
    (oracle_even d small nz) (oracle_even k bound nonzero)

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.inverse_eq, ``P521.Spec.base_correct, ``P521.Spec.base_infinity,
      ``P521.Spec.normal_agreement, ``P521.Spec.oracle_signature] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
