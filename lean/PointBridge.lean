import Tangent

namespace P521.Spec.Triple
open P521.Projective

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private theorem cast_mod (x : Nat) : ((x%p : Nat) : K) = x := by
  rw [← modulus_eq,ZMod.natCast_mod]

-- Each subtrahend is a reduced field operation. This keeps natural
-- subtraction from saturating before the cast to the field.
private theorem cast_sub (x y : Nat) (hy : y < p) :
    ((minus x y : Nat) : K) = (x : K)-y := by
  rw [minus,cast_mod,Nat.cast_sub (by omega),Nat.cast_add,
    ← modulus_eq,ZMod.natCast_self,add_zero]

-- Compare the same reduced cross products that the Go method computes.
-- The representation hypotheses exclude the all-zero triple.
theorem equal_correct (a b : Triple) {q r : curve.Point}
    (ha : represents a.coords q) (hb : represents b.coords r) :
    (mul a.x b.z = mul b.x a.z ∧ mul a.y b.z = mul b.y a.z) ↔ q = r := by
  have same (x y u v : Nat) :
      mul x y = mul u v ↔ (x : K)*y = (u : K)*v := by
    constructor
    · intro h
      simpa only [mul,cast_mod,Nat.cast_mul] using congrArg (fun m : Nat => (m : K)) h
    · intro h
      simpa only [mul,← Nat.cast_mul,ZMod.val_natCast,modulus_eq] using congrArg ZMod.val h
  rw [same,same]
  exact cross_products ha hb

-- A solution of the cubic has nonzero y. The no-root certificate
-- rules out the only way the two choices of sign could coincide.
theorem of_cubic (x y : K) (h : y^2 = x^3-3*x+curve.a₆) :
    curve.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff,WeierstrassCurve.Affine.equation_iff]
  constructor
  · simpa [curve,sub_eq_add_neg] using h
  right
  simp only [curve,zero_mul,sub_zero]
  intro same
  have twice : 2*y = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp same
  rw [(mul_eq_zero.mp twice).resolve_left (by decide)] at h
  apply no_root x
  linear_combination -h

-- Work with the natural residues returned by the Go field operations.
-- The parity bit chooses exactly one root, even if the first candidate
-- from repeated squaring has the other parity.
theorem lift_correct (x bit : Nat) :
    let rhs := (((x*x%p + p - 3)%p*x)%p + coeffB)%p
    let y := rhs^(2^519)%p
    let chosen := if y%2 = bit then y else (p-y)%p
    ((x < p ∧ bit ≤ 1 ∧ y*y%p = rhs) ↔
      ∃ v : K, x < p ∧ curve.Nonsingular x v ∧ v.val%2 = bit) ∧
    (∀ v : K, curve.Nonsingular x v → v.val%2 = bit → chosen = v.val) := by
  intro rhs y chosen
  have cast : (rhs : K) = (x : K)^3 - 3*x + curve.a₆ := by
    change (↑(add (mul (minus (mul x x) 3) x) coeffB) : K) = _
    rw [add,cast_mod,Nat.cast_add,mul,cast_mod,Nat.cast_mul,cast_sub _ _ (by decide),
      mul,cast_mod,Nat.cast_mul,Nat.cast_ofNat]
    change _ = _ - _ + (coeffB : K)
    ring
  have yr : (y : K) = ((x : K)^3 - 3*x + curve.a₆)^(2^519 : Nat) := by
    unfold y
    rw [cast_mod,Nat.cast_pow,cast]
  have check : y*y%p = rhs ↔ (y : K)^2 = (x : K)^3 - 3*x + curve.a₆ := by
    rw [← cast,sq]
    constructor
    · intro h
      simpa only [cast_mod,Nat.cast_mul] using congrArg (fun m : Nat => (m : K)) h
    · intro h
      have lt : rhs < p := Nat.mod_lt _ (by decide)
      simpa only [← Nat.cast_mul,ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt lt]
        using congrArg ZMod.val h
  have yval : (y : K).val = y := by
    rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt (show y < p from Nat.mod_lt _ (by decide))]
  constructor
  · constructor
    · rintro ⟨hx,hb,hs⟩
      have h := of_cubic _ _ (check.mp hs)
      by_cases parity : y%2 = bit
      · exact ⟨y,hx,h,by rwa [yval]⟩
      have nz : (y : K) ≠ 0 := fun e => no_vertical_tangent h (by rw [e,neg_zero])
      refine ⟨-(y : K),hx,of_cubic _ _ (by rw [neg_sq]; exact check.mp hs),?_⟩
      rw [parity_flip _ nz,yval]
      omega
    · rintro ⟨v,hx,h,parity⟩
      refine ⟨hx,by omega,check.mpr ?_⟩
      rw [yr]
      exact (root_check _).mpr ⟨v,cubic h⟩
  · intro v h parity
    have recovers := lift_recovers h
    dsimp only at recovers
    rw [← yr,yval,parity] at recovers
    unfold chosen
    by_cases same : y%2 = bit
    · rw [ite_eq_left same] at recovers ⊢
      exact yval.symm.trans (congrArg ZMod.val recovers)
    · rw [ite_eq_right same] at recovers ⊢
      refine Eq.trans ?_ (congrArg ZMod.val recovers)
      have nz : (y : K) ≠ 0 := by
        intro zero
        rw [zero,neg_zero] at recovers
        exact no_vertical_tangent h (by rw [← recovers,neg_zero])
      let _ : NeZero (y : K) := ⟨nz⟩
      rw [ZMod.val_neg_of_ne_zero,yval,modulus_eq]
      have pos : y ≠ 0 := fun e => nz (by rw [e,Nat.cast_zero])
      exact Nat.mod_eq_of_lt (Nat.sub_lt (by decide : 0 < p) (Nat.pos_of_ne_zero pos))

theorem sum_correct (a b : Triple) {q r : curve.Point}
    (ha : represents a.coords q) (hb : represents b.coords r) :
    represents (a.sum b).coords (q+r) := by
  have eq : (a.sum b).coords = plus curve.a₆ a.coords b.coords := by
    simp (disch := apply Nat.mod_lt; decide) only [coords,sum,plus,cast_sub,
      add,mul,triple,cast_mod,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    rfl
  rw [eq]
  exact addition ha hb

theorem twice_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q) :
    represents a.twice.coords (2 • q) := by
  have eq : a.twice.coords = Spec.twice a.coords := by
    simp (disch := apply Nat.mod_lt; decide) only [coords,twice,Spec.twice,cast_sub,
      add,mul,triple,cast_mod,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,XYZ.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> (try simp only [curve]) <;> ring
  rw [eq]
  exact doubling ha

theorem row_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q)
    (i : Nat) : represents (a.row i).coords (i • q) := by
  induction i using Nat.strong_induction_on
  rename_i i ih
  rw [row]
  split
  · subst i
    rw [zero_smul ℕ q]
    exact ⟨1,one_ne_zero,by simp [coords,scale,xyz]⟩
  split
  · subst i
    simpa using ha
  have d := twice_correct _ (ih (i/2) (by omega))
  rw [← mul_smul] at d
  dsimp only
  split
  · rwa [show 2 * (i / 2) = i by omega] at d
  · have h := sum_correct _ _ d ha
    rwa [← succ_nsmul,show 2 * (i / 2) + 1 = i by omega] at h

theorem scanDigits_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q)
    (k n : Nat) (hk : k < 2 * 16^n) : represents (a.scanDigits k n).coords (k • q) := by
  induction n generalizing k with
  | zero =>
    rw [scanDigits]
    split
    · subst k
      rw [zero_smul ℕ q]
      exact ⟨1,one_ne_zero,by simp [coords,scale,xyz]⟩
    · rw [show k = 1 by omega,one_smul]
      exact ha
  | succ n ih =>
    rw [pow_succ] at hk
    have h := ih (k/16) (by omega)
    have d := twice_correct _ (twice_correct _ (twice_correct _ (twice_correct _ h)))
    have next := sum_correct _ _ d (row_correct a ha (k%16))
    simp only [← mul_smul,← add_smul] at next
    rw [scanDigits]
    rwa [show 2 * (2 * (2 * (2 * (k/16)))) + k%16 = k by omega] at next

theorem mul_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q)
    (k : Nat) (hk : k < 2^521) : represents (a.scanDigits k 130).coords (k • q) :=
  scanDigits_correct a ha k 130 hk

theorem signedRow_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q)
    (d sign : Nat) :
    represents (a.signedRow d sign).coords (if sign = 0 then d • q else -(d • q)) := by
  have h := row_correct a ha d
  unfold signedRow
  dsimp only
  split
  · exact h
  · have neg (y : Nat) : (((p-y%p)%p : Nat) : K) = -(y : K) := by
      rw [cast_mod,Nat.cast_sub (Nat.mod_lt _ (by decide : 0 < p)).le,
        cast_mod,← modulus_eq,ZMod.natCast_self,zero_sub]
    simp only [coords,neg]
    exact negate_coordinates h

theorem generatorPower_correct (i : Nat) :
    represents (generatorPower i).coords ((32^i : Nat) • generator) := by
  induction i with
  | zero =>
    rw [pow_zero,one_smul]
    exact ⟨1,one_ne_zero,by simp [scale,coords,generatorPower,xyz,generator]⟩
  | succ i ih =>
    have h := twice_correct _ (row_correct _ ih 16)
    rw [← mul_smul,← mul_smul] at h
    rw [generatorPower,pow_succ']
    exact h

-- The part still owed by the accumulator includes the incoming carry.
theorem accumulate_correct (k i : Nat) :
    ∃ r : curve.Point, represents (accumulate k i).coords r ∧
      r + (k/32^i + carryIn k i) • ((32^i : Nat) • generator) = k • generator := by
  induction i with
  | zero =>
    refine ⟨0,⟨1,one_ne_zero,by simp [coords,accumulate,scale,xyz]⟩,?_⟩
    simp [carryIn]
  | succ i ih =>
    obtain ⟨r,hr,eq⟩ := ih
    have h := signedRow_correct _ (generatorPower_correct i)
      (magnitude (k/32^i) (carryIn k i)) (signBit (k/32^i))
    refine ⟨r + term ((32^i : Nat) • generator) (k/32^i) (carryIn k i),
      sum_correct _ _ hr h,?_⟩
    have shift : ((32^(i+1) : Nat) • generator) = 32 • ((32^i : Nat) • generator) := by
      rw [← mul_smul,pow_succ']
    rw [shift,pow_succ,← Nat.div_div_eq_div_mul,carryIn,add_assoc,
      recode _ _ _ (carry_bound k i),eq]

theorem mulBase_correct (k : Nat) (hk : k < 2^521) :
    represents (accumulate k 105).coords (k • generator) := by
  obtain ⟨r,h,eq⟩ := accumulate_correct k 105
  have last : carryIn k 105 = 0 := by
    rw [carryIn,signBit]
    omega
  rw [last,show k/32^105 = 0 by omega] at eq
  simp at eq
  exact eq ▸ h

-- A valid private key cannot reach the infinity branch of compressed.
-- The affine residues used for the prefix and x bytes are those of kG.
theorem publicKey_correct (k : Nat) (small : k < n) (nonzero : k ≠ 0) :
    let a := accumulate k 105
    a.z ≠ 0 ∧ ∃ x y : K, ∃ h : curve.Nonsingular x y,
      k • generator = .some x y h ∧
      (a.x*a.z^(p-2)%p,a.y*a.z^(p-2)%p) = (x.val,y.val) := by
  intro a
  have rep : represents a.coords (k • generator) :=
    mulBase_correct k (Nat.lt_trans small (by decide))
  have finite : k • generator ≠ 0 := by
    intro eq
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr eq
    rw [generator_order] at hd
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nonzero) small hd
  constructor
  · intro zero
    apply finite
    apply (infinity_test rep).mp
    simp only [coords,zero,Nat.cast_zero]
  · cases e : k • generator with
    | zero => exact False.elim (finite e)
    | some x y h =>
      rw [e] at rep
      exact ⟨x,y,h,rfl,affine_residues a.x a.y a.z rep⟩

-- Both scalar multiplications use the window sizes in Profile.Verify.
private theorem windows_bound (a : Triple) (e i : Nat) : (windows a e i).z < p := by
  cases i with
  | zero => exact (by decide : 0 < p)
  | succ i =>
    rw [windows]
    exact Nat.mod_lt _ (by decide)

theorem windows_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q)
    (e i : Nat) (he : e < 16^i) : represents (windows a e i).coords (e • q) := by
  induction i generalizing e with
  | zero =>
    rw [show e = 0 by omega,zero_smul ℕ q,windows]
    exact ⟨1,one_ne_zero,by simp [coords,Projective.scale,xyz]⟩
  | succ i ih =>
    rw [pow_succ] at he
    have d := fourDoubles_correct _ (ih (e/16) (by omega)) (windows_bound _ _ _)
    have next := sum_correct _ _ d (row_correct a ha (e%16))
    rw [← mul_smul,← add_smul,show 16 * (e/16) + e%16 = e by omega] at next
    rw [windows]
    exact next

theorem mulChallenge_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q)
    (e : Nat) (he : e < 2^256) : represents (a.mulChallenge e).coords (e • q) :=
  windows_correct a ha e 64 he

theorem mulChallenge_agrees (a : Triple) {q : curve.Point} (ha : represents a.coords q)
    (e : Nat) (he : e < 2^256) :
    let b := a.mulChallenge e
    let c := a.scanDigits e 64
    mul b.x c.z = mul c.x b.z ∧ mul b.y c.z = mul c.y b.z :=
  (equal_correct _ _ (mulChallenge_correct a ha e he)
    (scanDigits_correct a ha e 64 (lt_trans he (by decide)))).mpr rfl


-- The final addition in windows reduces y before natural subtraction.
theorem schnorr_nonce_correct (key : Triple) {q : curve.Point}
    (hkey : represents key.coords q) (s e : Nat) (hs : s < n) (he : e < 2^256) :
    let t := key.mulChallenge e
    let r := (accumulate s 105).sum ⟨t.x,(p-t.y)%p,t.z⟩
    represents r.coords (s • generator - e • q) := by
  intro t r
  have reduced (a b : Triple) : (a.sum b).y < p := Nat.mod_lt _ (by decide)
  have small : t.y < p := by
    unfold t
    rw [mulChallenge, windows]
    exact reduced _ _
  have neg : (((p-t.y)%p : Nat) : K) = -(t.y : K) := by
    rw [cast_mod,Nat.cast_sub small.le,
      ← modulus_eq,ZMod.natCast_self,zero_sub]
  rw [sub_eq_add_neg]
  apply sum_correct _ _ (mulBase_correct s (Nat.lt_trans hs (by decide)))
  simp only [coords,neg]
  exact negate_coordinates (mulChallenge_correct key hkey e he)

open WeierstrassCurve.Affine in
-- Keep the comparison byte-for-byte, as in the final Go return.
theorem nonce_matches_correct (a b : Triple) {q : curve.Point}
    (h : represents (a.sum b).coords q) (r : Array UInt8) :
    let t := a.sum b
    (t.z ≠ 0 ∧ pack ⟨t.x*t.z^(p-2)%p,t.y*t.z^(p-2)%p,1⟩ = r) ↔
      match q with
      | .zero => False
      | .some x y _ => pack ⟨x.val,y.val,1⟩ = r := by
  intro t
  have small : t.z < p := Nat.mod_lt _ (by decide)
  have inf : t.z = 0 ↔ q = 0 := by
    rw [← infinity_test h]
    change t.z = 0 ↔ (t.z : K) = 0
    constructor
    · intro hz
      rw [hz,Nat.cast_zero]
    · intro hz
      simpa only [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt small,ZMod.val_zero]
        using congrArg ZMod.val hz
  have pair := affine_residues t.x t.y t.z h
  cases q with
  | zero => simp [ne_eq,inf,Point.zero_def]
  | some x y hn =>
    simp only [Prod.mk.injEq] at pair
    rw [pair.1,pair.2]
    simp [ne_eq,inf,Point.zero_def]

-- The verifier accepts exactly the finite nonce obtained from
-- sG - eP. Quantifying over the key ordinate also covers lift failure.
open WeierstrassCurve.Affine in
theorem accepts_correct (sp : Profile) (pk m r sBytes : Bytes) :
    let x := num pk % 2^527
    let bit := num pk / 2^527
    let s := num sBytes
    let e := shortChallenge sp [r,pk,m]
    accepts sp pk m r sBytes ↔
      x < p ∧ s < n ∧
      ∃ y : K, ∃ h : curve.Nonsingular x y, y.val%2 = bit ∧
        match s • generator - e • (Point.some _ _ h : curve.Point) with
        | .zero => False
        | .some u v _ => pack ⟨u.val,v.val,1⟩ = r := by
  intro x bit s e
  let rhs := (((x*x%p + p - 3)%p*x)%p + coeffB)%p
  let root := rhs^(2^519)%p
  let key : Triple := ⟨x,if root%2 = bit then root else (p-root)%p,1⟩
  let t := key.mulChallenge e
  let neg : Triple := ⟨t.x,(p-t.y)%p,t.z⟩
  have lift : ((x < p ∧ bit ≤ 1 ∧ root*root%p = rhs) ↔
      ∃ v : K, x < p ∧ curve.Nonsingular x v ∧ v.val%2 = bit) ∧
      (∀ v : K, curve.Nonsingular x v → v.val%2 = bit → key.y = v.val) := by
    unfold key root rhs
    have hl := lift_correct x bit
    dsimp only at hl ⊢
    exact hl
  have check (y : K) (h : curve.Nonsingular x y) (parity : y.val%2 = bit) (hs : s < n) :
      represents ((accumulate s 105).sum neg).coords
        (s • generator - e • (Point.some _ _ h : curve.Point)) := by
    have rep : represents key.coords (Point.some _ _ h) := by
      refine ⟨1,one_ne_zero,?_⟩
      have eq : key.y = y.val := lift.2 y h parity
      simp only [coords,eq,xyz,scale,one_mul,ZMod.natCast_zmod_val]
      change (⟨(x : K),y,((1 : Nat) : K)⟩ : XYZ K) = _
      rw [Nat.cast_one]
    exact schnorr_nonce_correct key rep s e hs (shortChallenge_lt sp [r,pk,m])
  have matchNonce (a b : Triple) (q : curve.Point) (h : represents (a.sum b).coords q) :
      let t := a.sum b
      (t.z ≠ 0 ∧ pack ⟨t.x*t.z^(p-2)%p,t.y*t.z^(p-2)%p,1⟩ = r) ↔
        (fun z : curve.Point => match z with
          | .zero => False
          | .some u v _ => pack ⟨u.val,v.val,1⟩ = r) q := by
    cases q <;> exact nonce_matches_correct a b h r
  unfold accepts
  dsimp only
  change ((x < p ∧ bit ≤ 1 ∧ root*root%p = rhs) ∧ s < n ∧
    let a := (accumulate s 105).sum neg
    a.z ≠ 0 ∧ pack ⟨a.x*a.z^(p-2)%p,a.y*a.z^(p-2)%p,1⟩ = r) ↔ _
  constructor
  · rintro ⟨valid,hs,nonce⟩
    obtain ⟨y,hx,h,parity⟩ := lift.1.mp valid
    exact ⟨hx,hs,y,h,parity,(matchNonce _ _ _ (check y h parity hs)).mp nonce⟩
  · rintro ⟨hx,hs,y,h,parity,nonce⟩
    exact ⟨lift.1.mpr ⟨y,hx,h,parity⟩,hs,
      (matchNonce _ _ _ (check y h parity hs)).mpr nonce⟩

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.of_cubic, ``P521.Spec.Triple.accepts_correct, ``P521.Spec.Triple.schnorr_nonce_correct, ``P521.Spec.Triple.nonce_matches_correct,
      ``P521.Spec.Triple.fourDoubles_correct, ``P521.Spec.Triple.mulChallenge_correct,
      ``P521.Spec.Triple.mulChallenge_agrees, ``P521.Spec.Triple.publicKey_correct,
      ``P521.Spec.Triple.lift_correct, ``P521.Spec.Triple.equal_correct, ``P521.Spec.Triple.sum_correct, ``P521.Spec.Triple.twice_correct,
      ``P521.Spec.Triple.mul_correct, ``P521.Spec.Triple.signedRow_correct,
      ``P521.Spec.Triple.generatorPower_correct, ``P521.Spec.Triple.mulBase_correct] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
