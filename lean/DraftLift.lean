import BatchInput
import Drafts

namespace P521.Spec
open WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private theorem squares (a i : Nat) (bound : a < p) :
    (List.range i).foldl (fun y _ => y*y%p) a = a^(2^i)%p := by
  induction i with
  | zero => rw [List.range_zero,List.foldl_nil,pow_zero,pow_one,Nat.mod_eq_of_lt bound]
  | succ i ih =>
    rw [List.range_succ,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,
      Nat.mul_mod_mod,Nat.mod_mul_mod,← sq,← pow_mul,← pow_succ]

theorem cast_sub (a b : Nat) : (sub a b : K) = (a : K)-b := by
  have lt := Nat.mod_lt b (by decide : 0 < p)
  rw [sub,← modulus_eq,ZMod.natCast_mod,Nat.cast_sub (by rw [modulus_eq]; omega),
    Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_mod]

-- The square-root loop runs for 519 steps. With either parity, the
-- recovered ordinate is exactly the one on the supplied point.
theorem liftX_recovers (bs : Bytes) (x y : K) (h : curve.Nonsingular x y)
    (size : bs.size = 66) (input : num bs = x.val) :
    liftX bs (y.val%2) = some ⟨x.val,y.val,1⟩ := by
  let u := sub (x.val^3 + coeffB) (3*x.val)
  have bound : u < p := Nat.mod_lt _ (by decide)
  have hx : x.val < p := modulus_eq ▸ x.val_lt
  have cast : (u : K) = x^3-3*x+curve.a₆ := by
    unfold u
    rw [cast_sub,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,Nat.cast_ofNat]
    change _ = x^3-3*x+(coeffB : K)
    ring
  let r := u^(2^519)%p
  have hr : r < p := Nat.mod_lt _ (by decide)
  have root : (r : K) = (x^3-3*x+curve.a₆)^(2^519 : Nat) := by
    unfold r
    rw [← modulus_eq,ZMod.natCast_mod,Nat.cast_pow,cast]
  have rv : (r : K).val = r := by rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt hr]
  have choose : (if r%2 = y.val%2 then r else sub 0 r) = y.val := by
    have recover := lift_recovers h
    dsimp only at recover
    rw [← root,rv] at recover
    split at recover
    · rename_i eq
      rw [ite_eq_left eq,← rv,recover]
    · rename_i ne
      rw [ite_eq_right ne,← recover,← zero_sub,← Nat.cast_zero (R := K),← cast_sub,
        ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt (show sub 0 r < p from Nat.mod_lt _ (by decide))]
  have check : y.val*y.val%p = u := by
    have eq : ((y.val*y.val : Nat) : K) = (u : K) := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,← sq,cubic h,cast]
    simpa only [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt bound] using congrArg ZMod.val eq
  unfold liftX
  simp only [input,size,hx,and_self,guard_true,pure_bind]
  rw [squares _ _ bound,choose]
  rw [check]
  simp only [u,and_self,guard_true,pure_bind]
  rfl

-- A successful lift checks the curve equation after choosing the
-- sign. The no-root proof excludes the singular case.
theorem liftX_sound (bs : Bytes) (parity : Nat) (q : J)
    (ok : liftX bs parity = some q) :
    bs.size = 66 ∧ ∃ x y : K, curve.Nonsingular x y ∧ num bs = x.val ∧
      y.val%2 = parity ∧ q = ⟨x.val,y.val,1⟩ := by
  let x := num bs
  let u := sub (x^3+coeffB) (3*x)
  let r := u^(2^519)%p
  let y := if r%2 = parity then r else sub 0 r
  have bu : u < p := Nat.mod_lt _ (by decide)
  have by' : y < p := by
    unfold y
    split <;> exact Nat.mod_lt _ (by decide)
  have vy : (y : K).val = y := by rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt by']
  unfold liftX guard at ok
  dsimp only at ok
  by_cases valid : bs.size = 66 ∧ num bs < p
  case neg =>
    rw [ite_eq_right valid] at ok
    contradiction
  rw [ite_eq_left valid,pure_bind,squares _ _ bu] at ok
  by_cases good : y*y%p = u ∧ y%2 = parity
  case neg =>
    rw [ite_eq_right good] at ok
    contradiction
  rw [ite_eq_left good,pure_bind] at ok
  have vx : (x : K).val = x := by rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt valid.2]
  refine ⟨valid.1,x,y,?_,vx.symm,by rw [vy]; exact good.2,?_⟩
  · apply Triple.of_cubic
    have eq := congrArg (fun v : Nat => (v : K)) good.1
    unfold u at eq
    simp only [← modulus_eq,ZMod.natCast_mod,cast_sub,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
      Nat.cast_ofNat] at eq
    change _ = _ - _ + (coeffB : K)
    linear_combination eq
  · rw [vx,vy]
    exact (Option.some.inj ok).symm

theorem num_bound (bs : Bytes) : num bs < 256^bs.size := by
  rw [← (show bs.toList.toArray = bs from Array.toArray_toList)]
  generalize bs.toList = xs
  rw [num,← Array.foldl_toList,List.toList_toArray,List.size_toArray]
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton xs x ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,pow_succ]
    have small := x.toNat_lt
    omega

-- Reading a 32-byte challenge loses no high bits, including when the
-- first byte is zero.
theorem shortChallenge_exact (sp : Profile) (parts : List Bytes)
    (len : (derive sp 32 "schnorr/challenge" parts).size = 32) :
    shortChallenge sp parts = num (derive sp 32 "schnorr/challenge" parts) := by
  have bound := num_bound (derive sp 32 "schnorr/challenge" parts)
  rw [len] at bound
  exact Nat.mod_eq_of_lt bound

private theorem num_x (a : Nat) (h : a < 2^527) : num (be 66 a) = a :=
  Triple.num_be _ _ (lt_trans h (by decide))

-- The sign bit selects the original y, even for an odd point.
theorem unpack_pack (x y : K) (h : curve.Nonsingular x y) :
    unpack (pack ⟨x.val,y.val,1⟩) = some ⟨x.val,y.val,1⟩ := by
  have hx : x.val < p := modulus_eq ▸ x.val_lt
  have small : x.val < 2^527 := lt_trans hx (by decide)
  have bound : (x.val + y.val%2 * 2^527) < 256^66 := by omega
  have lo : (x.val + y.val%2 * 2^527) % 2^527 = x.val := by omega
  have hi : (x.val + y.val%2 * 2^527) / 2^527 = y.val%2 := by omega
  change unpack (be 66 ((x.val + y.val%2 * 2^527))) = _
  rw [unpack, ite_eq_left (by simp [be]), Triple.num_be _ _ bound, lo, hi]
  exact liftX_recovers _ x y h (by simp [be]) (num_x _ small)

-- Any successful parse identifies a finite curve point and reproduces
-- every input byte, ruling out alternate encodings from reserved bits.
theorem unpack_sound (bs : Bytes) (q : J) (h : unpack bs = some q) :
    pack q = bs ∧ ∃ x y : K, curve.Nonsingular x y ∧ q = ⟨x.val,y.val,1⟩ := by
  unfold unpack at h
  split at h
  · rename_i size
    obtain ⟨_,x,y,onCurve,hx,hy,hq⟩ := liftX_sound _ _ _ h
    refine ⟨?_, x, y, onCurve, hq⟩
    rw [num_x _ (Nat.mod_lt _ (by decide))] at hx
    rw [hq]
    change be 66 (x.val + (y.val%2) * 2^527) = bs
    rw [← hx, hy, Nat.mul_comm, Nat.mod_add_div, ← size, Triple.be_num]
  · contradiction

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.liftX_recovers, ``P521.Spec.liftX_sound,
    ``P521.Spec.unpack_pack,``P521.Spec.unpack_sound,``P521.Spec.num_bound,
    ``P521.Spec.shortChallenge_exact] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
