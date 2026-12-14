import Adaptor
import SchnorrCurve
import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman

/-!
A public transcript with a common packed nonce gives a discrete log
for the adaptor point. The player chooses the key, message, nonce and
both responses after seeing the point. This experiment supplies no
pre-signing oracle and makes no claim about different nonce points.
-/
namespace P521.Spec.Security.AdaptorPair

open SchnorrCurve OracleComp DiffieHellman
open scoped ENNReal

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

private theorem unpack_point (b : PackedPoint) :
    unpack b.val = some (affinePoint (point b)) := by
  obtain ⟨x,y,h,eq,hx,hy⟩ := point_packed b
  rw [eq,← Batch.packed_bytes b.property.1 hx hy]
  exact unpack_pack x y h

private theorem negate_point (t : Point) :
    negate (affinePoint t) = affinePoint (-t) := by
  cases t with
  | zero => change negate (affinePoint 0) = affinePoint (-0); rw [neg_zero]; rfl
  | some x y h =>
    simp only [WeierstrassCurve.Affine.Point.neg_some,affinePoint,negate,neg_y,J.mk.injEq]
    have bound : sub 0 y.val < modulus := by
      exact lt_of_lt_of_eq (Nat.mod_lt _ (by decide : 0 < p)) modulus_eq.symm
    have eq := congrArg ZMod.val (cast_sub 0 y.val)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt bound] using eq

-- Here the equation comes from the executable pre-verifier, including
-- its rejection of a commitment equal to the adaptor point.
theorem pre_equation (sp : Profile) (pk r : PackedPoint) (m : Bytes) (z : Scalar)
    (t : Point) (tp : Bytes) (wire : raw t = some tp)
    (ok : preVerify sp pk.val m tp (r.val ++ be 66 z.val) = true) :
    z • generator - challenge sp pk.val m r.val • point pk = point r - t ∧ point r ≠ t := by
  have target : unpack tp = some (affinePoint t) := by
    cases t with
    | zero => contradiction
    | some x y h =>
      cases Option.some.inj wire
      exact unpack_pack x y h
  have val := Triple.num_be 66 z.val (lt_trans z.val_lt (by decide))
  have prep := equation_some sp pk.val m r.val (be 66 z.val) r.property.1 (by simp [be])
    _ _ (unpack_point pk) (unpack_point r) (by rw [val]; exact z.val_lt)
  rw [val] at prep
  have sum : plus [affinePoint (point r),negate (affinePoint t)] =
      affinePoint (point r - t) := by
    rw [negate_point,sub_eq_add_neg]
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      using plus_correct [point r,-t]
  have diff := difference z.val (hash sp "schnorr/challenge" [r.val,pk.val,m]) (point pk)
    z.val_lt (Nat.mod_lt _ prime_n.pos)
  simp only [preVerify,prep,target,sum,diff,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨nz,hz⟩,hx⟩,hy⟩ := ok
  constructor
  · rw [scalar_action z,challenge,nat_action]
    apply affine_injective
    have ext (a b : J) (x : a.x = b.x) (y : a.y = b.y) (z : a.z = b.z) : a = b := by
      cases a; cases b
      rw [J.mk.injEq]
      exact ⟨x,y,z⟩
    exact ext _ _ hx hy hz
  · intro e
    rw [e,sub_self] at nz
    exact nz rfl

structure Transcript where
  pk : PackedPoint
  message : Bytes
  nonce : PackedPoint
  pre : Scalar
  signed : Scalar

def wins (sp : Profile) (t : Point) (a : Transcript) : Prop :=
  ∃ tp, raw t = some tp ∧
    preVerify sp a.pk.val a.message tp (a.nonce.val ++ be 66 a.pre.val) = true ∧
    verify sp a.pk.val a.message (a.nonce.val ++ be 66 a.signed.val) = true

theorem extract_correct {sp : Profile} {t : Point} {a : Transcript} (ok : wins sp t a) :
    (a.signed - a.pre) • generator = t := by
  obtain ⟨tp,wire,pre,sig⟩ := ok
  have first := (pre_equation sp _ _ _ _ t tp wire pre).1
  have last := (verify_valid sp _ _ _ _).mp sig
  rw [sub_eq_iff_eq_add] at first
  rw [sub_smul,last,first]
  abel

-- The executable extractor checks the common R, both scalar ranges and
-- the public image of the recovered scalar before returning its bytes.
theorem extract_wire {sp : Profile} {t : Point} {a : Transcript} {tp : Bytes}
    (ok : wins sp t a) (wire : raw t = some tp) :
    extract (a.nonce.val ++ be 66 a.pre.val) (a.nonce.val ++ be 66 a.signed.val) tp =
      some (be 66 (a.signed - a.pre).val) := by
  obtain ⟨plen,pr,pz⟩ := split_sig a.nonce.val (be 66 a.pre.val) a.nonce.property.1 (by simp [be])
  obtain ⟨slen,sr,ss⟩ := split_sig a.nonce.val (be 66 a.signed.val) a.nonce.property.1 (by simp [be])
  have scalar (x : Scalar) : num (be 66 x.val) = x.val :=
    Triple.num_be _ _ (lt_trans x.val_lt (by decide))
  have diff : (a.signed.val + n - a.pre.val)%n = (a.signed - a.pre).val := by
    have h : a.pre.val ≤ a.signed.val + n := le_trans a.pre.val_lt.le (Nat.le_add_left _ _)
    have eq : ((a.signed.val + n - a.pre.val : Nat) : Scalar) = a.signed - a.pre := by
      rw [Nat.cast_sub h,Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    exact (ZMod.val_natCast _ _).symm.trans (congrArg ZMod.val eq)
  have log := extract_correct ok
  rw [scalar_action] at log
  have nz : (a.signed - a.pre).val ≠ 0 := by
    intro e
    rw [← log,e,zero_smul ℕ generator] at wire
    cases wire
  have same : pack (base (a.signed - a.pre).val) = tp := by
    rw [base_affine _ (a.signed - a.pre).val_lt,log]
    cases t with
    | zero => cases wire
    | some => exact Option.some.inj wire
  simp only [extract,plen,slen,pr,sr,pz,ss,scalar,a.pre.val_lt,a.signed.val_lt,
    diff,ne_eq,nz,same,unpack_point,and_self,guard_true,pure_bind]
  rfl

noncomputable section

local instance : SampleableType Scalar := SampleableType.ofFintype _

def solver (adv : Point → ProbComp Transcript) : DLogAdversary Scalar Point :=
  fun _ t => (fun a => a.signed - a.pre) <$> adv t

theorem success_le_dlog (sp : Profile) (adv : Point → ProbComp Transcript) :
    Pr{let d ← $ᵗ Scalar; let a ← adv (d • generator)}[wins sp (d • generator) a] ≤
      Pr{let ok ← dlogExperiment generator (solver adv)}[ok = true] := by
  let experiment : ProbComp (Scalar × Transcript) := do
    let d ← $ᵗ Scalar
    let a ← adv (d • generator)
    return (d,a)
  have bound := prEvent_mono experiment (fun x => wins sp (x.1 • generator) x.2)
    (fun x => x.2.signed - x.2.pre = x.1) (fun _ win => generator_bijective.1 (extract_correct win))
  simpa only [experiment,dlogExperiment,solver,monad_norm,Function.comp_def,decide_eq_true_eq]
    using bound

end
end P521.Spec.Security.AdaptorPair
