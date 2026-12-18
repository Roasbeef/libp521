import MuSigIndividual
import MuSigOMDL

/-!
Represent a public point by coefficients of the generator, the honest
key and each published nonce pair. The coefficients are supplied by the
algebraic adversary. Point evaluation needs only public data.
-/
namespace P521.Spec.Security.MuSig.AGM

open SchnorrCurve Live.RawChallenge.Reservations
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

structure Form (q : Nat) where
  constant : Scalar
  key : Scalar
  first : Fin q → Scalar
  second : Fin q → Scalar

namespace Form

variable {q k : Nat}

def eval (f : Form q) (x : Scalar) (uv : Fin q → Scalar × Scalar) : Scalar :=
  f.constant + f.key * x + ∑ i, (f.first i * (uv i).1 + f.second i * (uv i).2)

def point (f : Form q) (X : Point) (pairs : Fin q → Point × Point) : Point :=
  f.constant • generator + f.key • X + ∑ i, (f.first i • (pairs i).1 + f.second i • (pairs i).2)

def Supported (f : Form q) (seen : Fin q → Prop) : Prop :=
  ∀ i, ¬ seen i → f.first i = 0 ∧ f.second i = 0

def honest : Form q := ⟨0,1,fun _ => 0,fun _ => 0⟩

/-- Apply the draft's weights, including the fixed one at index one. -/
def weighted (keys : Fin k → Form q) (w : WeightFork.Weights k) : Form q where
  constant := AffineFork.coeff (fun j => (keys j).constant) w
  key := AffineFork.coeff (fun j => (keys j).key) w
  first i := AffineFork.coeff (fun j => (keys j).first i) w
  second i := AffineFork.coeff (fun j => (keys j).second i) w

/-- The public tweak contributes only to the generator coefficient. -/
def signature (nonce : Form q) (keys : Fin k → Form q) (w : WeightFork.Weights k)
    (tweak challenge : Scalar) : Form q :=
  let a := weighted keys w
  ⟨nonce.constant + challenge * (a.constant + tweak),nonce.key + challenge * a.key,
   fun i => nonce.first i + challenge * a.first i,
   fun i => nonce.second i + challenge * a.second i⟩

theorem point_eval (f : Form q) (x : Scalar) (uv : Fin q → Scalar × Scalar) :
    f.point (x • generator) (OMDL.publish ∘ uv) = f.eval x uv • generator := by
  simp only [point,eval,Function.comp_apply,OMDL.publish,add_smul,mul_smul,Finset.sum_smul]

theorem honest_point (X : Point) (pairs : Fin q → Point × Point) :
    honest.point X pairs = X := by
  simp [point,honest,fun p : Point => zero_smul Scalar p]

/-- Later publication of further pairs cannot change an earlier point. -/
theorem Supported.congr {f : Form q} {seen : Fin q → Prop} (hs : f.Supported seen)
    (X : Point) {pairs pairs' : Fin q → Point × Point}
    (same : ∀ i, seen i → pairs i = pairs' i) : f.point X pairs = f.point X pairs' := by
  unfold point
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : seen i
  · rw [same i hi]
  simp [(hs i hi).1,(hs i hi).2,fun p : Point => zero_smul Scalar p]

theorem weighted_point (keys : Fin k → Form q) (w : WeightFork.Weights k)
    (X : Point) (pairs : Fin q → Point × Point) :
    (weighted keys w).point X pairs = WeightFork.sum (fun j => (keys j).point X pairs) w := by
  simp only [point,weighted,AffineFork.coeff,WeightFork.sum,Finset.sum_smul,mul_smul,
    smul_add,Finset.smul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]

theorem signature_point (nonce : Form q) (keys : Fin k → Form q) (w : WeightFork.Weights k)
    (tweak challenge : Scalar) (X : Point) (pairs : Fin q → Point × Point) :
    (signature nonce keys w tweak challenge).point X pairs =
      nonce.point X pairs + challenge •
        (WeightFork.sum (fun j => (keys j).point X pairs) w + tweak • generator) := by
  rw [← weighted_point]
  simp only [signature,point,add_smul,mul_smul,smul_add,Finset.smul_sum,Finset.sum_add_distrib]
  rw [smul_add challenge ((weighted keys w).constant • generator) (tweak • generator)]
  simp only [add_assoc,add_comm,add_left_comm]

theorem signature_eval {nonce : Form q} {keys : Fin k → Form q} {w : WeightFork.Weights k}
    {tweak challenge s x : Scalar} {uv : Fin q → Scalar × Scalar}
    (ok : s • generator = nonce.point (x • generator) (OMDL.publish ∘ uv) + challenge •
      (WeightFork.sum (fun j => (keys j).point (x • generator) (OMDL.publish ∘ uv)) w +
        tweak • generator)) : (signature nonce keys w tweak challenge).eval x uv = s := by
  apply generator_bijective.1
  change _ • generator = s • generator
  rw [← point_eval,signature_point,ok]

theorem signature_supported {nonce : Form q} {keys : Fin k → Form q} {seen : Fin q → Prop}
    (hn : nonce.Supported seen) (hk : ∀ j, (keys j).Supported seen)
    (w : WeightFork.Weights k) (tweak challenge : Scalar) :
    (signature nonce keys w tweak challenge).Supported seen := by
  intro i hi
  have zero (j) := hk j i hi
  simp [signature,weighted,AffineFork.coeff,(hn i hi).1,(hn i hi).2,
    fun j => (zero j).1,fun j => (zero j).2]

/-- The honest slot always contributes X, independent of the representations
    supplied for the other roster entries. -/
theorem roster_points {encoded : List Bytes} {d : Forgery.Key} {j : Fin encoded.length}
    {keys : Fin encoded.length → Form q} {pairs : Fin q → Point × Point}
    (slot : encoded[j] = pack (base d.val.val))
    (others : ∀ i, i ≠ j → (keys i).point (d.val • generator) pairs = Replay.points encoded i) :
    (fun i => (Function.update keys j honest i).point (d.val • generator) pairs) =
      Replay.points encoded := by
  funext i
  by_cases same : i = j
  · subst i
    rw [Function.update_self,honest_point,Replay.slot_point encoded d j slot]
  rw [Function.update_of_ne same,others i same]

def weights (sp : Profile) (encoded : List Bytes) : WeightFork.Weights encoded.length :=
  fun i => ↑(hash sp "musig/weight" [Triple.keyDigest sp encoded,encoded[i]])

/-- Use the submitted roster and tweak list, and the challenge computed by
    the packed verifier. Only the other keys and final nonce require
    representations from the adversary. -/
theorem wins_eval {sp : Profile} {d : Forgery.Key} {log : Log} {out : Output}
    {nonce : Form q} {keys : Fin out.ctx.keys.length → Form q} {uv : Fin q → Scalar × Scalar}
    {j : Fin out.ctx.keys.length} (slot : out.ctx.keys[j] = pack (base d.val.val))
    (others : ∀ i, i ≠ j → (keys i).point (d.val • generator) (OMDL.publish ∘ uv) =
      Replay.points out.ctx.keys i)
    (commitment : nonce.point (d.val • generator) (OMDL.publish ∘ uv) = SchnorrCurve.point out.nonce)
    (won : wins sp (pack (base d.val.val)) log out = true) :
    ∃ k, eligible sp (pack (base d.val.val)) log out = some k ∧
      (signature nonce (Function.update keys j honest) (weights sp out.ctx.keys)
        (tweakOffset out.ctx.tweaks) (challenge sp k.val out.message out.nonce.val)).eval d.val uv =
        out.response := by
  unfold wins at won
  split at won
  · contradiction
  rename_i k hk
  refine ⟨k,hk,signature_eval ?_⟩
  unfold eligible at hk
  obtain ⟨_,_,hk⟩ := Option.bind_eq_some_iff.mp hk
  obtain ⟨g,made,hk⟩ := Option.bind_eq_some_iff.mp hk
  obtain ⟨_,_,decoded⟩ := Option.bind_eq_some_iff.mp hk
  rw [commitment,roster_points slot others]
  have eq := (verify_valid sp k out.nonce out.message out.response).mp won
  rw [build_equation made (SchnorrAdapter.decode_bytes decoded),WeightFork.weightedKeys_eq_sum] at eq
  exact eq

end Form
end
end P521.Spec.Security.MuSig.AGM
