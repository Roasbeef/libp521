import DraftHD
import RoundExact

namespace P521.Spec
open WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

-- The low bits carry x and the high bit supplies the parity chosen by Go.
theorem pack_and_unpack_decoded (bs : Bytes) (q : Triple)
    (width : bs.size = 66) (parsed : Triple.decoded bs q) :
    pack (affinePoint (Batch.value q)) = bs ∧
    unpack bs = some (affinePoint (Batch.value q)) := by
  obtain ⟨y,h,small,parity,rep⟩ := Triple.decoded_represents _ _ parsed
  rw [Batch.value_eq _ _ rep]
  have enc : pack (affinePoint (.some _ _ h)) = bs := by
    simp only [pack,affinePoint,parity,ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt small]
    rw [Nat.mul_comm (num bs / 2^527),Nat.mod_add_div,← width,Triple.be_num]
  refine ⟨enc,?_⟩
  exact (congrArg unpack enc.symm).trans (unpack_pack _ _ h)

theorem unpack_decoded (bs : Bytes) (q : Triple)
    (width : bs.size = 66) (parsed : Triple.decoded bs q) :
    unpack bs = some (affinePoint (Batch.value q)) := by
  exact (pack_and_unpack_decoded bs q width parsed).2

private theorem negative (q : curve.Point) (z : Nat) (small : z < n) :
    ((n-z)%n) • q = -(z • q) := by
  rw [reduce_action _ (all_killed _)]
  apply eq_neg_of_add_eq_zero_left
  rw [← add_smul,Nat.sub_add_cancel small.le]
  exact all_killed q

-- The draft subtracts the response and tests for infinity. The Go
-- check compares the two sides in projective coordinates.
theorem difference_zero (q u v : curve.Point) (z b e w : Nat)
    (small : z < n) :
    let diff := plus [affinePoint u,times b (affinePoint v),
      times (e*w) (affinePoint q),base ((n-z)%n)]
    diff.z = 0 ↔ z • generator = (u + b • v) + (e*w) • q := by
  intro diff
  have eq := plus_correct [u,b • v,(e*w) • q,((n-z)%n) • generator]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at eq
  have zero (r : curve.Point) : (affinePoint r).z = 0 ↔ r = 0 := by
    cases r <;> simp [affinePoint,Point.zero_def]
  unfold diff
  rw [times_correct,times_correct,base_affine _ (Nat.mod_lt _ prime_n.pos),
    eq,zero,negative _ _ small,← add_assoc,← add_assoc,← sub_eq_add_neg,sub_eq_zero,eq_comm]

theorem checkShare_exact (g : Roster) (r : Round) (i : Nat) (raw : Bytes)
    (key first second : Triple) (w : Nat) (bs : Bytes)
    (keyAt : g.keys[i]? = some bs) (width : bs.size = 66)
    (parsed : Triple.decoded bs key) (weight : g.weights[i]? = some w)
    (pair : r.pairs[i]? = some (affinePoint (Batch.value first),affinePoint (Batch.value second)))
    (a : represents first.coords (Batch.value first))
    (c : represents second.coords (Batch.value second)) (bound : r.binding < n) :
    checkShare g r i raw = some (num raw) ↔
      raw.size = 66 ∧ num raw < n ∧
      Triple.shareCheck key first second (num raw) r.binding r.challenge w := by
  obtain ⟨_,_,_,_,rep⟩ := Triple.decoded_represents _ _ parsed
  have k : represents key.coords (Batch.value key) := by
    rw [Batch.value_eq _ _ rep]
    exact rep
  by_cases ok : raw.size = 66 ∧ num raw < n
  case neg =>
    rw [← and_assoc,iff_false_intro (mt And.left ok)]
    simp [checkShare,guard,ok]
  rw [and_iff_right ok.1,and_iff_right ok.2,Triple.share_check_correct _ _ _ _ _ _ _ k a c ok.2 bound]
  have diff := difference_zero (Batch.value key) (Batch.value first) (Batch.value second)
    (num raw) r.binding r.challenge w ok.2
  dsimp only at diff
  rw [← diff]
  simp only [checkShare,ok.1,ok.2,and_self,guard_true,pure_bind,pair,keyAt,weight,
    Option.bind_eq_bind,Option.bind_some,unpack_decoded bs key width parsed]
  unfold guard
  split
  · rename_i yes
    exact iff_of_true rfl yes
  · rename_i no
    exact iff_of_false (by intro eq; contradiction) no

theorem checkShare_value (g : Roster) (r : Round) (i : Nat) (raw : Bytes) (z : Nat)
    (success : checkShare g r i raw = some z) :
    raw.size = 66 ∧ z < n ∧ z = num raw := by
  unfold checkShare at success
  simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at success
  obtain ⟨_,guarded,_,_,_,_,_,_,_,_,_,_,eq⟩ := success
  split at guarded
  · rename_i h
    have same := Option.some.inj eq
    exact ⟨h.1,same ▸ h.2,same.symm⟩
  contradiction

private theorem responses_exact (g : Roster) (r : Round) (xs : List (Bytes × Nat))
    (zs : List Nat) :
    xs.mapM (fun (raw,i) => checkShare g r i raw) = some zs ↔
      zs = xs.map (fun p => num p.1) ∧
      ∀ p ∈ xs, checkShare g r p.2 p.1 = some (num p.1) := by
  induction xs generalizing zs with
  | nil => simp [eq_comm]
  | cons p xs ih =>
    rcases p with ⟨raw,i⟩
    rw [List.mapM_cons]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      List.map_cons,List.forall_mem_cons]
    constructor
    · rintro ⟨z,check,tail,rest,rfl⟩
      obtain ⟨_,_,rfl⟩ := checkShare_value g r i raw z check
      obtain ⟨rfl,all⟩ := (ih tail).mp rest
      exact ⟨rfl,check,all⟩
    · rintro ⟨rfl,check,all⟩
      exact ⟨_,check,_,(ih _).mpr ⟨rfl,all⟩,rfl⟩

-- Each response is taken from its original slot. The final guard
-- checks the serialized sum and nonce under the supplied group key.
theorem combine_exact (sp : Profile) (g : Roster) (m : Bytes)
    (pairs shares : List Bytes) (sig : Bytes) (width : g.pk.size = 66) :
    combine sp g m pairs shares = some sig ↔
      shares.length = g.keys.length ∧ ∃ r, prepare sp g m pairs = some r ∧
        (∀ p ∈ shares.zipIdx, checkShare g r p.2 p.1 = some (num p.1)) ∧
        let rx := pack r.nonce
        let s := be 66 ((shares.map num).sum%n)
        Triple.accepts sp g.pk m rx s ∧ sig = rx ++ s := by
  by_cases size : shares.length = g.keys.length
  case neg => simp [combine,guard,size]
  rw [and_iff_right size]
  simp only [combine,size,guard_true,pure_bind,Option.bind_eq_bind,Option.bind_eq_some_iff,
    responses_exact]
  have order : shares.zipIdx.map (fun p => num p.1) = shares.map num := by
    rw [show (fun p : Bytes × Nat => num p.1) = num ∘ Prod.fst from rfl,
      ← List.map_map,List.zipIdx_map_fst]
  rw [order]
  constructor
  · rintro ⟨r,round,zs,⟨rfl,valid⟩,_,test,wire⟩
    refine ⟨r,round,valid,?_,(Option.some.inj wire).symm⟩
    unfold guard at test
    split at test
    · rename_i yes
      exact (verify_iff sp g.pk m _ _ width (by simp [pack,be]) (by simp [be])).mp yes
    contradiction
  · rintro ⟨r,round,valid,pass,rfl⟩
    have yes := (verify_iff sp g.pk m (pack r.nonce) (be 66 ((shares.map num).sum%n))
      width (by simp [pack,be]) (by simp [be])).mpr pass
    refine ⟨r,round,_,⟨rfl,valid⟩,(),?_,rfl⟩
    rw [yes]
    rfl

private theorem checked_value (g : Roster) (r : Round) (i z w : Nat)
    (raw pk : Bytes) (q u v : J) (size : raw.size = 66) (value : num raw = z)
    (small : z < n) (key : g.keys[i]? = some pk) (decoded : unpack pk = some q)
    (pair : r.pairs[i]? = some (u,v)) (weight : g.weights[i]? = some w)
    (valid : (plus [u,times r.binding v,times (r.challenge*w) q,base ((n-z)%n)]).z = 0) :
    checkShare g r i raw = some z := by
  simp only [checkShare,value,size,small,and_self,guard_true,pure_bind,pair,key,
    weight,Option.bind_eq_bind,Option.bind_some,decoded,valid]
  rfl

-- A local response uses the two scalars whose points occupy this
-- slot. The binding scales only the second nonce.
theorem local_response (g : Roster) (r : Round) (i d a c w : Nat)
    (hd : 0 < d ∧ d < n) (ha : a < n) (hc : c < n)
    (key : g.keys[i]? = some (pack (base d)))
    (pair : r.pairs[i]? = some (base a,base c)) (weight : g.weights[i]? = some w) :
    let z := response ((a+r.binding*c)%n) r.challenge (w*d)
    checkShare g r i (be 66 z) = some z := by
  intro z
  have small : z < n := Nat.mod_lt _ prime_n.pos
  have diff := difference_zero (d • generator) (a • generator) (c • generator)
    z r.binding r.challenge w small
  dsimp only at diff
  have valid := diff.mpr (by
    unfold z
    rw [response,reduce_action generator generator_annihilated,add_smul,
      reduce_action generator generator_annihilated,
      add_smul,← mul_smul,← mul_smul,← Nat.mul_assoc])
  refine checked_value g r i z w _ _ _ _ _ (by simp [be])
    (Triple.num_be _ _ (lt_trans small (by decide))) small key (unpack_base d hd.2 hd.1.ne')
    pair weight ?_
  rw [base_affine a ha,base_affine c hc,base_affine d hd.2]
  exact valid

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.unpack_decoded, ``P521.Spec.checkShare_exact,
      ``P521.Spec.checkShare_value, ``P521.Spec.combine_exact, ``P521.Spec.local_response] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
