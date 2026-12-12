import DraftHD
import RoundExact

namespace P521.Spec
open WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

-- The tag is checked by byte subtraction in Go. Reconstruct the
-- compressed key before feeding it to the draft's unpack function.
theorem pack_and_unpack_decoded (tag : UInt8) (bs : Bytes) (q : Triple)
    (width : bs.size = 66) (parsed : Triple.decoded tag bs q) :
    pack (affinePoint (Batch.value q)) = #[tag] ++ bs ∧
    unpack (#[tag] ++ bs) = some (affinePoint (Batch.value q)) := by
  obtain ⟨y,h,small,parity,rep⟩ := Triple.decoded_represents _ _ _ parsed
  rw [Batch.value_eq _ _ rep]
  have tagEq : 2+(y.val%2).toUInt8 = tag := by
    rw [parity]
    change 2 + UInt8.ofNat (tag-2).toNat = tag
    rw [UInt8.ofNat_toNat]
    apply UInt8.toBitVec_inj.mp
    rw [UInt8.toBitVec_add,UInt8.toBitVec_sub,BitVec.add_comm,BitVec.sub_add_cancel]
  have enc : pack (affinePoint (.some _ _ h)) = #[tag] ++ bs := by
    simp only [pack,affinePoint,tagEq,ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt small]
    rw [← width,Triple.be_num]
  refine ⟨enc,?_⟩
  rw [← enc]
  exact unpack_pack _ _ h

theorem unpack_decoded (tag : UInt8) (bs : Bytes) (q : Triple)
    (width : bs.size = 66) (parsed : Triple.decoded tag bs q) :
    unpack (#[tag] ++ bs) = some (affinePoint (Batch.value q)) := by
  exact (pack_and_unpack_decoded tag bs q width parsed).2

private theorem negative (q : curve.Point) (z : Nat) (small : z < n) :
    ((n-z)%n) • q = -(z • q) := by
  rw [reduce_action _ (all_killed _)]
  apply eq_neg_of_add_eq_zero_left
  rw [← add_smul,Nat.sub_add_cancel small.le]
  exact all_killed q

private theorem sign_one (q : curve.Point) (y : Nat) :
    signed 1 y • q = if y%2 = 0 then q else -q := by
  unfold signed
  split
  · exact one_nsmul q
  rw [negative _ _ (by decide),one_nsmul]

-- The draft subtracts the response and tests for infinity. The Go
-- check instead compares the two sides in projective coordinates.
private theorem difference_zero (q u v : curve.Point) (z b e w y : Nat)
    (small : z < n) :
    let h := signed 1 y
    let diff := plus [times h (affinePoint u),times (h*b) (affinePoint v),
      times (e*w) (affinePoint q),base ((n-z)%n)]
    diff.z = 0 ↔ z • generator =
      (if y%2 = 0 then u + b • v else -(u + b • v)) + (e*w) • q := by
  intro h diff
  have eq := plus_correct [h • u,(h*b) • v,(e*w) • q,((n-z)%n) • generator]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at eq
  have zero (r : curve.Point) : (affinePoint r).z = 0 ↔ r = 0 := by
    cases r <;> simp [affinePoint,Point.zero_def]
  unfold diff
  rw [times_correct,times_correct,times_correct,base_affine _ (Nat.mod_lt _ prime_n.pos),
    eq,zero,negative _ _ small,← add_assoc,← add_assoc,mul_smul h b v,← nsmul_add,
    sign_one,← sub_eq_add_neg,sub_eq_zero,eq_comm]

theorem checkShare_exact (g : Roster) (r : Round) (i : Nat) (raw : Bytes)
    (key first second : Triple) (w : Nat) (tag : UInt8) (bs : Bytes)
    (keyAt : g.keys[i]? = some (#[tag] ++ bs)) (width : bs.size = 66)
    (parsed : Triple.decoded tag bs key) (weight : g.weights[i]? = some w)
    (pair : r.pairs[i]? = some (affinePoint (Batch.value first),affinePoint (Batch.value second)))
    (a : represents first.coords (Batch.value first))
    (c : represents second.coords (Batch.value second)) (bound : r.binding < n) :
    checkShare g r i raw = some (num raw) ↔
      raw.size = 66 ∧ num raw < n ∧
      Triple.shareCheck key first second (num raw) r.binding r.challenge w (r.nonce.y%2) := by
  obtain ⟨_,_,_,_,rep⟩ := Triple.decoded_represents _ _ _ parsed
  have k : represents key.coords (Batch.value key) := by
    rw [Batch.value_eq _ _ rep]
    exact rep
  by_cases ok : raw.size = 66 ∧ num raw < n
  case neg =>
    rw [← and_assoc,iff_false_intro (mt And.left ok)]
    simp [checkShare,guard,ok]
  rw [and_iff_right ok.1,and_iff_right ok.2,Triple.share_check_correct _ _ _ _ _ _ _ _ k a c ok.2 bound]
  have diff := difference_zero (Batch.value key) (Batch.value first) (Batch.value second)
    (num raw) r.binding r.challenge w r.nonce.y ok.2
  dsimp only at diff
  rw [← diff]
  simp only [checkShare,ok.1,ok.2,and_self,guard_true,pure_bind,pair,keyAt,weight,
    Option.bind_eq_bind,Option.bind_some,unpack_decoded tag bs key width parsed]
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
        let rx := be 66 r.nonce.x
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
      exact (verify_iff sp g.pk m _ _ width (by simp [be]) (by simp [be])).mp yes
    contradiction
  · rintro ⟨r,round,valid,pass,rfl⟩
    have yes := (verify_iff sp g.pk m (be 66 r.nonce.x) (be 66 ((shares.map num).sum%n))
      width (by simp [be]) (by simp [be])).mpr pass
    refine ⟨r,round,_,⟨rfl,valid⟩,(),?_,rfl⟩
    rw [yes]
    rfl

-- A local response uses the two scalars whose points occupy this
-- slot. The parity adjustment applies to their weighted sum.
theorem local_response (g : Roster) (r : Round) (i d a c w : Nat)
    (hd : 0 < d ∧ d < n) (ha : a < n) (hc : c < n)
    (key : g.keys[i]? = some (compressed d))
    (pair : r.pairs[i]? = some (base a,base c)) (weight : g.weights[i]? = some w) :
    let z := response (signed ((a+r.binding*c)%n) r.nonce.y) r.challenge (w*d)
    checkShare g r i (be 66 z) = some z := by
  intro z
  have small : z < n := Nat.mod_lt _ prime_n.pos
  have diff := difference_zero (d • generator) (a • generator) (c • generator)
    z r.binding r.challenge w r.nonce.y small
  dsimp only at diff
  have valid := diff.mpr (by
    unfold z
    rw [response,reduce_action generator generator_annihilated,add_smul,
      normalize_key _ _ (Nat.mod_lt _ prime_n.pos),reduce_action generator generator_annihilated,
      add_smul,← mul_smul,← mul_smul,← Nat.mul_assoc])
  have size : (be 66 z).size = 66 := by simp [be]
  simp only [checkShare,Triple.num_be _ _ (lt_trans small (show n < 256^66 by decide)),
    size,small,and_self,guard_true,pure_bind,pair,key,weight,Option.bind_eq_bind,
    Option.bind_some,unpack_compressed d hd.2 hd.1.ne',base_affine a ha,base_affine c hc,
    base_affine d hd.2,valid]
  rfl

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.unpack_decoded, ``P521.Spec.checkShare_exact,
      ``P521.Spec.checkShare_value, ``P521.Spec.combine_exact, ``P521.Spec.local_response] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
