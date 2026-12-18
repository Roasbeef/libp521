import MuSigReservations

/-!
Relate the packed aggregate key to the point equation for the submitted
roster. The roster hashes each weight except the second, which is one.
Each accepted tweak adds its scalar multiple of the generator.
-/
namespace P521.Spec.Security.MuSig.Live.RawChallenge.Reservations

open SchnorrCurve
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def weightedKeys (sp : Profile) (keys : List Bytes) : Point :=
  (List.zipWith (fun (w : Nat) (k : Bytes) => (w : Scalar) • lift (decodePoint k))
    (Triple.coefficients sp keys) keys).sum

def tweakOffset (tweaks : List Bytes) : Scalar :=
  (tweaks.map fun b => (num b : Scalar)).sum

private theorem lift_raw {q : Point} {b : Bytes} (wire : raw q = some b) :
    lift (decodePoint b) = q := by
  rw [← encode_bytes] at wire
  obtain ⟨k,code,rfl⟩ := Option.map_eq_some_iff.mp wire
  rw [decodePoint_ok,← code,lift_encode]

private theorem unpack_affine {b : Bytes} {q : J} (ok : unpack b = some q) :
    q = affinePoint (lift (decodePoint b)) := by
  obtain ⟨wire,x,y,h,rfl⟩ := unpack_sound _ _ ok
  rw [lift_raw (q := .some x y h) (congrArg some wire)]
  rfl

private theorem scaled {keys : List Bytes} {points : List J}
    (ok : keys.mapM unpack = some points) (ws : List Nat) :
    List.zipWith times ws points =
      (List.zipWith (fun (w : Nat) (k : Bytes) => (w : Scalar) • lift (decodePoint k))
        ws keys).map affinePoint := by
  induction keys generalizing ws points with
  | nil =>
    have eq : [] = points := Option.some.inj ok
    simp [← eq]
  | cons k keys ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨a,parsed,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ps,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
    rw [← Option.some.inj eq]
    cases ws with
    | nil => rfl
    | cons w ws =>
      rw [List.zipWith_cons_cons,List.zipWith_cons_cons,List.map_cons,
        unpack_affine parsed,times_correct,nat_action,ih tail]

private theorem raw_affine {q : Point} (live : (affinePoint q).z ≠ 0) :
    raw q = some (pack (affinePoint q)) := by
  cases q with
  | zero => exact (live rfl).elim
  | some => rfl

private theorem guard_passed {p : Prop} [Decidable p] {u : Unit}
    (ok : (guard p : Option Unit) = some u) : p := by
  by_contra bad
  simp [guard,bad] at ok

private theorem roster_raw {sp : Profile} {keys : List Bytes} {g : Roster}
    (made : roster sp keys = some g) : raw (weightedKeys sp keys) = some g.pk := by
  unfold roster at made
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨points,ok,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,live,made⟩ := Option.bind_eq_some_iff.mp made
  have finite := guard_passed live
  rw [← Option.some.inj made]
  have eq : plus (List.zipWith times (Triple.coefficients sp keys) points) =
      affinePoint (weightedKeys sp keys) := by
    rw [scaled ok,plus_correct]
    rfl
  change (plus (List.zipWith times (Triple.coefficients sp keys) points)).z ≠ 0 at finite
  change _ = some (pack (plus (List.zipWith times (Triple.coefficients sp keys) points)))
  rw [eq] at finite ⊢
  exact raw_affine finite

private def tweakStep (b : Bytes) (state : J × Nat) : Option (ForInStep (J × Nat)) := do
  let a := num b
  guard (b.size = 66 ∧ a < n)
  let q := plus [state.1,base a]
  guard (q.z ≠ 0)
  return .yield (q,(state.2+a)%n)

private theorem tweak_loop {tweaks : List Bytes} {q : Point} {start : Nat} {result : J × Nat}
    (finite : (affinePoint q).z ≠ 0)
    (loop : forIn tweaks (affinePoint q,start) tweakStep = some result) :
    raw (q + tweakOffset tweaks • generator) = some (pack result.1) ∧
      (result.2 : Scalar) = start + tweakOffset tweaks := by
  induction tweaks generalizing q start with
  | nil =>
    rw [List.forIn_nil,Option.pure_def] at loop
    rw [← Option.some.inj loop]
    rw [show tweakOffset [] = 0 from rfl,zero_smul Scalar generator,add_zero,add_zero]
    exact ⟨raw_affine finite,rfl⟩
  | cons b tweaks ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨step,ok,rest⟩ := Option.bind_eq_some_iff.mp loop
    unfold tweakStep at ok
    obtain ⟨_,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,live,ok⟩ := Option.bind_eq_some_iff.mp ok
    have small := (guard_passed valid).2
    have next := guard_passed live
    rw [← Option.some.inj ok] at rest
    have eq : plus [affinePoint q,base (num b)] =
        affinePoint (q + (num b : Scalar) • generator) := by
      rw [base_affine _ small,nat_action]
      simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        using plus_correct [q,num b • generator]
    change (plus [affinePoint q,base (num b)]).z ≠ 0 at next
    change forIn tweaks (plus [affinePoint q,base (num b)],(start+num b)%n)
      tweakStep = some result at rest
    rw [eq] at next rest
    obtain ⟨wire,offset⟩ := ih next rest
    simp only [tweakOffset,List.map_cons,List.sum_cons,add_smul,← add_assoc]
    refine ⟨wire,?_⟩
    rw [offset,← ZMod.val_natCast,ZMod.natCast_zmod_val,Nat.cast_add]
    rfl

theorem applyTweaks_equation {g adjusted : Roster} {tweaks : List Bytes} {t : Nat} {q : Point}
    (wire : raw q = some g.pk) (made : applyTweaks g tweaks = some (adjusted,t)) :
    raw (q + tweakOffset tweaks • generator) = some adjusted.pk ∧
      (t : Scalar) = tweakOffset tweaks := by
  unfold applyTweaks at made
  obtain ⟨a,parsed,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨result,loop,done⟩ := Option.bind_eq_some_iff.mp made
  have finite : (affinePoint q).z ≠ 0 := by
    cases q with
    | zero => contradiction
    | some => exact one_ne_zero
  change forIn tweaks (a,0) tweakStep = some result at loop
  rw [unpack_affine parsed,lift_raw wire] at loop
  obtain ⟨key,offset⟩ := tweak_loop finite loop
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
  exact ⟨key,by simpa using offset⟩

theorem build_raw {sp : Profile} {ctx : Context} {g : Roster}
    (made : build sp ctx = some g) :
    raw (weightedKeys sp ctx.keys + tweakOffset ctx.tweaks • generator) = some g.pk := by
  unfold build at made
  obtain ⟨_,group,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨⟨_,_⟩,adjusted,made⟩ := Option.bind_eq_some_iff.mp made
  rw [← Option.some.inj made]
  exact (applyTweaks_equation (roster_raw group) adjusted).1

theorem build_equation {sp : Profile} {ctx : Context} {g : Roster} {k : PackedPoint}
    (made : build sp ctx = some g) (key : k.val = g.pk) :
    point k = weightedKeys sp ctx.keys + tweakOffset ctx.tweaks • generator := by
  have wire := build_raw made
  rw [← key] at wire
  change lift (some k) = _
  rw [← decodePoint_ok k]
  exact lift_raw wire

end
end P521.Spec.Security.MuSig.Live.RawChallenge.Reservations
