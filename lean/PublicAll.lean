import HDWidth

namespace P521.Spec
open WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

-- Every finite point has a nonzero scalar representative. The
-- existence argument uses the group order and computes no logarithm.
theorem finite_scalar (x y : K) (h : curve.Nonsingular x y) :
    ∃ d : Nat, d < n ∧ d ≠ 0 ∧ base d = ⟨x.val,y.val,1⟩ := by
  let _ := Fintype.ofFinite curve.Point
  let f := fun d : Fin n => d.val • generator
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,← Nat.card_eq_fintype_card,
      cofactor_one]
    refine ⟨?_,rfl⟩
    intro a b eq
    apply Fin.ext
    exact nsmul_injOn_Iio_addOrderOf (x := generator)
      (by rw [generator_order]; exact a.isLt) (by rw [generator_order]; exact b.isLt) eq
  obtain ⟨d,eq⟩ := bij.2 (.some x y h)
  change d.val • generator = _ at eq
  refine ⟨d.val,d.isLt,?_,?_⟩
  · intro zero
    rw [zero] at eq
    rw [zero_nsmul] at eq
    exact Point.some_ne_zero _ eq.symm
  rw [base_affine _ d.isLt,eq]
  rfl

private theorem tag_iff (tag : UInt8) :
    (tag-2).toNat ≤ 1 ↔ tag.toNat = 2 ∨ tag.toNat = 3 := by
  rw [UInt8.toNat_sub,show (2 : UInt8).toNat = 2 from rfl]
  have bound := tag.toNat_lt
  omega

private theorem parity (tag : UInt8) (ok : tag.toNat = 2 ∨ tag.toNat = 3) :
    (tag-2).toNat = tag.toNat%2 := by
  rw [UInt8.toNat_sub,show (2 : UInt8).toNat = 2 from rfl]
  omega

private theorem encoding (tag : UInt8) (bs : Bytes) (size : bs.size = 66)
    (x y : K) (h : curve.Nonsingular x y) (bytes : num bs = x.val)
    (ok : tag.toNat = 2 ∨ tag.toNat = 3) (bit : y.val%2 = tag.toNat%2) :
    ∃ d, d < n ∧ d ≠ 0 ∧ compressed d = #[tag] ++ bs := by
  obtain ⟨d,small,nz,eq⟩ := finite_scalar x y h
  have first : 2+(y.val%2).toUInt8 = tag := by
    rw [bit]
    apply UInt8.toNat_inj.mp
    rcases ok with e | e <;> rw [e] <;> decide
  have tail : be 66 x.val = bs := by rw [← bytes,← size,Triple.be_num]
  refine ⟨d,small,nz,?_⟩
  simp only [compressed,eq,first,tail]

private theorem malformed (tag : UInt8) (bs : Bytes) (size : bs.size = 66)
    (bad : ¬∃ d, d < n ∧ d ≠ 0 ∧ compressed d = #[tag] ++ bs) :
    unpackSEC (#[tag] ++ bs) = none := by
  have bytes : (#[tag] ++ bs).size = 67 := by simp [size]
  have first : (#[tag] ++ bs)[0]! = tag := by simp
  have tail : (#[tag] ++ bs).extract 1 67 = bs := by
    rw [show 67 = (#[tag] : Bytes).size+bs.size by simp [size]]
    exact (Array.extract_append_right (as := #[tag]) (bs := bs) (i := bs.size)).trans (by simp)
  simp only [unpackSEC,bytes,first,tail,guard_true,pure_bind]
  by_cases ok : tag.toNat = 2 ∨ tag.toNat = 3
  · simp only [ok,guard_true,pure_bind]
    cases h : liftX bs (tag.toNat%2) with
    | none => rfl
    | some q =>
      obtain ⟨_,x,y,point,input,bit,_⟩ := liftX_sound _ _ _ h
      exact False.elim (bad (encoding tag bs size x y point input ok bit))
  simp [guard,ok]

-- The caller need not supply a secret scalar for a watch-only
-- parent. Both parsers reject any other 67-byte input.
theorem public_bytes (sp : Profile) (tag : UInt8) (bs cc : Bytes) (i : Nat)
    (out : Option HD.Wire) (size : bs.size = 66) (low : i < 2^31)
    (trace : Triple.publicTrace sp tag bs cc i out) :
    out = publicChild sp (#[tag] ++ bs,cc) i := by
  by_cases encoded : ∃ d, d < n ∧ d ≠ 0 ∧ compressed d = #[tag] ++ bs
  · obtain ⟨d,small,nz,parent⟩ := encoded
    have result := Triple.publicTrace_exact sp d tag bs cc i out small nz low parent trace
    rw [← parent]
    change out = publicChild sp (neuter (d,cc)) i
    rw [normal_child_exact _ _ _ _ small nz low]
    have width : i < 2^32 := lt_trans low (by decide)
    simp only [privateChild,width,guard_true,pure_bind]
    dsimp only at result
    rw [result]
    by_cases z : (child sp (d,cc) i).1 = 0 <;> simp [guard,z,neuter]
  have invalid := malformed tag bs size encoded
  simp only [publicChild,low,guard_true,pure_bind,invalid]
  obtain ⟨t,chain,_,_,check⟩ := trace
  dsimp only at check
  have lift := Triple.lift_correct (num bs) (tag-2).toNat
  dsimp only at lift
  rw [ite_eq_right] at check
  · exact check
  intro good
  have parsed := good.1
  simp only [lift.1] at parsed
  obtain ⟨v,small,point,bit⟩ := parsed
  have ok := (tag_iff tag).mp (by rw [← bit]; omega)
  have input : num bs = (num bs : K).val := by
    rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt small]
  exact encoded (encoding tag bs size _ v point input ok (bit.trans (parity tag ok)))

-- The width invariant is enough to continue at the next public
-- parent. A hardened index fails before the parent is decoded.
theorem public_walk_bytes (parent : HD.Wire) (path : List Nat) (out : Option HD.Wire)
    (width : parent.1.size = 67) (trace : HD.walk (HD.publicStep shake) parent path out) :
    out = (walk (publicChild shake) parent path).toOption := by
  induction path generalizing parent with
  | nil => exact trace
  | cons i tail ih =>
    obtain ⟨next,step,rest⟩ := trace
    rw [walk]
    by_cases low : i < 2^31
    · rw [HD.publicStep,ite_eq_left low] at step
      obtain ⟨tag,bs,raw,child⟩ := step
      have size : bs.size = 66 := by
        rw [raw,Array.size_append] at width
        change 1 + bs.size = 67 at width
        omega
      have eq := public_bytes shake tag bs parent.2 i next size low child
      rw [← raw] at eq
      rw [← eq]
      cases next with
      | none => exact rest
      | some node =>
        obtain ⟨head,body,key,_,len,_⟩ := HD.public_ready _ _ _ _ _ child
        exact ih node (by simp [key,len]) rest
    rw [HD.publicStep,ite_eq_right low] at step
    subst next
    have fail : publicChild shake parent i = none := by
      simp only [publicChild,guard,ite_eq_right low]
      rfl
    rw [fail]
    exact rest

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.finite_scalar, ``P521.Spec.public_bytes, ``P521.Spec.public_walk_bytes] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
