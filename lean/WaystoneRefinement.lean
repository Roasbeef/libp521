import WaystoneWire
import WaystoneVerify

/-! Interpret the exported wire relation using the same operations as
    the executable verifier. The proof covers the entire signature,
    including the high bits that share the first byte. -/
namespace P521.Waystone.Refinement
open Spec
open SchnorrCurve (Point)

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private def byte (x : Nat) : Bytes := #[x.toUInt8]

private theorem bytes_eq (w x : Nat) :
    WaystoneWire.bigEndian id Nat.div Nat.mod #[] byte (· ++ ·) w x = be w x := by
  induction w generalizing x with
  | zero =>
    change #[] = be 0 x
    apply Array.ext <;> simp [be]
  | succ w ih =>
    change WaystoneWire.bigEndian id Nat.div Nat.mod #[] byte (· ++ ·) w (x/256) ++
      #[(x%256).toUInt8] = _
    rw [ih,P521.Spec.Triple.be_step,Array.append_singleton]
    congr 1
    apply UInt8.toNat_inj.mp
    change x%256%256 = x%256
    omega

-- Splitting just below bit 520 leaves exactly 65 bytes in the tail.
private theorem split (w h x : Nat) (hx : x < 256^w) :
    be (w+1) (h*256^w + x) = #[h.toUInt8] ++ be w x := by
  induction w generalizing x with
  | zero =>
    have hz : x = 0 := by simp at hx; omega
    subst x
    have z (y : Nat) : be 0 y = #[] := by apply Array.ext <;> simp [be]
    rw [P521.Spec.Triple.be_step,z,z]
    simp
  | succ w ih =>
    rw [Nat.pow_succ] at hx ⊢
    have small : x/256 < 256^w := (Nat.div_lt_iff_lt_mul (by decide)).mpr hx
    have hi : (h*(256^w*256)+x)/256 = h*256^w+x/256 := by rw [← Nat.mul_assoc]; omega
    have lo : (h*(256^w*256)+x).toUInt8 = x.toUInt8 := by
      apply UInt8.toNat_inj.mp
      change (h*(256^w*256)+x)%256 = x%256
      rw [← Nat.mul_assoc]
      omega
    rw [P521.Spec.Triple.be_step,hi,lo,ih _ small,P521.Spec.Triple.be_step]
    simp only [Array.push_eq_append,Array.append_assoc]

private def ph (x y : Nat) := 8+2*(y%2)+x/2^520
private def sh (s : Nat) := 16+4*(s/2^520)

private theorem point_parts (x y : Nat) :
    point ⟨x,y,1⟩ = #[(ph x y).toUInt8] ++ be 65 (x%2^520) := by
  have decomp : pointWord x y = ph x y * 256^65 + x%2^520 := by
    unfold pointWord ph
    omega
  change be 66 (pointWord x y) = _
  rw [decomp,split 65 _ _ (by omega)]

private theorem scalar_parts (s : Nat) :
    secret s = #[(sh s).toUInt8] ++ be 65 (s%2^520) :=
  split 65 (sh s) _ (by omega)

private theorem combine_header : ∀ (i : Fin 4) (j : Fin 2),
    join (8+i.val).toUInt8 (16+4*j.val).toUInt8 =
      (8+i.val+(16+4*j.val)).toUInt8 := by decide

private theorem tails (h : UInt8) (t : Bytes) (ht : t.size = 65) :
    (#[h] ++ t).extract 1 66 = t := by
  have e := Array.extract_append_right (as := #[h]) (bs := t) (i := t.size)
  rw [Array.size_singleton,Array.extract_size,ht] at e
  exact e

private theorem sig_parts (x y s : Nat) (hx : x < 2^521) (hs : s < n) :
    compact (point ⟨x,y,1⟩ ++ be 66 s) =
      #[(ph x y + sh s).toUInt8] ++ (be 65 (x%2^520) ++ be 65 (s%2^520)) := by
  have hn : n < 2^521 := by decide
  have hi : 8 ≤ ph x y ∧ ph x y < 12 := by unfold ph; omega
  have j := combine_header ⟨ph x y - 8,by omega⟩ ⟨s / 2^520,by omega⟩
  dsimp only at j
  rw [show 8 + (ph x y - 8) = ph x y by omega] at j
  have raw : be 66 s = #[(s/2^520).toUInt8] ++ be 65 (s%2^520) := by
    have e := split 65 (s/2^520) (s%2^520) (by omega)
    rwa [show s/2^520 * 256^65 + s%2^520 = s by omega] at e
  rw [P521.Waystone.compact_parts _ _ (by simp [point,be]) hs,point_parts,raw,
      tails _ _ (by simp [be]),tails _ _ (by simp [be]),Array.append_assoc]
  rw [P521.Waystone.head_append _ _ (by simp)]
  change #[join (ph x y).toUInt8 (16+4*(s/2^520)).toUInt8] ++ _ = _
  rw [j]
  rfl

noncomputable section

def wirePoint := WaystoneWire.point id Nat.add Nat.mul Nat.div Nat.mod Nat.pow #[] byte (· ++ ·)
def wireScalar := WaystoneWire.scalar id Nat.add Nat.mul Nat.div Nat.mod Nat.pow #[] byte (· ++ ·)
def wireSignature := WaystoneWire.signature id Nat.add Nat.mul Nat.div Nat.mod Nat.pow #[] byte (· ++ ·)

theorem point_eq (x y : Nat) : wirePoint x y = point ⟨x,y,1⟩ := by
  unfold wirePoint WaystoneWire.point WaystoneWire.low
  rw [bytes_eq,point_parts]
  rfl

theorem scalar_eq (s : Nat) : wireScalar s = secret s := by
  unfold wireScalar WaystoneWire.scalar WaystoneWire.low
  rw [bytes_eq,scalar_parts]
  rfl

theorem signature_eq (x y s : Nat) (hx : x < 2^521) (hs : s < n) :
    wireSignature x y s = compact (point ⟨x,y,1⟩ ++ be 66 s) := by
  unfold wireSignature WaystoneWire.signature WaystoneWire.low
  dsimp only
  rw [bytes_eq,bytes_eq,sig_parts x y s hx hs]
  rfl

private def x (Q : Point) := (affinePoint Q).x
private def y (Q : Point) := (affinePoint Q).y

private theorem point_at (Q : Point) :
    wirePoint (x Q) (y Q) = point (affinePoint Q) := by
  rw [point_eq]
  rfl

private theorem sig_at (R : Point) (s : Nat) (hs : s < n) :
    wireSignature (x R) (y R) s = compact (point (affinePoint R) ++ be 66 s) := by
  have bound : x R < 2^521 := by
    cases R with
    | zero => exact Nat.two_pow_pos _
    | some u v _ =>
      have h : u.val < p := modulus_eq ▸ u.val_lt
      exact lt_trans h (by decide)
  rw [signature_eq _ _ _ bound hs]
  rfl

theorem parameters :
    WaystoneWire.prime id Nat.add Nat.mul = p ∧ WaystoneWire.order id Nat.add Nat.mul = n ∧
    WaystoneWire.coefficient id Nat.add Nat.mul = coeffB ∧ WaystoneWire.gx id Nat.add Nat.mul = x generator ∧
    WaystoneWire.gy id Nat.add Nat.mul = y generator := by decide +kernel

def pointBytes := WaystoneWire.pointBytes id Nat.add Nat.mul Nat.div Nat.mod Nat.pow
  #[] byte (· ++ ·) And Exists (· ≤ ·) (· < ·) Eq Eq

private theorem cubic_iff (x y : Nat) :
    (y*y + 3*x) % p = (x*x*x + coeffB) % p ↔ curve.Nonsingular x y := by
  have e : (y*y + 3*x) % p = (x*x*x + coeffB) % p ↔
      (y : K)^2 + 3*x = (x : K)^3 + curve.a₆ := by
    rw [← modulus_eq, ← ZMod.val_natCast, ← ZMod.val_natCast (n := modulus)]
    rw [(ZMod.val_injective modulus).eq_iff]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,curve,pow_succ,pow_zero,one_mul]
  rw [e]
  constructor
  · intro h
    apply Triple.of_cubic
    linear_combination h
  · intro h
    linear_combination Spec.cubic h

-- This part of the bridge needs neither a group operation nor a hash.
theorem parse_iff (pk : Bytes) : (∃ q, readPoint pk = some q) ↔ pointBytes pk := by
  unfold pointBytes WaystoneWire.pointBytes WaystoneWire.affine
  rw [parameters.1, parameters.2.2.1]
  change _ ↔ ∃ x y : Nat, ((0 ≤ x ∧ x < p) ∧ (0 ≤ y ∧ y < p) ∧
    (y*y + 3*x) % p = (x*x*x + coeffB) % p) ∧ wirePoint x y = pk
  simp only [cubic_iff,point_eq,Nat.zero_le,true_and]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨he,x,y,h,rfl⟩ := point_canonical _ _ hq
    refine ⟨x.val,y.val,⟨modulus_eq ▸ x.val_lt,modulus_eq ▸ y.val_lt,?_⟩,he⟩
    simpa only [ZMod.natCast_zmod_val] using h
  · rintro ⟨x,y,⟨hx,hy,h⟩,rfl⟩
    rw [← modulus_eq] at hx hy
    have read := read_point _ _ h
    rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at read
    exact ⟨_,read⟩

theorem tag_eq :
    WaystoneWire.tag id Nat.add Nat.mul Nat.div Nat.mod #[] byte (· ++ ·) = domain "challenge" := by
  unfold WaystoneWire.tag
  rw [bytes_eq]
  decide +kernel

private def fold (f : Nat → Nat → Nat) (z : Nat) (bs : Bytes) :=
  bs.foldl (fun a b => f a b.toNat) z

theorem read_eq (bs : Bytes) : WaystoneWire.readInt id Nat.add Nat.mul fold bs = num bs := rfl

-- The choice of digest is a parameter. Instantiating it with SHA256
-- gives the executable verifier's exact tag, byte order and decision.
def accepts (digest : Bytes → Bytes) :=
  WaystoneWire.accepts id Nat.add Nat.mul Nat.div Nat.mod Nat.pow #[] byte (· ++ ·)
    fold And Exists Exists Eq (· ≤ ·) (· < ·) (fun Q => Q ≠ 0) x y generator (· + ·)
    (· • ·) Eq digest

theorem accepts_iff (digest : Bytes → Bytes) (pk msg sig : Bytes) :
    accepts digest pk msg sig ↔
    verifyWith (WaystoneWire.challenge id Nat.add Nat.mul (· ++ ·) fold digest (domain "challenge")) pk msg sig = true := by
  rw [verify_iff]
  unfold accepts WaystoneWire.accepts
  rw [tag_eq,parameters.2.1]
  change (∃ (Q R : Point) (s : Nat), Q ≠ 0 ∧ R ≠ 0 ∧ 0 ≤ s ∧ s < n ∧
    wirePoint (x Q) (y Q) = pk ∧ wireSignature (x R) (y R) s = sig ∧
    s • generator = R + WaystoneWire.challenge id Nat.add Nat.mul (· ++ ·) fold digest (domain "challenge")
      (wirePoint (x R) (y R)) (wirePoint (x Q) (y Q)) msg • Q) ↔ _
  constructor
  · rintro ⟨Q,R,s,hq,hr,_,hs,ep,es,eq⟩
    rw [point_at] at ep
    rw [sig_at R s hs] at es
    rw [point_at,point_at,ep] at eq
    exact ⟨Q,R,s,hq,hr,hs,ep,es,eq⟩
  · rintro ⟨Q,R,s,hq,hr,hs,ep,es,eq⟩
    refine ⟨Q,R,s,hq,hr,Nat.zero_le _,hs,?_,?_,?_⟩
    · rw [point_at,ep]
    · rw [sig_at R s hs,es]
    · rw [point_at,point_at,ep]
      exact eq

theorem verify_iff_imported (pk msg sig : Bytes) :
    verify pk msg sig = true ↔ accepts SHA256.digest pk msg sig :=
  (accepts_iff SHA256.digest pk msg sig).symm

end
end P521.Waystone.Refinement
