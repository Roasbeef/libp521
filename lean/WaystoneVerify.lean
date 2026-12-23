import WaystoneEquation
import WaystoneSignature

/-! The byte verifier and its mathematical acceptance condition. The
    challenge callback sees the reconstructed point headers, even when
    the signature shares a header between R and s. -/
namespace P521.Waystone

open Spec
open SchnorrCurve (Point)

set_option maxHeartbeats 900000

-- The challenge is the only effect. A failed parse returns before it.
def verifyM {M : Type → Type} [Monad M] (ask : J → J → Bytes → M Nat)
    (pk m sig : Bytes) : M Bool :=
  match readPoint pk, readSignature sig with
  | some p, some (r,s) => do
      let e ← ask r p m
      return equation p r s e
  | _, _ => pure false

def verifyWith (H : Bytes → Bytes → Bytes → Nat) (pk m sig : Bytes) : Bool :=
  verifyM (M := Id) (fun r p msg => H (point r) (point p) msg) pk m sig

def verify := verifyWith challenge

-- A point at infinity has no wire representation. The nonzero premises
-- below keep the total affine conversion on its finite domain.
theorem read_affine (P : Point) (hp : P ≠ 0) :
    readPoint (point (affinePoint P)) = some (affinePoint P) := by
  cases P with
  | zero => exact absurd rfl hp
  | some x y h => exact read_point x y h

theorem finite_of_read (b : Bytes) (p : J) (h : readPoint b = some p) :
    ∃ P : Point, P ≠ 0 ∧ p = affinePoint P ∧ point p = b := by
  obtain ⟨enc,x,y,hxy,hp⟩ := point_canonical b p h
  exact ⟨.some x y hxy,(by intro h; cases h),hp,enc⟩

-- Both directions matter. Every accepted byte string must be the
-- canonical encoding of the points and scalar in the group equation.
def Accepts (H : Bytes → Bytes → Bytes → Nat) (pk m sig : Bytes) : Prop :=
  ∃ (P R : Point) (s : Nat), P ≠ 0 ∧ R ≠ 0 ∧ s < n ∧
    point (affinePoint P) = pk ∧
    compact (point (affinePoint R) ++ be 66 s) = sig ∧
    s • generator = R + H (point (affinePoint R)) pk m • P

theorem verifyWith_eq (H : Bytes → Bytes → Bytes → Nat) (pk m sig : Bytes) :
    verifyWith H pk m sig =
    match readPoint pk, readSignature sig with
    | some p, some (r,s) => equation p r s (H (point r) (point p) m)
    | _,_ => false := by
  unfold verifyWith verifyM
  cases readPoint pk <;> cases readSignature sig <;> rfl

theorem verify_iff (H : Bytes → Bytes → Bytes → Nat) (pk m sig : Bytes) :
    verifyWith H pk m sig = true ↔ Accepts H pk m sig := by
  rw [verifyWith_eq]
  constructor
  · intro ok
    cases hp : readPoint pk with
    | none => rw [hp] at ok; contradiction
    | some p =>
      rw [hp] at ok
      cases hs : readSignature sig with
      | none => rw [hs] at ok; contradiction
      | some rs =>
        obtain ⟨r,s⟩ := rs
        rw [hs] at ok
        change equation p r s (H (point r) (point p) m) = true at ok
        obtain ⟨P,hP,rfl,ep⟩ := finite_of_read _ _ hp
        obtain ⟨lt,hr,es⟩ := signature_canonical _ _ _ hs
        obtain ⟨R,hR,rfl,_⟩ := finite_of_read _ _ hr
        refine ⟨P,R,s,hP,hR,lt,ep,es,?_⟩
        have yes := (equation_iff _ _ P R s (H (point (affinePoint R)) (point (affinePoint P)) m)
          rfl rfl lt).mp ok
        rwa [ep] at yes
  · rintro ⟨P,R,s,hP,hR,lt,rfl,rfl,eq⟩
    rw [read_affine _ hP,read_signature _ _ (read_affine _ hR) lt]
    exact (equation_iff _ _ P R s (H (point (affinePoint R)) (point (affinePoint P)) m)
      rfl rfl lt).mpr eq

theorem verify_correct (pk m sig : Bytes) :
    verify pk m sig = true ↔ Accepts challenge pk m sig :=
  verify_iff challenge pk m sig

-- A verifier can also reconstruct R from s, e and the public key.
-- Comparing the complete point bytes checks x and the parity of y.
-- Keeping the nonzero condition explicit rules out the infinity triple.
theorem verify_reconstructed (H : Bytes → Bytes → Bytes → Nat) (pk m sig : Bytes) :
    verifyWith H pk m sig = true ↔
      ∃ (Q : Point) (r : Bytes) (s : Nat), Q ≠ 0 ∧ s < n ∧
        point (affinePoint Q) = pk ∧ compact (r ++ be 66 s) = sig ∧
        let R := s • generator - H r pk m • Q
        R ≠ 0 ∧ point (affinePoint R) = r := by
  rw [verify_iff]
  constructor
  · rintro ⟨Q,R,s,hQ,hR,hs,pkEq,sigEq,eq⟩
    refine ⟨Q,point (affinePoint R),s,hQ,hs,pkEq,sigEq,?_⟩
    dsimp only
    rw [sub_eq_iff_eq_add.mpr eq]
    exact ⟨hR,rfl⟩
  · rintro ⟨Q,r,s,hQ,hs,pkEq,sigEq,hR,enc⟩
    refine ⟨Q,s • generator - H r pk m • Q,s,hQ,hR,hs,pkEq,?_,?_⟩
    · rw [enc,sigEq]
    · rw [enc,sub_add_cancel]

theorem challenge_lt (r pk m : Bytes) : challenge r pk m < 2^256 := by
  have h := num_bound (tagged "challenge" (r ++ pk ++ m))
  rw [tagged,SHA256.digest_size] at h
  exact h

end P521.Waystone
