import Packed
import SHA256

/-! An executable signing model for the Waystone draft. The secret is a
    decoded scalar. The point and signature encodings below only take
    finite points. HD derivation retains the v6 encoding. -/
namespace P521.Waystone
open Spec

set_option exponentiation.threshold 2048

-- The x coordinate already contributes its high bit in position 520.
-- Add the point marker and y parity above that bit.
def pointWord (x y : Nat) := x + (4 + y%2)*2^521

def point (q : J) : Bytes := be 66 (pointWord q.x q.y)

def pointOf (d : Nat) := point (base d)

def scalarTag (d : Nat) := 16 + 4*(d/2^520)

def scalarHead (d : Nat) : UInt8 := (scalarTag d).toUInt8

def secret (d : Nat) := be 66 (scalarTag d * 2^520 + d%2^520)

-- Signing accepts a typed nonzero secret. Responses may also be zero.
def readSecret (bs : Bytes) : Option Nat :=
  let h := num bs / 2^520
  let d := (h-16)/4 * 2^520 + num bs % 2^520
  if bs.size = 66 ∧ (h = 16 ∨ h = 20) ∧ 0 < d ∧ d < n then some d else none

def join (r s : UInt8) : UInt8 := r ||| s

-- The header alone suffices to reconstruct both typed headers. In
-- particular the verifier never hashes the signature header in place of R.
theorem split_join : ∀ (x : Fin 4) (b : Fin 2),
    let r := (8+x.val).toUInt8
    let s := (16+4*b.val).toUInt8
    let h := join r s
    24 ≤ h ∧ h ≤ 31 ∧ h &&& 11 = r ∧ h &&& 20 = s := by decide

theorem join_split : ∀ (i : Fin 8),
    let h := (24+i.val).toUInt8
    join (h &&& 11) (h &&& 20) = h := by decide

-- The internal pair stores the response as a raw big-endian integer.
def compact (pair : Bytes) : Bytes :=
  #[join pair[0]! (scalarHead (num (pair.extract 66 132)))] ++
    pair.extract 1 66 ++ pair.extract 67 132

def domain (purpose : String) := text ("secp521r1-schnorr/" ++ purpose)

def tagged (purpose : String) (input : Bytes) : Bytes :=
  let t := SHA256.digest (domain purpose)
  SHA256.digest (t ++ t ++ input)

def challenge (r pk m : Bytes) := num (tagged "challenge" (r ++ pk ++ m))

-- Both calls request 66 bytes. The last block contributes just two bytes.
def cxof (purpose : String) (input : Bytes) : Bytes :=
  let block := fun i => tagged purpose (be 4 input.size ++ input ++ be 4 i)
  block 0 ++ block 1 ++ (block 2).extract 0 2

def alternative (purpose : String) (input : Bytes) : Bytes :=
  cshake128 (domain purpose) input 66

-- NIST cSHAKE sample 1 uses an empty function name.
#guard num (cshake128 (text "Email Signature") #[0,1,2,3] 32) ==
  0xc1c36925b6409a04f1b504fcbca9d82b4017277cb5ed2b2065fc1d3814d5aaf5

def candidate (x : Nat) : Option Nat :=
  let k := x % 2^521
  if 0 < k ∧ k < n then some k else none

theorem candidate_iff (x k : Nat) :
    candidate x = some k ↔ x % 2^521 = k ∧ 0 < k ∧ k < n := by
  unfold candidate
  dsimp
  split <;> simp_all <;> omega

-- Every accepted k has the same 128 prefixes in a 66-byte draw. This
-- statement counts preimages. It makes no assumption about an XOF.
theorem prefixes (x k : Nat) (hk : 0 < k ∧ k < n) :
    (x < 2^528 ∧ candidate x = some k) ↔
    ∃ hi : Fin 128, x = hi.val * 2^521 + k := by
  rw [candidate_iff]
  have hn : n < 2^521 := by decide
  constructor
  · intro hx
    exact ⟨⟨x / 2^521, by omega⟩, by simp only; omega⟩
  · rintro ⟨hi, h⟩
    omega

-- For ordinary signing the adaptor field is absent. The adaptor
-- extension commits to T under a separate tag before appending m.
def nonce (expand : String → Bytes → Bytes) (d : Nat) (pk aux m : Bytes)
    (adaptor : Option Bytes := none) : Option Nat := do
  guard (0 < d ∧ d < n ∧ aux.size = 32)
  let mask := expand "aux" (aux ++ pk)
  let t := (be 66 d).zipWith (· ^^^ ·) mask
  let (label, extra) := match adaptor with
    | none => ("nonce", #[])
    | some a => ("adaptor/nonce", a)
  let input := t ++ pk ++ extra ++ m
  guard (input.size < 2^32)
  candidate (num (expand label input))

def sign (expand : String → Bytes → Bytes) (d : Nat) (m aux : Bytes) : Option Bytes := do
  let pk := pointOf d
  let k ← nonce expand d pk aux m
  let r := pointOf k
  return r ++ be 66 (response k (challenge r pk m) d)

def adaptor (d t : Nat) (m aux : Bytes) : Option (Bytes × Bytes × Bytes) := do
  let pk := pointOf d
  let k ← nonce cxof d pk aux m (some (pointOf t))
  guard ((k+t)%n ≠ 0)
  let r := pointOf ((k+t)%n)
  let z := response k (challenge r pk m) d
  let completed := (z+t)%n
  return (r ++ be 66 z, r ++ be 66 completed, be 66 ((completed+n-z)%n))

end P521.Waystone
