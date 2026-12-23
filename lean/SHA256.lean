import Spec

/-! Executable SHA-256 for the signing vectors. The word operations below
    follow FIPS 180-4, sections 4.1.2, 4.2.2, 5 and 6.2. -/
namespace P521.SHA256
open P521.Spec

private def initial : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

private def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rot (x : UInt32) (n : Nat) :=
  (x >>> n.toUInt32) ||| (x <<< (32-n).toUInt32)

private def compress (state : Array UInt32) (block : Bytes) : Array UInt32 := Id.run do
  let mut w := (Array.range 16).map fun i =>
    (num (block.extract (4*i) (4*i+4))).toUInt32
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    let s₀ := rot x 7 ^^^ rot x 18 ^^^ (x >>> 3)
    let s₁ := rot y 17 ^^^ rot y 19 ^^^ (y >>> 10)
    w := w.push (w[i-16]! + s₀ + w[i-7]! + s₁)

  let mut v := state
  for i in [:64] do
    let a := v[0]!
    let b := v[1]!
    let c := v[2]!
    let e := v[4]!
    let f := v[5]!
    let g := v[6]!
    let choose := (e &&& f) ^^^ (~~~e &&& g)
    let majority := (a &&& b) ^^^ (b &&& c) ^^^ (c &&& a)
    let t₁ := v[7]! + (rot e 6 ^^^ rot e 11 ^^^ rot e 25) + choose + constants[i]! + w[i]!
    let t₂ := (rot a 2 ^^^ rot a 13 ^^^ rot a 22) + majority
    v := #[t₁+t₂, a, b, c, v[3]!+t₁, e, f, g]
  return state.zipWith (· + ·) v

def digest (input : Bytes) : Bytes := Id.run do
  let zeros := (119 - input.size % 64) % 64
  let padded := input.push 0x80 ++ Array.replicate zeros 0 ++ be 8 (8*input.size)
  let mut state := initial
  for i in [:padded.size/64] do
    state := compress state (padded.extract (64*i) (64*i+64))
  return state.foldl (fun out x => out ++ be 4 x.toNat) #[]

#guard num (digest (text "abc")) ==
  0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
#guard num (digest (text "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) ==
  0x248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1

-- The verifier uses all 32 bytes. Only the length of the result is
-- needed here, independently of the values of the compression rounds.
private theorem fold_size (step : Array UInt32 → Nat → Array UInt32) (is : List Nat)
    (state : Array UInt32) (h : state.size = 8)
    (next : ∀ a i, a.size = 8 → (step a i).size = 8) :
    (is.foldl step state).size = 8 := by
  induction is generalizing state with
  | nil => exact h
  | cons i is ih => exact ih _ (next state i h)

private theorem compress_size (state : Array UInt32) (block : Bytes) (h : state.size = 8) :
    (compress state block).size = 8 := by
  simp only [compress, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, Array.size_zipWith,h]
  rw [fold_size _ _ state h (by intros; rfl)]
  decide

theorem digest_size (input : Bytes) : (digest input).size = 32 := by
  have out (a : Array UInt32) (h : a.size = 8) :
      (a.foldl (fun b x => b ++ be 4 x.toNat) (#[] : Bytes)).size = 32 := by
    have acc := Array.foldl_induction (as := a) (init := (#[] : Bytes))
      (f := fun b x => b ++ be 4 x.toNat) (fun i b => b.size = i*4)
      rfl (by intros i b hb; simp [hb,be,Nat.add_mul])
    rw [acc,h]
  simp only [digest, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure]
  apply out
  exact fold_size _ _ initial rfl (fun a _ ha => compress_size a _ ha)

end P521.SHA256
