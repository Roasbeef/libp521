import Field
import Shake

namespace P521.Spec

set_option exponentiation.threshold 2048

def n : Nat := 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

-- The sign bit of one group is the carry into the next. The incoming
-- carry affects the magnitude but never changes the outgoing carry.
def signBit (k : Nat) := (k%32)/16
def magnitude (k c : Nat) :=
  if signBit k = 0 then k%32+c else 32-(k%32+c)

def coeffB : Nat := 0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00

def be (size x : Nat) : Bytes := (Array.range size).map fun i =>
  (x >>> (8*(size-1-i))).toUInt8

def num (bs : Bytes) := bs.foldl (fun z b => z*256+b.toNat) 0

def text (s : String) := s.toUTF8.data
def frame (a : Bytes) := be 8 a.size ++ a

structure Profile where
  id : String
  expand : Bytes → Nat → Bytes

def shake : Profile := ⟨"SHAKE256", shake256⟩

def derive (s : Profile) (size : Nat) (label : String) (parts : List Bytes) : Bytes :=
  let header := frame (text "libp521/v6") ++ frame (text s.id) ++ frame (text label) ++ be 8 size
  s.expand (parts.foldl (fun acc a => acc ++ frame a) header) size

def hash (s : Profile) (label : String) (parts : List Bytes) :=
  num (derive s 66 label parts) % 2^521 % n

-- The challenge has its own output length in the transcript. For a
-- 32-byte answer, reduction leaves the big-endian integer unchanged.
def shortChallenge (s : Profile) (parts : List Bytes) :=
  num (derive s 32 "schnorr/challenge" parts) % (2^256)

-- The executable oracle uses Jacobian coordinates and mixed addition.
structure J where
  x : Nat
  y : Nat
  z : Nat
  deriving Inhabited

def G : J := ⟨
  0xc6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66,
  0x11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650, 1⟩

def sub (a b : Nat) := (a + p - b % p) % p

def double (q : J) : J :=
  let y2 := q.y^2 % p
  let u := 4*q.x*y2 % p
  let m := 3*sub (q.x^2) (q.z^4) % p
  let x := sub (m^2) (2*u)
  ⟨x, sub (m*sub u x) (8*y2^2), 2*q.y*q.z % p⟩

def addG (q : J) : J :=
  if q.z = 0 then G else
  let h := sub (G.x*q.z^2) q.x
  let r := sub (G.y*q.z^3) q.y
  if h = 0 ∧ r = 0 then double q else
  let u := q.x*h^2 % p
  let x := sub (r^2) (h^3+2*u)
  ⟨x, sub (r*sub u x) (q.y*h^3), q.z*h % p⟩

def inverse (x : Nat) : Nat := Id.run do
  let mut y := 1
  for i in [:521] do
    y := y*y % p
    if (p-2).testBit (520-i) then y := y*x % p
  return y

def base (k : Nat) : J := Id.run do
  let mut q : J := ⟨1,1,0⟩
  for i in [:521] do
    q := double q
    if k.testBit (520-i) then q := addG q
  let z := inverse q.z
  return ⟨q.x*z^2 % p, q.y*z^3 % p, q.z*z % p⟩

def compressed (k : Nat) : Bytes :=
  let q := base k
  #[2+(q.y%2).toUInt8] ++ be 66 q.x

-- Bits 521 through 526 are reserved. The high bit carries the sign.
def pack (q : J) : Bytes := be 66 (q.x + q.y%2 * 2^527)

def signed (d parity : Nat) := if parity % 2 = 0 then d else (n-d)%n

def response (k e d : Nat) := (k+e*d)%n

def schnorr (s : Profile) (d : Nat) (msg aux : Bytes) : Bytes :=
  let pk := pack (base d)
  let mask := derive s 66 "schnorr/aux" [aux]
  let masked := (be 66 d).zipWith (· ^^^ ·) mask
  let k := hash s "schnorr/nonce" [masked,pk,msg]
  let rx := pack (base k)
  let e := shortChallenge s [rx,pk,msg]
  rx ++ be 66 (response k e d)

def split (s : Profile) (label : String) (parts : List Bytes) : Nat × Bytes :=
  let buf := derive s 130 label parts
  (num (buf.extract 0 66) % 2^521 % n, buf.extract 66 130)

def child (s : Profile) (parent : Nat × Bytes) (i : Nat) : Nat × Bytes :=
  let hard := i ≥ 2^31
  let data := if hard then be 66 parent.1 else pack (base parent.1)
  let label := if hard then "hd/hardened" else "hd/normal"
  let (t,c) := split s label [parent.2,data,be 4 i]
  ((parent.1+t)%n,c)

end P521.Spec

namespace P521.Spec

-- This two-party oracle knows both scalars, so it can aggregate before
-- multiplying by G. The Go signers only exchange points and responses.
def musigPair (s : Profile) (d f : Nat) (m seedA seedB : Bytes)
    (preprocess : Bool := false) :
    List (String × Bytes) :=
  let a := pack (base d)
  let b := pack (base f)
  let l := derive s 64 "musig/list" [a ++ b]
  let w := hash s "musig/weight" [l,a]
  let q := base ((w*d+f)%n)
  let pk := pack q
  let nonce := fun (i : String) (seed : Bytes) (x : Nat) (key : Bytes) =>
    if preprocess then hash s ("musig/pre/nonce" ++ i) [seed,be 66 x,key,l,pk]
    else hash s ("musig/nonce" ++ i) [seed,be 66 x,key,l,pk,m]
  let a1 := nonce "1" seedA d a
  let a2 := nonce "2" seedA d a
  let b1 := nonce "1" seedB f b
  let b2 := nonce "2" seedB f b
  let u := (a1+b1)%n
  let v := (a2+b2)%n
  let c := hash s "musig/binding" [pack (base u),pack (base v),pk,m]
  let r := base ((u+c*v)%n)
  let rx := pack r
  let e := shortChallenge s [rx,pk,m]
  let share := fun (x y t : Nat) =>
    response ((x+c*y)%n) e t
  let s₁ := share a1 a2 (w*d%n)
  let s₂ := share b1 b2 f
  [("aggregate",pk), ("nonceA",pack (base a1) ++ pack (base a2)),
   ("nonceB",pack (base b1) ++ pack (base b2)), ("shareA",be 66 s₁),
   ("shareB",be 66 s₂), ("combined",rx ++ be 66 ((s₁+s₂)%n))]

end P521.Spec
