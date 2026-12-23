import Spec

open P521.Spec

namespace P521.Packed

-- This oracle computes successful transcripts. Inputs are valid, scalars
-- used as private keys or nonces are nonzero, and all points are finite.
def word (x parity : Nat) := x + (parity % 2) * 2^527

def pack (q : J) : Bytes := be 66 (word q.x q.y)

def pointBytesOf (k : Nat) : Bytes := pack (base k)

def derive (s : Profile) (size : Nat) (label : String) (parts : List Bytes) : Bytes :=
  let header := frame (text "libp521/v6") ++ frame (text s.id) ++ frame (text label) ++ be 8 size
  s.expand (parts.foldl (fun acc a => acc ++ frame a) header) size

def hash (s : Profile) (label : String) (parts : List Bytes) :=
  num (derive s 66 label parts) % 2^521 % n

-- The challenge has its own output length in the transcript. For a
-- 32-byte answer, reduction leaves the big-endian integer unchanged.
def shortChallenge (s : Profile) (parts : List Bytes) :=
  num (derive s 32 "schnorr/challenge" parts) % (2^256)

def maskSecret (s : Profile) (d : Nat) (aux : Bytes) :=
  (be 66 d).zipWith (· ^^^ ·) (derive s 66 "schnorr/aux" [aux])

def schnorr (s : Profile) (d : Nat) (msg aux : Bytes) : Bytes :=
  let pk := pointBytesOf d
  let k := hash s "schnorr/nonce" [maskSecret s d aux,pk,msg]
  let r := pointBytesOf k
  let e := shortChallenge s [r,pk,msg]
  r ++ be 66 (response k e d)

-- The vector generator knows t. A signer who only knows T instead adds
-- T to kG. Both sides use the same packed R for the challenge.
def adaptor (s : Profile) (d t : Nat) (msg aux : Bytes) : Bytes × Bytes × Bytes :=
  let pk := pointBytesOf d
  let k := hash s "schnorr/adaptor/nonce" [maskSecret s d aux,pk,pointBytesOf t,msg]
  let r := pointBytesOf ((k+t)%n)
  let e := shortChallenge s [r,pk,msg]
  let z := response k e d
  let completed := (z+t)%n
  (r ++ be 66 z,r ++ be 66 completed,be 66 ((completed+n-z)%n))

def split (s : Profile) (label : String) (parts : List Bytes) : Nat × Bytes :=
  let buf := derive s 130 label parts
  (num (buf.extract 0 66) % 2^521 % n, buf.extract 66 130)

def child (s : Profile) (parent : Nat × Bytes) (i : Nat) : Nat × Bytes :=
  let hard := i ≥ 2^31
  let data := if hard then be 66 parent.1 else pointBytesOf parent.1
  let label := if hard then "hd/hardened" else "hd/normal"
  let (t,c) := split s label [parent.2,data,be 4 i]
  ((parent.1+t)%n,c)

-- This two-party oracle knows both scalars, so it can aggregate before
-- multiplying by G. The Go signers only exchange points and responses.
def musigPairWith (encode : J → Bytes) (challenge : Bytes → Bytes → Bytes → Nat)
    (s : Profile) (d f : Nat) (m seedA seedB : Bytes)
    (preprocess earlyA : Bool) (tweak : Nat) :
    List (String × Bytes) :=
  let pointBytesOf := fun k => encode (base k)
  let a := pointBytesOf d
  let b := pointBytesOf f
  let l := derive s 64 "musig/list" [a ++ b]
  let w := hash s "musig/weight" [l,a]
  let q := base ((w*d+f+tweak)%n)
  let pk := encode q
  let nonce := fun (i : String) (seed : Bytes) (x : Nat) (key : Bytes) =>
    if earlyA && key == a then hash s ("musig/early/nonce" ++ i) [seed,be 66 x,key]
    else if preprocess then hash s ("musig/pre/nonce" ++ i) [seed,be 66 x,key,l,pk]
    else hash s ("musig/nonce" ++ i) [seed,be 66 x,key,l,pk,m]
  let a1 := nonce "1" seedA d a
  let a2 := nonce "2" seedA d a
  let b1 := nonce "1" seedB f b
  let b2 := nonce "2" seedB f b
  let u := (a1+b1)%n
  let v := (a2+b2)%n
  let c := hash s "musig/binding" [pointBytesOf u,pointBytesOf v,pk,m]
  let r := base ((u+c*v)%n)
  let rx := encode r
  let e := challenge rx pk m
  let share := fun (x y t : Nat) =>
    response ((x+c*y)%n) e t
  let s₁ := share a1 a2 (w*d%n)
  let s₂ := share b1 b2 f
  [("aggregate",pk), ("nonceA",pointBytesOf a1 ++ pointBytesOf a2),
   ("nonceB",pointBytesOf b1 ++ pointBytesOf b2), ("shareA",be 66 s₁),
   ("shareB",be 66 s₂), ("combined",rx ++ be 66 ((s₁+s₂+e*tweak)%n))]

-- Keep the v6 vector generator replayable with its original challenge.
def musigPair (s : Profile) (d f : Nat) (m seedA seedB : Bytes)
    (preprocess : Bool := false) (earlyA : Bool := false) (tweak : Nat := 0) :=
  musigPairWith pack (fun r pk msg => shortChallenge s [r,pk,msg])
    s d f m seedA seedB preprocess earlyA tweak

end P521.Packed
