import Spec
import Lean

namespace P521.Spec

-- Points crossing an algorithm boundary are affine or infinity.
def affine (q : J) : J :=
  let z := inverse q.z
  ⟨q.x*z^2 % p, q.y*z^3 % p, q.z*z % p⟩

-- The second input is affine. The first may still be Jacobian.
def mixed (q a : J) : J :=
  if a.z = 0 then q else if q.z = 0 then a else
  let h := sub (a.x*q.z^2) q.x
  let r := sub (a.y*q.z^3) q.y
  if h = 0 ∧ r = 0 then double q else
  let u := q.x*h^2 % p
  let x := sub (r^2) (h^3+2*u)
  ⟨x, sub (r*sub u x) (q.y*h^3), q.z*h % p⟩

def times (k : Nat) (a : J) : J := Id.run do
  let mut q : J := ⟨1,1,0⟩
  for i in [:521] do
    q := double q
    if (k%n).testBit (520-i) then q := mixed q a
  return affine q

def plus (points : List J) := affine (points.foldl mixed ⟨1,1,0⟩)

def sec (q : J) : Bytes := #[2+(q.y%2).toUInt8] ++ be 66 q.x

def liftX (raw : Bytes) (parity : Nat) : Option J := do
  let x := num raw
  guard (raw.size = 66 ∧ x < p)
  let u := sub (x^3 + coeffB) (3*x)
  let r := (List.range 519).foldl (fun y _ => y*y%p) u
  let y := if r%2 = parity then r else sub 0 r
  guard (y*y%p = u ∧ y%2 = parity)
  return ⟨x,y,1⟩

-- Leave all six reserved bits in x so the field bound rejects them.
def unpack (bs : Bytes) : Option J :=
  if bs.size = 66 then liftX (be 66 (num bs % 2^527)) (num bs / 2^527)
  else none

def unpackSEC (raw : Bytes) : Option J := do
  guard (raw.size = 67)
  let tag := raw[0]!.toNat
  guard (tag = 2 ∨ tag = 3)
  liftX (raw.extract 1 67) (tag%2)

def master (s : Profile) (seed : Bytes) : Option (Nat × Bytes) := do
  guard (32 ≤ seed.size ∧ seed.size ≤ 64)
  let (d,c) := split s "hd/master" [seed]
  guard (d ≠ 0)
  return (d,c)

def neuter (node : Nat × Bytes) := (compressed node.1, node.2)

def privateChild (s : Profile) (node : Nat × Bytes) (i : Nat) :
    Option (Nat × Bytes) := do
  guard (i < 2^32)
  let out := child s node i
  guard (out.1 ≠ 0)
  return out

def publicChild (s : Profile) (node : Bytes × Bytes) (i : Nat) :
    Option (Bytes × Bytes) := do
  guard (i < 2^31)
  let q ← unpackSEC node.1
  let (t,c) := split s "hd/normal" [node.2,pack q,be 4 i]
  let r := plus [q,base t]
  guard (r.z ≠ 0)
  return (sec r,c)

def walk {α : Type} (step : α → Nat → Option α) (root : α) :
    List Nat → Except Nat α
  | [] => .ok root
  | i :: rest => match step root i with
    | none => .error i
    | some next => walk step next rest

def fingerprint (s : Profile) (key : Bytes) :=
  (derive s 32 "hd/id" [key]).extract 0 4

def readNode (raw : Bytes) : Option (UInt8 × Nat × Bytes × Nat × Bytes × Bytes) := do
  guard (raw.size = 146 ∧ raw.extract 0 6 = text "P521" ++ #[3,1])
  let kind := raw[6]!
  let depth := raw[7]!.toNat
  let parent := raw.extract 8 12
  let i := num (raw.extract 12 16)
  guard (depth ≠ 0 ∨ (parent = be 4 0 ∧ i = 0))
  let key := raw.extract 80 146
  if kind = 0 then
    guard (0 < num key ∧ num key < n)
  else
    guard (kind = 1)
    let _ ← unpack key
  return (kind,depth,parent,i,raw.extract 16 80,key)

def writeNode (kind : UInt8) (depth : Nat) (parent : Bytes) (i : Nat) (chain key : Bytes) :
    Option Bytes := do
  guard (depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 66)
  let raw := text "P521" ++ #[3,1,kind,depth.toUInt8] ++ parent ++ be 4 i ++ chain ++ key
  let _ ← readNode raw
  return raw

def publicX (sk : Bytes) : Option Bytes := do
  guard (sk.size = 66 ∧ 0 < num sk ∧ num sk < n)
  return pack (base (num sk))

structure Equation where
  key : J
  nonce : J
  response : Nat
  e : Nat

def equation (profile : Profile) (pk m sig : Bytes) : Option Equation := do
  guard (sig.size = 132)
  let key ← unpack pk
  let rx := sig.extract 0 66
  let nonce ← unpack rx
  let s := num (sig.extract 66 132)
  guard (s < n)
  return ⟨key,nonce,s,hash profile "schnorr/challenge" [rx,pk,m]⟩

def verify (s : Profile) (pk m sig : Bytes) : Bool :=
  match equation s pk m sig with
  | none => false
  | some t =>
    let q := plus [base t.response,times (n-t.e) t.key]
    q.z != 0 && q.y % 2 == t.nonce.y % 2 && q.x == t.nonce.x

def signChecked (s : Profile) (sk m aux : Bytes) : Option Bytes := do
  let pk ← publicX sk
  guard (aux.size = 32)
  let d := num sk
  let masked := (be 66 d).zipWith (· ^^^ ·) (derive s 66 "schnorr/aux" [aux])
  guard (hash s "schnorr/nonce" [masked,pk,m] ≠ 0)
  let sig := schnorr s d m aux
  guard (verify s pk m sig)
  return sig

def coefficient (b : Bytes) : Option Nat := do
  guard (b.size = 66)
  let a := num b % 2^521
  guard (0 < a ∧ a < n)
  return a

def batch (s : Profile) (items : List (Bytes × Bytes × Bytes))
    (draws : List Bytes) : Option Bool := do
  if items.isEmpty then return false
  let some eqs := items.mapM (fun (k,m,sig) => equation s k m sig) | return false
  let weights ← (draws.take (eqs.length-1)).mapM coefficient
  guard (weights.length+1 = eqs.length)
  let pairs := (1 :: weights).zip eqs
  let lhs := base ((pairs.map fun (a,t) => a*t.response).sum % n)
  let rhs := plus (pairs.flatMap fun (a,t) => [times a t.nonce,times (a*t.e) t.key])
  return lhs.z == rhs.z && (lhs.z == 0 || (lhs.x == rhs.x && lhs.y == rhs.y))

end P521.Spec

namespace P521.Spec

def ordered (keys : List Bytes) (sort : Bool) :=
  if sort then keys.mergeSort (fun a b => decide (a.toList ≤ b.toList)) else keys

structure Roster where
  keys : List Bytes
  weights : List Nat
  digest : Bytes
  pk : Bytes

def roster (s : Profile) (keys : List Bytes) : Option Roster := do
  guard (2 ≤ keys.length ∧ keys.eraseDups = keys)
  let points ← keys.mapM unpack
  let l := derive s 64 "musig/list" [keys.foldl (· ++ ·) #[]]
  let weights := keys.zipIdx.map fun (key,i) =>
    if i = 1 then 1 else hash s "musig/weight" [l,key]
  guard (!weights.contains 0)
  let q := plus (List.zipWith times weights points)
  guard (q.z ≠ 0)
  return ⟨keys,weights,l,pack q⟩

structure Secrets where
  first : Nat
  second : Nat
  pair : Bytes
  message : Option Bytes
  group : Roster
  position : Nat

def start (s : Profile) (g : Roster) (i d : Nat) (m : Option Bytes) (fresh : Bytes) :
    Option Secrets := do
  guard (0 < d ∧ d < n ∧ fresh.size = 32)
  let key ← g.keys[i]?
  guard (pack (base d) = key)
  let fields := [fresh,be 66 d,key,g.digest,g.pk]
  let nonce := fun j => match m with
    | some msg => hash s ("musig/nonce" ++ j) (fields ++ [msg])
    | none => hash s ("musig/pre/nonce" ++ j) fields
  let a := nonce "1"
  let b := nonce "2"
  guard (a ≠ 0 ∧ b ≠ 0)
  return ⟨a,b,pack (base a) ++ pack (base b),m,g,i⟩

structure Round where
  pairs : List (J × J)
  binding : Nat
  nonce : J
  challenge : Nat

def prepare (s : Profile) (g : Roster) (m : Bytes) (raw : List Bytes) :
    Option Round := do
  guard (raw.length = g.keys.length ∧ raw.eraseDups = raw)
  let pairs ← raw.mapM fun pair => do
    guard (pair.size = 132)
    return (← unpack (pair.extract 0 66), ← unpack (pair.extract 66 132))
  let u := plus (pairs.map Prod.fst)
  let v := plus (pairs.map Prod.snd)
  guard (u.z ≠ 0 ∧ v.z ≠ 0)
  let b := hash s "musig/binding" [pack u,pack v,g.pk,m]
  let t := plus [u,times b v]
  guard (t.z ≠ 0)
  let e := hash s "schnorr/challenge" [pack t,g.pk,m]
  return ⟨pairs,b,t,e⟩

def checkShare (g : Roster) (r : Round) (i : Nat) (raw : Bytes) : Option Nat := do
  let sᵢ := num raw
  guard (raw.size = 66 ∧ sᵢ < n)
  let (u,v) ← r.pairs[i]?
  let key ← unpack (← g.keys[i]?)
  let a ← g.weights[i]?
  let diff := plus [u,times r.binding v,times (r.challenge*a) key,base ((n-sᵢ)%n)]
  guard (diff.z = 0)
  return sᵢ

def share (s : Profile) (state : Secrets) (d : Nat) (m : Bytes)
    (raw : List Bytes) : Option Bytes := do
  let i := state.position
  let g := state.group
  guard (state.message = none ∨ state.message = some m)
  guard (raw[i]? = some state.pair)
  guard (0 < d ∧ d < n ∧ g.keys[i]? = some (pack (base d)))
  let r ← prepare s g m raw
  let k := (state.first + r.binding*state.second)%n
  let a ← g.weights[i]?
  let sᵢ := be 66 (response k r.challenge (a*d))
  let _ ← checkShare g r i sᵢ
  return sᵢ

def combine (s : Profile) (g : Roster) (m : Bytes) (pairs shares : List Bytes) :
    Option Bytes := do
  guard (shares.length = g.keys.length)
  let r ← prepare s g m pairs
  let responses ← shares.zipIdx.mapM fun (sᵢ,i) => checkShare g r i sᵢ
  let sig := pack r.nonce ++ be 66 (responses.sum%n)
  guard (verify s g.pk m sig)
  return sig

-- Keep the local contribution separate while collecting peer values.
def register (state : Secrets) (peers : List Bytes) (pair : Bytes) :
    Option (List Bytes) := do
  guard (peers.length + 1 < state.group.keys.length)
  guard (pair.size = 132 ∧ pair ≠ state.pair ∧ pair ∉ peers)
  let _ ← unpack (pair.extract 0 66)
  let _ ← unpack (pair.extract 66 132)
  return peers ++ [pair]

def assemble (count i : Nat) (own : Bytes) (peers : List Bytes) :
    Option (List Bytes) :=
  if i < count ∧ peers.length + 1 = count then
    some (peers.take i ++ [own] ++ peers.drop i)
  else none

def attempt (s : Profile) (state : Option Secrets) (d : Nat)
    (m : Bytes) (pairs : List Bytes) : Option Secrets × Option Bytes :=
  (none, state.bind fun t => share s t d m pairs)

theorem local_slot (count i : Nat) (own : Bytes) (peers xs : List Bytes)
    (h : assemble count i own peers = some xs) : xs[i]? = some own := by
  by_cases ok : i < count ∧ peers.length + 1 = count
  · simp [assemble,ok] at h
    subst xs
    obtain ⟨hi,hlen⟩ := ok
    have len : (peers.take i).length = i := by simp; omega
    rw [List.getElem?_append_right (by omega), len, Nat.sub_self]
    rfl
  · simp [assemble,ok] at h

theorem wrong_message (s : Profile) (state : Secrets) (d : Nat)
    (m fixed : Bytes) (pairs : List Bytes) (bound : state.message = some fixed)
    (different : fixed ≠ m) :
    attempt s (some state) d m pairs = (none,none) := by
  simp [attempt,share,bound,different,guard]

theorem consumed (s : Profile) (state : Option Secrets) (d : Nat)
    (m : Bytes) (pairs : List Bytes) :
    (attempt s state d m pairs).1 = none := by
  rfl

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.local_slot, ``P521.Spec.wrong_message, ``P521.Spec.consumed] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
