import Adaptor

open P521 P521.Spec

def checkHD : Option Bool := do
  let seed := (Array.range 64).map Nat.toUInt8
  let root ← master shake seed
  let hard ← privateChild shake root (2^31+7)
  let normal ← privateChild shake hard 42
  let watch ← publicChild shake (neuter hard) 42
  let fp := fingerprint shake (compressed hard.1)
  let wire ← writeNode 2 fp 42 watch.2 watch.1
  let priv ← writeNode 2 fp 42 normal.2 (#[0] ++ be 66 normal.1)
  return watch == neuter normal && (readNode wire).isSome && (readNode priv).isSome &&
    (readNode (wire.set! 4 1)).isNone && (readNode (priv.set! 4 1)).isNone &&
    (readNode (wire.set! 5 2)).isNone && (writeNode 256 fp 42 watch.2 watch.1).isNone &&
    (publicChild shake watch (2^31)).isNone && (master shake #[]).isNone &&
    (privateChild shake root (2^32)).isNone &&
    (match walk (privateChild shake) root [2^31+7,42] with
     | .ok node => node == normal | .error _ => false)

def checkSchnorr : Option Bool := do
  let m := text "libp521"
  let pk ← publicX (be 66 3)
  let sig ← signChecked shake (be 66 3) m (be 32 4)
  let item := (pk,m,sig)
  return sig == schnorr shake 3 m (be 32 4) && !verify shake pk #[] sig &&
    !verify shake pk m (sig.extract 0 66 ++ be 66 n) && (liftX (be 66 p) 0).isNone &&
    batch shake [] [] == some false && batch shake [item] [] == some true &&
    batch shake [item,item] [be 66 7] == some true &&
    batch shake [item,(pk,#[],sig)] [be 66 7] == some false &&
    batch shake [item,item] [] == none && coefficient (be 66 n) == none &&
    coefficient (be 66 0) == none && coefficient (be 66 (2^527+1)) == some 1

def checkSession : Option Bool := do
  let m := be 32 1
  let g ← roster shake [compressed 3,compressed 5]
  let a ← start shake g 0 3 (some m) (be 32 8)
  let b ← start shake g 1 5 (some m) (be 32 9)
  let u ← start shake g 0 3 none (be 32 10)
  let v ← start shake g 1 5 none (be 32 11)
  let ns := [u.pair,v.pair]
  let z ← (attempt shake (some u) 3 m ns).2
  let w ← (attempt shake (some v) 5 m ns).2
  let final ← combine shake g m ns [z,w]
  let peers ← register a [] b.pair
  let pairs ← assemble 2 0 a.pair peers
  let x ← (attempt shake (some a) 3 m pairs).2
  let y ← share shake b 5 m pairs
  let sig ← combine shake g m pairs [x,y]
  let bad := attempt shake (some a) 3 #[] pairs
  let keys := [compressed 3,compressed 5]
  return [g.pk,u.pair,v.pair,z,w,final] ==
      (musigPair shake 3 5 m (be 32 10) (be 32 11) true).map Prod.snd &&
    ordered keys true == ordered keys.reverse true &&
    (register a [] a.pair).isNone && (register a peers b.pair).isNone &&
    (assemble 2 0 a.pair []).isNone && assemble 2 1 b.pair [a.pair] == some pairs &&
    bad.1.isNone && bad.2.isNone && (combine shake g m pairs [x]).isNone &&
    (prepare shake g m [a.pair,a.pair]).isNone && (share shake a 3 m pairs.reverse).isNone &&
    (combine shake g m pairs [y,x]).isNone &&
    [g.pk,a.pair,b.pair,x,y,sig] ==
      (musigPair shake 3 5 m (be 32 8) (be 32 9)).map Prod.snd

def checkAdaptor : Option Bool := do
  let m := text "libp521"
  let pk ← publicX (be 66 3)
  let tp := compressed 7
  let pre ← preSign shake (be 66 3) m (be 32 4) tp
  let sig ← adapt pre (be 66 7)
  let odd := pre.set! 0 ((5 : UInt8) - pre[0]!)
  let wrong := (adapt pre (be 66 8)).getD #[]
  let a := signed 3 (base 3).y
  let masked := (be 66 a).zipWith (· ^^^ ·) (derive shake 66 "schnorr/aux" [be 32 4])
  return verify shake pk m sig && extract pre sig tp == some (be 66 7) &&
    !preVerify shake pk #[] tp pre && !preVerify shake pk m (compressed 8) pre &&
    !preVerify shake pk m tp odd && !preVerify shake pk m tp (pre.push 0) &&
    !verify shake pk m wrong && extract pre wrong tp == none &&
    extract pre sig (compressed 8) == none && adapt pre (be 66 0) == none &&
    adapt pre (be 66 n) == none && (preSign shake (be 66 3) m (be 32 4) #[4]).isNone &&
    preSign shake (be 66 3) m (be 32 4) (compressed 5) != some pre &&
    adaptorNonce shake a pk tp m (be 32 4) != hash shake "schnorr/nonce" [masked,pk,m] &&
    extract pre (sig.set! 1 (sig[1]! ^^^ 1)) tp == none &&
    extract (pre.set! 0 ((4 : UInt8) + pre[0]! % 2)) sig tp == none &&
    adapt (pre.set! 0 ((4 : UInt8) + pre[0]! % 2)) (be 66 7) == none &&
    adaptChecked shake pk m tp pre (be 66 7) == some sig &&
    (adaptChecked shake pk m tp pre (be 66 8)).isNone &&
    (adaptChecked shake pk m (compressed 8) pre (be 66 8)).isNone &&
    (adaptChecked shake pk #[] tp pre (be 66 7)).isNone &&
    (adaptChecked shake ((publicX (be 66 5)).getD #[]) m tp pre (be 66 7)).isNone &&
    (adaptChecked shake pk m tp (pre.set! 100 (pre[100]! ^^^ 1)) (be 66 7)).isNone &&
    !preVerify shake pk m tp (tp ++ be 66 (hash shake "schnorr/challenge" [tp.extract 1 67,pk,m] * a % n))

def main : IO Unit := do
  for (name,result) in [("HD",checkHD),("Schnorr",checkSchnorr),("MuSig2",checkSession),
      ("adaptor",checkAdaptor)] do
    unless result == some true do throw <| IO.userError s!"{name} draft replay failed"
    IO.println s!"Checked {name} draft."
