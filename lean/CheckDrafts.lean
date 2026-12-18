import Compact
import Adaptor

open P521 P521.Spec

def checkHD : Option Bool := do
  let seed := (Array.range 64).map Nat.toUInt8
  let root ← master shake seed
  let hard ← privateChild shake root (2^31+7)
  let normal ← privateChild shake hard 42
  let watch ← publicChild shake (neuter hard) 42
  let pub ← unpackSEC watch.1
  let fp := fingerprint shake (pack (base hard.1))
  let wire ← writeNode 1 2 fp 42 watch.2 (pack pub)
  let priv ← writeNode 0 2 fp 42 normal.2 (be 66 normal.1)
  return watch == neuter normal &&
    readNode wire == some (1,2,fp,42,watch.2,pack pub) &&
    readNode priv == some (0,2,fp,42,normal.2,be 66 normal.1) &&
    [1,2,3,4,5].all (fun v => (readNode (wire.set! 4 v)).isNone &&
      (readNode (priv.set! 4 v)).isNone) && (readNode (wire.set! 6 2)).isNone &&
    (readNode (wire.set! 5 2)).isNone && (writeNode 1 256 fp 42 watch.2 (pack pub)).isNone &&
    (publicChild shake watch (2^31)).isNone && (master shake #[]).isNone &&
    (privateChild shake root (2^32)).isNone &&
    (match walk (privateChild shake) root [2^31+7,42] with
     | .ok node => node == normal | .error _ => false)

def checkSchnorr : Option Bool := do
  let m := text "libp521"
  let pk ← publicX (be 66 3)
  let sig ← signChecked shake (be 66 3) m (be 32 4)
  let wire ← Compact.encode sig
  let item := (pk,m,sig)
  let flipped := sig.set! 0 (sig[0]! ^^^ 128)
  return wire.size == 131 && Compact.verify shake pk m wire &&
    Compact.decode wire == some sig && (Compact.decode sig).isNone &&
    (Compact.decode (wire.extract 0 130)).isNone &&
    (List.range 5).all (fun i =>
      (Compact.decode (wire.set! 0 (wire[0]! ||| (4 <<< i.toUInt8)))).isNone) &&
    sig == schnorr shake 3 m (be 32 4) && !verify shake pk #[] sig &&
    !verify shake pk m (sig.extract 0 66 ++ be 66 n) && (liftX (be 66 p) 0).isNone &&
    (unpack (be 66 p)).isNone && !verify shake pk m flipped &&
    !verify shake (pk.set! 0 (pk[0]! ^^^ 128)) m sig &&
    batch shake [item,(pk,m,flipped)] [be 66 7] == some false &&
    batch shake [] [] == some false && batch shake [item] [] == some true &&
    batch shake [item,item] [be 66 7] == some true &&
    batch shake [item,(pk,#[],sig)] [be 66 7] == some false &&
    batch shake [item,item] [] == none && coefficient (be 66 n) == none &&
    coefficient (be 66 0) == none && coefficient (be 66 (2^527+1)) == some 1

def checkSession : Option Bool := do
  let m := be 32 1
  let keys := [pack (base 3),pack (base 5)]
  let g ← roster shake keys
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
  return [g.pk,u.pair,v.pair,z,w,final] ==
      (musigPair shake 3 5 m (be 32 10) (be 32 11) true).map Prod.snd &&
    ordered keys true == ordered keys.reverse true &&
    register a [] (be 132 0) == some [be 132 0] &&
    (register a [] (be 134 0)).isNone && (register a [] (b.pair.set! 66 2)).isNone &&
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
  let tp := pack (base 7)
  let pre ← preSign shake (be 66 3) m (be 32 4) tp
  let sig ← adapt pre (be 66 7)
  let flipped := pre.set! 0 (pre[0]! ^^^ 128)
  let malformed := pre.set! 0 (pre[0]! ||| 2)
  let malformedSig := sig.set! 0 (sig[0]! ||| 2)
  let wrong := (adapt pre (be 66 8)).getD #[]
  let a := 3
  let zeroNonce := tp ++ be 66 (shortChallenge shake [tp,pk,m] * a % n)
  let masked := (be 66 a).zipWith (· ^^^ ·) (derive shake 66 "schnorr/aux" [be 32 4])
  return verify shake pk m sig && extract pre sig tp == some (be 66 7) &&
    preVerify shake pk m tp pre && !verify shake pk m pre && !preVerify shake pk m tp sig &&
    !preVerify shake pk #[] tp pre && !preVerify shake pk m (pack (base 8)) pre &&
    !preVerify shake pk m tp flipped && !preVerify shake pk m tp (pre.push 0) &&
    !verify shake pk m wrong && extract pre wrong tp == none &&
    extract pre sig (pack (base 8)) == none && adapt pre (be 66 0) == none &&
    adapt pre (be 66 n) == none && (preSign shake (be 66 3) m (be 32 4) #[4]).isNone &&
    preSign shake (be 66 3) m (be 32 4) (pack (base 5)) != some pre &&
    adaptorNonce shake a pk tp m (be 32 4) != hash shake "schnorr/nonce" [masked,pk,m] &&
    extract pre (sig.set! 1 (sig[1]! ^^^ 1)) tp == none &&
    extract malformed malformedSig tp == none &&
    adapt malformed (be 66 7) == none &&
    adaptChecked shake pk m tp pre (be 66 7) == some sig &&
    (adaptChecked shake pk m tp pre (be 66 8)).isNone &&
    (adaptChecked shake pk m (pack (base 8)) pre (be 66 8)).isNone &&
    (adaptChecked shake pk #[] tp pre (be 66 7)).isNone &&
    (adaptChecked shake ((publicX (be 66 5)).getD #[]) m tp pre (be 66 7)).isNone &&
    (adaptChecked shake pk m tp (pre.set! 100 (pre[100]! ^^^ 1)) (be 66 7)).isNone &&
    verify shake pk m ((adapt zeroNonce (be 66 7)).getD #[]) &&
    !preVerify shake pk m tp zeroNonce &&
    (adaptChecked shake pk m tp zeroNonce (be 66 7)).isNone

def main : IO Unit := do
  for (name,result) in [("HD",checkHD),("Schnorr",checkSchnorr),("MuSig2",checkSession),
      ("adaptor",checkAdaptor)] do
    unless result == some true do throw <| IO.userError s!"{name} draft replay failed"
    IO.println s!"Checked {name} draft."
