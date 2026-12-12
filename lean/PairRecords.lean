import DraftStart
import PairOracle

namespace P521.Spec

set_option maxHeartbeats 230000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

private theorem times_base (k d : Nat) (hd : d < n) :
    times k (base d) = base ((k*d)%n) := by
  rw [base_affine _ hd,times_correct,base_affine _ (Nat.mod_lt _ prime_n.pos),
    reduce_action generator generator_annihilated,mul_smul]

private theorem live_base (k : Nat) (hk : k < n) (nz : k ≠ 0) : (base k).z ≠ 0 := by
  obtain ⟨_,x,y,h,eq,_⟩ := Triple.publicKey_correct k hk nz
  rw [base_affine _ hk,eq]
  simp [affinePoint]

private theorem build_roster (sp : Profile) (a b l : Bytes) (x y q : J) (w : Nat)
    (distinct : [a,b].eraseDups = [a,b]) (parsed : [a,b].mapM unpack = some [x,y])
    (digest : derive sp 64 "musig/list" [a ++ b] = l)
    (weight : hash sp "musig/weight" [l,a] = w) (nz : w ≠ 0)
    (sum : plus [times w x,times 1 y] = q) (finite : q.z ≠ 0) :
    roster sp [a,b] = some ⟨[a,b],[signed w q.y,signed 1 q.y],l,be 66 q.x⟩ := by
  have len : 2 ≤ [a,b].length := by simp
  have weights : [a,b].zipIdx.map (fun (k,i) => if i = 1 then 1 else
      hash sp "musig/weight" [l,k]) = [w,1] := by
    simp [List.zipIdx,weight]
  have used : [w,1].contains 0 = false := by simp [Ne.symm nz]
  have add : plus (List.zipWith times [w,1] [x,y]) = q := by
    simp only [List.zipWith_cons_cons,List.zipWith_nil_left,sum]
  have listHash : derive sp 64 "musig/list" [[a,b].foldl (· ++ ·) #[]] = l := by simp [digest]
  simp only [roster,len,distinct,and_self,guard_true,pure_bind,parsed,
    Option.bind_eq_bind,Option.bind_some,listHash,weights,used,add]
  simp [guard,finite]

private theorem two_keys (sp : Profile) (d f : Nat) (hd : d < n) (hf : f < n)
    (nd : d ≠ 0) (nf : f ≠ 0) :
    let a := compressed d
    let b := compressed f
    let l := derive sp 64 "musig/list" [a ++ b]
    let w := hash sp "musig/weight" [l,a]
    let q := base ((w*d+f)%n)
    [a,b].eraseDups = [a,b] → w ≠ 0 → (w*d+f)%n ≠ 0 →
    roster sp [a,b] = some ⟨[a,b],[signed w q.y,signed 1 q.y],l,be 66 q.x⟩ := by
  intro a b l w q distinct nz live
  have parsed : [a,b].mapM unpack = some [base d,base f] := by
    simp [List.mapM_cons,a,b,unpack_compressed _ hd nd,unpack_compressed _ hf nf]
  have sum : plus [times w (base d),times 1 (base f)] = q := by
    rw [times_base _ _ hd,times_base _ _ hf,one_mul,Nat.mod_eq_of_lt hf,
      normal_sum _ _ (Nat.mod_lt _ prime_n.pos) hf,Nat.mod_add_mod]
  exact build_roster sp a b l _ _ q w distinct parsed rfl rfl nz sum
    (live_base _ (Nat.mod_lt _ prime_n.pos) live)

private def decodePair (pair : Bytes) : Option (J × J) := do
  guard (pair.size = 134)
  return (← unpack (pair.extract 0 67), ← unpack (pair.extract 67 134))

private theorem decode_pair (a c : Nat) (ha : a < n) (hc : c < n) (na : a ≠ 0) (nc : c ≠ 0) :
    decodePair (compressed a ++ compressed c) = some (base a,base c) := by
  have la : (compressed a).size = 67 := by simp [compressed,be]
  have lc : (compressed c).size = 67 := by simp [compressed,be]
  have first : (compressed a ++ compressed c).extract 0 67 = compressed a := by
    rw [← la,Array.extract_append_left]
    simp
  have second : (compressed a ++ compressed c).extract 67 134 = compressed c := by
    rw [show 134 = (compressed a).size+(compressed c).size by omega,← la,Array.extract_append_right]
    simp
  simp [decodePair,la,lc,first,second,guard,unpack_compressed a ha na,unpack_compressed c hc nc]

private theorem two_pairs (sp : Profile) (g : Roster) (m : Bytes) (a c b d : Nat)
    (size : g.keys.length = 2)
    (ha : a < n) (hc : c < n) (hb : b < n) (hd : d < n)
    (na : a ≠ 0) (nc : c ≠ 0) (nb : b ≠ 0) (nd : d ≠ 0) :
    let pairs := [compressed a ++ compressed c,compressed b ++ compressed d]
    let u := (a+b)%n
    let v := (c+d)%n
    let t := hash sp "musig/binding" [compressed u,compressed v,g.pk,m]
    let r := base ((u+t*v)%n)
    let e := hash sp "schnorr/challenge" [be 66 r.x,g.pk,m]
    pairs.eraseDups = pairs → u ≠ 0 → v ≠ 0 → (u+t*v)%n ≠ 0 →
      prepare sp g m pairs = some ⟨[(base a,base c),(base b,base d)],t,r,e⟩ := by
  intro pairs u v t r e distinct nu nv nr
  let ps := [(base a,base c),(base b,base d)]
  have parse : pairs.mapM decodePair = some ps := by
    simp [pairs,ps,List.mapM_cons,decode_pair a c ha hc na nc,decode_pair b d hb hd nb nd]
  have left : plus (ps.map Prod.fst) = base u := normal_sum a b ha hb
  have right : plus (ps.map Prod.snd) = base v := normal_sum c d hc hd
  have small (k : Nat) : k%n < n := Nat.mod_lt _ prime_n.pos
  have sum : plus [base u,times t (base v)] = r := by
    rw [times_base _ _ (small _),normal_sum _ _ (small _) (small _),Nat.add_mod_mod]
  have count : pairs.length = g.keys.length := size.symm
  unfold decodePair at parse
  simp only [prepare,count,distinct,and_self,guard_true,pure_bind,parse]
  have ok : (base u).z ≠ 0 ∧ (base v).z ≠ 0 :=
    ⟨live_base _ (small _) nu,live_base _ (small _) nv⟩
  have final : r.z ≠ 0 := live_base _ (small _) nr
  simp only [Option.bind_eq_bind,Option.bind_some,left,right]
  unfold guard
  rw [ite_eq_left ok]
  change (do
    let q := plus [base u,times t (base v)]
    guard (q.z ≠ 0)
    return (⟨ps,t,q,hash sp "schnorr/challenge" [be 66 q.x,g.pk,m]⟩ : Round) : Option Round) = _
  simp [sum,final,guard,e,ps]

private theorem adjusted (k e w d y : Nat) (hw : w < n) :
    response k e (signed w y*d) = response k e (signed (w*d%n) y) := by
  have cast (a : Nat) (small : a < n) : (signed a y : ZMod n) =
      if y%2 = 0 then (a : ZMod n) else -(a : ZMod n) := by
    unfold signed
    split
    · rfl
    rw [ZMod.natCast_mod,Nat.cast_sub small.le,ZMod.natCast_self,zero_sub]
  have eq : ((k+e*(signed w y*d) : Nat) : ZMod n) = ((k+e*signed (w*d%n) y : Nat) : ZMod n) := by
    simp only [Nat.cast_add,Nat.cast_mul,cast _ hw,cast _ (Nat.mod_lt _ prime_n.pos),ZMod.natCast_mod]
    split <;> ring
  simpa only [ZMod.val_natCast,response] using congrArg ZMod.val eq

private theorem start_pair (sp : Profile) (g : Roster) (i d : Nat) (seed m : Bytes) (early : Bool)
    (len : seed.size = 32) (hd : d < n) (nd : d ≠ 0) (slot : g.keys[i]? = some (compressed d)) :
    let fields := [seed,be 66 d,compressed d,g.digest,g.pk]
    let nonce := fun (j : String) => if early then hash sp ("musig/pre/nonce" ++ j) fields
      else hash sp ("musig/nonce" ++ j) (fields ++ [m])
    let a := nonce "1"
    let b := nonce "2"
    let bound := if early then none else some m
    a ≠ 0 → b ≠ 0 →
    start sp g i d bound seed = some ⟨a,b,compressed a ++ compressed b,bound,g,i⟩ := by
  intro fields nonce a b bound na nb
  have secret : 0 < d ∧ d < n ∧ seed.size = 32 := ⟨Nat.pos_of_ne_zero nd,hd,len⟩
  have form : start sp g i d bound seed = (do
    guard (a ≠ 0 ∧ b ≠ 0)
    return (⟨a,b,compressed a ++ compressed b,bound,g,i⟩ : Secrets)) := by
    cases early <;> simp [start,secret,guard,slot,a,b,nonce,fields,bound]
  rw [form]
  simp [guard,na,nb]

private theorem combine_two (sp : Profile) (g : Roster) (m : Bytes) (pairs : List Bytes)
    (r : Round) (sa sb : Bytes) (za zb : Nat) (len : g.keys.length = 2)
    (ready : prepare sp g m pairs = some r)
    (one : checkShare g r 0 sa = some za) (two : checkShare g r 1 sb = some zb)
    (valid : verify sp g.pk m (be 66 r.nonce.x ++ be 66 ((za+zb)%n)) = true) :
    combine sp g m pairs [sa,sb] = some (be 66 r.nonce.x ++ be 66 ((za+zb)%n)) := by
  have checked : [sa,sb].zipIdx.mapM (fun (raw,i) => checkShare g r i raw) = some [za,zb] := by
    simp [List.zipIdx,List.mapM_cons,one,two]
  simp only [combine,len,List.length_cons,List.length_nil,show 0+1+1 = 2 by rfl,
    guard_true,pure_bind,ready,Option.bind_eq_bind,Option.bind_some,checked,
    List.sum_cons,List.sum_nil,add_zero,valid]
  rfl

-- The oracle adjusts the weighted secrets. The draft adjusts the
-- weights before multiplying. Replay both signers and their checks.
theorem pair_records (s : Profile) (d f : Nat) (m seedA seedB : Bytes)
    (preprocess : Bool) (hd : d < n) (hf : f < n) (nd : d ≠ 0) (nf : f ≠ 0)
    (la : seedA.size = 32) (lb : seedB.size = 32) :
  let a := compressed d
  let b := compressed f
  let l := derive s 64 "musig/list" [a ++ b]
  let w := hash s "musig/weight" [l,a]
  let key := (w*d+f)%n
  let q := base key
  let pk := be 66 q.x
  let nonce := fun (i : String) (seed : Bytes) (x : Nat) (pub : Bytes) =>
    if preprocess then hash s ("musig/pre/nonce" ++ i) [seed,be 66 x,pub,l,pk]
    else hash s ("musig/nonce" ++ i) [seed,be 66 x,pub,l,pk,m]
  let a1 := nonce "1" seedA d a
  let a2 := nonce "2" seedA d a
  let b1 := nonce "1" seedB f b
  let b2 := nonce "2" seedB f b
  let u := (a1+b1)%n
  let v := (a2+b2)%n
  let c := hash s "musig/binding" [compressed u,compressed v,pk,m]
  let k := (u+c*v)%n
  let records := musigPair s d f m seedA seedB preprocess
  let pairs := [compressed a1 ++ compressed a2,compressed b1 ++ compressed b2]
  let bound := if preprocess then none else some m
  [a,b].eraseDups = [a,b] → w ≠ 0 → key ≠ 0 →
  a1 ≠ 0 → a2 ≠ 0 → b1 ≠ 0 → b2 ≠ 0 →
  pairs.eraseDups = pairs → u ≠ 0 → v ≠ 0 → k ≠ 0 →
    ∃ g x y sa sb, roster s [a,b] = some g ∧
      records[0]? = some ("aggregate",g.pk) ∧
      start s g 0 d bound seedA = some x ∧ start s g 1 f bound seedB = some y ∧
      records[1]? = some ("nonceA",x.pair) ∧ records[2]? = some ("nonceB",y.pair) ∧
      attempt s (some x) d m [x.pair,y.pair] = (none,some sa) ∧
      attempt s (some y) f m [x.pair,y.pair] = (none,some sb) ∧
      records[3]? = some ("shareA",sa) ∧ records[4]? = some ("shareB",sb) ∧
      ∃ sig, combine s g m [x.pair,y.pair] [sa,sb] = some sig ∧
        records[5]? = some ("combined",sig) ∧ verify s g.pk m sig = true := by
  intro a b l w key q pk nonce a1 a2 b1 b2 u v c k records pairs bound
    distinct nw live na1 na2 nb1 nb2 unique nu nv nk
  let g : Roster := ⟨[a,b],[signed w q.y,signed 1 q.y],l,pk⟩
  let x : Secrets := ⟨a1,a2,compressed a1 ++ compressed a2,bound,g,0⟩
  let y : Secrets := ⟨b1,b2,compressed b1 ++ compressed b2,bound,g,1⟩
  have group : roster s [a,b] = some g := two_keys s d f hd hf nd nf distinct nw live
  have initA : start s g 0 d bound seedA = some x :=
    start_pair s g 0 d seedA m preprocess la hd nd rfl na1 na2
  have initB : start s g 1 f bound seedB = some y :=
    start_pair s g 1 f seedB m preprocess lb hf nf rfl nb1 nb2
  have small (i seed z pub) : nonce i seed z pub < n := by
    unfold nonce
    split <;> exact Nat.mod_lt _ prime_n.pos
  let r := base k
  let e := hash s "schnorr/challenge" [be 66 r.x,pk,m]
  let round : Round := ⟨[(base a1,base a2),(base b1,base b2)],c,r,e⟩
  have prep : prepare s g m pairs = some round := two_pairs s g m a1 a2 b1 b2 rfl
    (small _ _ _ _) (small _ _ _ _) (small _ _ _ _) (small _ _ _ _)
    na1 na2 nb1 nb2 unique nu nv nk
  have msg : bound = none ∨ bound = some m := by cases preprocess <;> simp [bound]
  have one := attempt_exact s g 0 d bound seedA m x pairs round (signed w q.y)
    initA msg rfl prep rfl
  have two := attempt_exact s g 1 f bound seedB m y pairs round (signed 1 q.y)
    initB msg rfl prep rfl
  dsimp only at one two
  rw [adjusted _ _ _ _ _ (show w < n from Nat.mod_lt _ prime_n.pos)] at one
  rw [adjusted _ _ 1 _ _ (by decide),one_mul,Nat.mod_eq_of_lt hf] at two
  refine ⟨g,x,y,_,_,group,rfl,initA,initB,rfl,rfl,one,two,rfl,rfl,?_⟩
  have left := local_response g round 0 d a1 a2 (signed w q.y)
    ⟨Nat.pos_of_ne_zero nd,hd⟩ (small _ _ _ _) (small _ _ _ _) rfl rfl rfl
  have right := local_response g round 1 f b1 b2 (signed 1 q.y)
    ⟨Nat.pos_of_ne_zero nf,hf⟩ (small _ _ _ _) (small _ _ _ _) rfl rfl rfl
  dsimp only at left right
  rw [adjusted _ _ _ _ _ (show w < n from Nat.mod_lt _ prime_n.pos)] at left
  rw [adjusted _ _ 1 _ _ (by decide),one_mul,Nat.mod_eq_of_lt hf] at right
  let share := fun (i j z : Nat) => response (signed ((i+c*j)%n) r.y) e (signed z q.y)
  let sig := be 66 r.x ++ be 66 ((share a1 a2 (w*d%n) + share b1 b2 f)%n)
  have output : records[5]? = some ("combined",sig) := rfl
  obtain ⟨_,rx,z,hr,hz,wire,pass⟩ := pair_signature s d f m seedA seedB preprocess hf live nk
  have same := congrArg Prod.snd (Option.some.inj (output.symm.trans wire))
  have valid : verify s g.pk m sig = true := by
    change sig = rx ++ z at same
    rw [same]
    exact (verify_iff s pk m rx z (by simp [pk,be]) hr hz).mpr pass
  exact ⟨sig,combine_two s g m pairs round _ _ _ _ rfl prep left right valid,output,valid⟩

end P521.Spec

open Lean Elab Command in
run_cmd do
  let name := ``P521.Spec.pair_records
  let deps ← liftCoreM (collectAxioms name)
  let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{name} uses unexpected axioms {extra}"
