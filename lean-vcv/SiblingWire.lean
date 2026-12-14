import MasterExposure

/-!
Run the sibling experiment from the serialized constructor result. Each
new hardened index uses the original parent bytes. Only the reply to
the strategy converts a successful child back to an integer.
-/
namespace P521.Spec.HDOracle.Multi

open Triple SchnorrCurve OracleComp Security DiffieHellman
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

local instance : SampleableType Scalar := SampleableType.ofFintype _

def childBytes (sp : Profile) (parent : HD.Wire) (i : Index) : Option HD.Wire :=
  let (t,c) := split sp "hd/hardened" [parent.2,parent.1,be 4 i.val]
  let b := be 66 ((num parent.1 + num (be 66 t)) % n)
  if b = Array.replicate 66 (0 : UInt8) then none else some (b,c)

/-- Construct the exact private trace at an in-range hardened index.
    The 66-byte tweak is decoded before adding it to the parent. -/
theorem child_trace (sp : Profile) (d : Secret) (cc : Block 64) (i : Index) :
    HD.privateStep sp (serialize cc d) i.val (childBytes sp (serialize cc d) i) := by
  let node := split sp "hd/hardened" [cc.val,be 66 d.val,be 4 i.val]
  have dec := num_be 66 d.val (lt_trans d.property.2 (by decide))
  have small : num (be 66 d.val) < n := by rw [dec]; exact d.property.2
  have ht := (split_tweak sp "hd/hardened" [cc.val,be 66 d.val,be 4 i.val] _ rfl).2
  refine ⟨"hd/hardened",be 66 d.val,?_,be 66 node.1,node.2,?_,?_,?_⟩
  · rw [privateInput,ite_eq_left i.property.1]
    exact ⟨rfl,rfl⟩
  · rw [ite_eq_left i.property.1]; rfl
  · rw [ite_eq_left i.property.1]; rfl
  · split
    · exact ⟨_,rfl,rfl⟩
    · rename_i bad
      exact False.elim (bad ⟨small,ht⟩)

def decodedChild (out : Option HD.Wire) : Option Node :=
  out.map fun w => (num w.1,w.2)

/-- This direction applies to any matching trace, including rejection. -/
theorem child_reply (sp : Profile) (d : Secret) (cc : Block 64) (i : Index)
    (out : Option HD.Wire) (trace : HD.privateStep sp (serialize cc d) i.val out) :
    decodedChild out = privateChild sp (d.val,cc.val) i.val := by
  have dec := num_be 66 d.val (lt_trans d.property.2 (by decide))
  have eq := privateTrace_exact sp (be 66 d.val) cc.val i.val out (by simp [be])
    (by rw [dec]; exact d.property.2) (by rw [dec]; exact d.property.1.ne') trace
  rw [dec] at eq
  have small : (child sp (d.val,cc.val) i.val).1 < n := Nat.mod_lt _ prime_n.pos
  rw [eq]
  simp only [privateChild,i.property.2,guard_true,pure_bind,decodedChild]
  split
  · rename_i zero
    simp [guard,zero]
  · rename_i nz
    simp [guard,nz,num_be 66 _ (lt_trans small (by decide))]

def wireFresh (parent : HD.Wire) (tail : Index → Bytes) : Fresh Raw :=
  fun s log i x =>
    let m := HDOracle.query s "hd/hardened" [parent.2,parent.1,be 4 i.val]
    let stream : Stream := fun len => (be 98 x.1 ++ x.2.val ++ tail i).extract 0 len
    let t := if m ∈ log then s else program s m stream
    (t, decodedChild (childBytes t parent i))

theorem fresh_eq (d : Secret) (cc : Block 64) (tail : Index → Bytes) :
    wireFresh (serialize cc d) tail = deriveFresh d cc.val tail := by
  funext s log i x
  refine Prod.ext rfl ?_
  exact child_reply _ d cc i _ (child_trace _ d cc i)

/-- Rejection returns false. Setup sees only the public key and chain
    code. Every fresh sibling call receives the same private parent. -/
def wireExperiment (setup : PublicSetup) (k : Nat) : Option HD.Wire → ProbComp Bool
  | none => pure false
  | some parent => do
    let w ← setup (packedParent (num parent.1),parent.2)
    let xs ← tape drawRaw k
    return (play (wireFresh parent w.tail) w.table [] (fun _ => none) xs w.strategy).1

theorem wire_eq (setup : PublicSetup) (k : Nat) (cc : Block 64) (d : Option Secret) :
    wireExperiment setup k (d.map (serialize cc)) = exposeSiblings cc setup k d := by
  cases d with
  | none => rfl
  | some x =>
    have key : num (serialize cc x).1 = x.val :=
      num_be 66 _ (lt_trans x.property.2 (by decide))
    simp only [Option.map_some,wireExperiment,key,fresh_eq,exposeSiblings,experiment,
      pure_bind,real]
    rfl

/-- Reproduce the constructor's byte test on a supplied expansion. -/
def masterBytes (cc : Block 64) (x : Wide) : Option HD.Wire :=
  let node := decode (be 98 x.val ++ cc.val)
  let key := be 66 node.1
  if key = Array.replicate 66 (0 : UInt8) then none else some (key,node.2)

def masterStream (s : Profile) (seed : Bytes) (cc : Block 64) (x : Wide) : Stream :=
  fun len => (be 98 x.val ++ cc.val ++ s.expand (query s "hd/master" [seed]) len).extract 0 len

/-- Keep the exact profile that realizes a trace, so the sibling game
    can make further probes at the programmed address. -/
theorem programmed_master (baseProfile : Profile) (seed : Bytes) (cc : Block 64)
    (length : 32 ≤ seed.size ∧ seed.size ≤ 64) (x : Wide) :
    let sp := program baseProfile (query baseProfile "hd/master" [seed])
      (masterStream baseProfile seed cc x)
    Triple.masterTrace sp seed (masterBytes cc x) ∧
      derive sp 162 "hd/master" [seed] = be 98 x.val ++ cc.val := by
  let buf := be 98 x.val ++ cc.val
  let addr := HDOracle.query baseProfile "hd/master" [seed]
  let stream : Stream := fun len => (buf ++ baseProfile.expand addr len).extract 0 len
  let sp := program baseProfile addr stream
  have size : buf.size = 162 := by simp [buf,be,cc.property]
  have answer : derive sp 162 "hd/master" [seed] = buf := by
    change (if addr = addr then stream else baseProfile.expand addr) 162 = _
    rw [ite_eq_left rfl]
    have front := Array.extract_append_left (as := buf) (bs := baseProfile.expand addr 162)
    rw [Array.extract_size,size] at front
    exact front
  refine ⟨?_,answer⟩
  change Triple.masterTrace sp seed _
  rw [masterTrace,ite_eq_left length,split_decode,answer]
  exact ⟨_,_,rfl,rfl,rfl⟩

/-- Witness the family of traces in the ideal experiment. Only the
    master address is programmed. This is not an assumption that a
    fixed hash function realizes every prefix for the same seed. -/
theorem master_runs (baseProfile : Profile) (seed : Bytes) (cc : Block 64)
    (length : 32 ≤ seed.size ∧ seed.size ≤ 64) (x : Wide) :
    ∃ sp, Triple.masterTrace sp seed (masterBytes cc x) ∧
      derive sp 162 "hd/master" [seed] = be 98 x.val ++ cc.val := by
  exact ⟨_,programmed_master baseProfile seed cc length x⟩

/-- A family of valid-length master traces drives the public experiment.
    The random oracle setup for siblings sees only the resulting xpub. -/
theorem wire_hardened (seed : Bytes) (cc : Block 64)
    (length : 32 ≤ seed.size ∧ seed.size ≤ 64)
    (out : Wide → Option HD.Wire)
    (runs : ∀ x, ∃ sp, Triple.masterTrace sp seed (out x) ∧
      derive sp 162 "hd/master" [seed] = be 98 x.val ++ cc.val)
    (setup : PublicSetup) (k : Nat) :
    let real := ($ᵗ Wide) >>= fun x => wireExperiment setup k (out x)
    let sim := parents >>= fun d => simulate (packedParent d.val,cc.val) setup k
    ENNReal.absDiff Pr{let b ← real}[b = true] Pr{let b ← sim}[b.1 = true] ≤
      (drawEpsilon + 1 / (n : ℝ≥0∞)) + ((k : ℝ≥0∞) * prefixLoss +
        Pr{let ok ← dlogExperiment generator (solver cc.val setup k)}[ok = true]) := by
  intro real sim
  have eq : (fun x => wireExperiment setup k (out x)) =
      fun x => exposeSiblings cc setup k (root (reducedChallenge x)) := by
    funext x
    obtain ⟨sp,trace,answer⟩ := runs x
    rw [master_wire sp seed _ trace x cc (fun _ => answer),ite_eq_left length,wire_eq]
  unfold real
  rw [eq]
  simpa only [map_eq_bind_pure_comp,bind_assoc,Function.comp_def,pure_bind,sim] using
    master_hardened cc setup k

end
end P521.Spec.HDOracle.Multi
