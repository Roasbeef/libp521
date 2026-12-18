import Drafts
import SecurityTranscript

namespace P521.Spec.HDOracle

set_option exponentiation.threshold 2048

-- Separate the 66-byte prefix from the chain code before masking
-- the prefix to 521 bits and reducing modulo the group order.
abbrev Block (k : Nat) := { b : Bytes // b.size = k }

def packedParent (d : Nat) := pack (base d)

def decode (b : Bytes) : Nat × Bytes :=
  (num (b.extract 0 66) % 2^521 % n, b.extract 66 130)

theorem split_decode (s : Profile) (label : String) (parts : List Bytes) :
    split s label parts = decode (derive s 130 label parts) := rfl

-- Bijection of event fibers: for any predicate on the tweak (including
-- rejection of a zero master or zero child), fixing any chain code leaves
-- precisely the same set of admissible 66-byte prefixes. This is an exact
-- counting statement for uniform 130-byte answers, not a claim about Keccak.
abbrev Prefixes (ok : Nat → Prop) := { a : Block 66 // ok (num a.val % 2^521 % n) }
abbrev Fiber (ok : Nat → Prop) (c : Block 64) :=
  { b : Block 130 // ok (decode b.val).1 ∧ (decode b.val).2 = c.val }

private theorem decode_append (a : Block 66) (c : Block 64) :
    decode (a.val ++ c.val) = (num a.val % 2^521 % n, c.val) := by
  rcases a with ⟨a,ha⟩
  rcases c with ⟨c,hc⟩
  change decode (a ++ c) = (num a % 2^521 % n,c)
  unfold decode
  rw [show 130 = a.size + c.size by omega,← ha,
      Array.extract_append_left,Array.extract_append_right]
  simp

theorem split_fiber (ok : Nat → Prop) (c : Block 64) :
    ∃ (put : Prefixes ok → Fiber ok c) (get : Fiber ok c → Prefixes ok),
      Function.LeftInverse get put ∧ Function.LeftInverse put get := by
  let put : Prefixes ok → Fiber ok c := fun a =>
    ⟨⟨a.val.val ++ c.val,by simp [a.val.property,c.property]⟩,by
      rw [decode_append]; exact ⟨a.property,rfl⟩⟩
  let get : Fiber ok c → Prefixes ok := fun b =>
    ⟨⟨b.val.val.extract 0 66,by simp [b.val.property]⟩,b.property.1⟩
  refine ⟨put,get,?_,?_⟩
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    rcases a with ⟨⟨a,ha⟩,_⟩
    change (a ++ c.val).extract 0 66 = a
    rw [← ha,Array.extract_append_left]
    simp
  · intro b
    apply Subtype.ext
    apply Subtype.ext
    rcases b with ⟨⟨b,hb⟩,_,tail⟩
    change b.extract 66 130 = c.val at tail
    change b.extract 0 66 ++ c.val = b
    rw [← tail,Array.extract_append_extract]
    change b.extract 0 130 = b
    rw [← hb,Array.extract_size]

-- A fully sampled XOF table. Swap the entire stream at one raw input,
-- not a single output length: an adversary can ask for a shorter prefix.
-- In the ideal experiment the spare stream is an independent copy.
abbrev Stream := Nat → Bytes

def program (s : Profile) (target : Bytes) (spare : Stream) : Profile :=
  ⟨s.id,fun m => if m = target then spare else s.expand m⟩

def swap (target : Bytes) (w : Profile × Stream) : Profile × Stream :=
  (program w.1 target w.2,w.1.expand target)

theorem swap_twice (target : Bytes) (w : Profile × Stream) :
    swap target (swap target w) = w := by
  rcases w with ⟨⟨id,f⟩,r⟩
  simp only [swap,program,ite_true]
  congr 2
  funext x
  by_cases h : x = target <;> simp [h]

-- A finite adaptive decision tree after fixing the adversary's coins.
-- Log raw inputs with repetitions, irrespective of requested output length.
inductive Probe where
  | done (bit : Bool)
  | ask (msg : Bytes) (len : Nat) (next : Bytes → Probe)

def run (s : Profile) : Probe → Bool × List Bytes
  | .done b => (b,[])
  | .ask m len next =>
    let out := run s (next (s.expand m len))
    (out.1,m :: out.2)

theorem unchanged (s : Profile) (target : Bytes) (r : Stream) (a : Probe)
    (miss : target ∉ (run s a).2) :
    run (program s target r) a = run s a := by
  induction a with
  | done => rfl
  | ask m len next ih =>
    simp only [run,List.mem_cons,not_or] at miss
    have same : (program s target r).expand m = s.expand m :=
      ite_eq_right (Ne.symm miss.1)
    simp only [run,same,ih _ miss.2]

-- Capture the exact raw XOF input by using the spec's own framing.
def query (s : Profile) (label : String) (parts : List Bytes) : Bytes :=
  Security.query s.id 130 label parts

theorem split_program (s : Profile) (label : String) (parts : List Bytes) (r : Stream) :
    split (program s (query s label parts) r) label parts = decode (r 130) := by
  rw [split_decode]
  change decode ((if query s label parts = query s label parts then r else
    s.expand (query s label parts)) 130) = _
  rw [ite_eq_left rfl]

abbrev Node := Nat × Bytes

-- Both games give the same challenge including the Option failure bit.
-- The consistent game uses the swapped table. The independent game uses
-- the original table and the spare answer, with no dependence on the seed.
def independentMaster (r : Stream) : Option Node :=
  let node := decode (r 130)
  if node.1 ≠ 0 then some node else none

def masterGame (s : Profile) (r : Stream) (a : Option Node → Probe)
    (seed : Bytes) : Bool :=
  let table := program s (query s "hd/master" [seed]) r
  (run table (a (master table seed))).1

private theorem master_program (s : Profile) (seed : Bytes) (r : Stream)
    (valid : 32 ≤ seed.size ∧ seed.size ≤ 64) :
    master (program s (query s "hd/master" [seed]) r) seed = independentMaster r := by
  simp only [master,guard,ite_eq_left valid,pure_bind,split_program,independentMaster]
  split <;> rfl

-- With fixed seed length, a single raw XOF query can guess at most one
-- master seed: read its suffix. This holds even for a malformed query.
private def suffix (k : Nat) (m : Bytes) := m.extract (m.size - k) m.size

private theorem suffix_master (s : Profile) (seed : Bytes) :
    suffix seed.size (query s "hd/master" [seed]) = seed := by
  have last (a : Bytes) : suffix seed.size (a ++ seed) = seed := by
    rw [suffix,Array.size_append,Nat.add_sub_cancel,Array.extract_append_right]
    simp
  simp only [query,Security.query,derive,List.foldl_cons,List.foldl_nil,frame,← Array.append_assoc]
  exact last _

-- Pointwise over the table, spare stream and adversary's coins. With a
-- uniform seed from N distinct fixed-width candidates independent of those
-- choices, at most q/N of the coupled bits disagree for q independent-game
-- queries. No uniformity of reduced scalars or successful master is assumed.
theorem master_bound (s : Profile) (r : Stream) (a : Option Node → Probe)
    (seeds : List Bytes) (k : Nat) (range : 32 ≤ k ∧ k ≤ 64)
    (width : ∀ seed ∈ seeds, seed.size = k) (unique : seeds.Nodup) :
    let baseline := run s (a (independentMaster r))
    (seeds.filter (fun seed => masterGame s r a seed != baseline.1)).length ≤
      baseline.2.length := by
  intro baseline
  have size : (baseline.2.map (suffix k)).length = baseline.2.length := List.length_map _
  rw [← size]
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist unique)
  intro seed h
  obtain ⟨mem,diff⟩ := List.mem_filter.mp h
  have len := width seed mem
  have valid : 32 ≤ seed.size ∧ seed.size ≤ 64 := by rw [len]; exact range
  apply List.mem_map.mpr
  refine ⟨query s "hd/master" [seed],?_,by rw [← len]; exact suffix_master _ _⟩
  by_cases hit : query s "hd/master" [seed] ∈ baseline.2
  · exact hit
  exfalso
  apply (bne_iff_ne.mp diff)
  rw [masterGame,master_program s seed r valid,unchanged _ _ _ _ hit]

-- A hardened query contains a secret scalar, not a uniform independent
-- seed. An adversary may have a related public key or other side information.
-- Only reduce a difference to querying the exact input; do not infer q/N.
def independentChild (d : Nat) (r : Stream) : Option Node :=
  let (t,c) := decode (r 130)
  let out := ((d+t)%n,c)
  if out.1 ≠ 0 then some out else none

theorem hardened_hit (s : Profile) (r : Stream) (a : Option Node → Probe)
    (d : Nat) (cc : Bytes) (i : Nat) (hard : 2^31 ≤ i) (valid : i < 2^32) :
    let target := query s "hd/hardened" [cc,be 66 d,be 4 i]
    let table := program s target r
    let baseline := run s (a (independentChild d r))
    (run table (a (privateChild table (d,cc) i))).1 ≠ baseline.1 →
      target ∈ baseline.2 := by
  intro target table baseline diff
  have key : privateChild table (d,cc) i = independentChild d r := by
    simp only [privateChild,guard,ite_eq_left valid,pure_bind,child,ge_iff_le,hard,ite_true,
      table,target,split_program,independentChild]
    split <;> rfl
  by_cases hit : target ∈ baseline.2
  · exact hit
  exact False.elim (diff (by rw [key,unchanged s target r _ hit]))

-- In contrast, the normal-child input is public given the xpub and index.
-- Anyone with these inputs can make the exact query, so hardened_hit
-- cannot give a meaningful hiding argument for normal tweaks.
theorem normal_public (s : Profile) (d : Nat) (cc : Bytes) (i : Nat)
    (normal : i < 2^31) :
    let pub := (packedParent d,cc)
    let target := query s "hd/normal" [pub.2,pub.1,be 4 i]
    privateChild s (d,cc) i = independentChild d (s.expand target) := by
  have valid : i < 2^32 := Nat.lt_trans normal (by decide)
  have link (parts : List Bytes) :
      decode (s.expand (query s "hd/normal" parts) 130) = split s "hd/normal" parts := rfl
  simp only [privateChild,guard,ite_eq_left valid,pure_bind,child,ge_iff_le,
    Nat.not_le_of_lt normal,ite_false,independentChild,packedParent,link]
  split <;> rfl

end P521.Spec.HDOracle

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.HDOracle.split_decode, ``P521.Spec.HDOracle.split_fiber,
      ``P521.Spec.HDOracle.swap_twice, ``P521.Spec.HDOracle.unchanged,
      ``P521.Spec.HDOracle.split_program, ``P521.Spec.HDOracle.master_bound,
      ``P521.Spec.HDOracle.hardened_hit, ``P521.Spec.HDOracle.normal_public] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
