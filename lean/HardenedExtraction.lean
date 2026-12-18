import HDOracle
import WideScalar

/-!
One exposed hardened child. The ideal challenge includes the child's
private scalar and chain code, but not the secret tweak or the parent
scalar. The adversary receives the parent xpub and may adapt XOF queries
to all this information, including failure of the child derivation.
-/

namespace P521.Spec.HDOracle

open Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

-- The final framed fields are F(be 66 d) and F(be 4 i). Their
-- payloads have fixed width, so start 78 bytes from the end.
def queryScalar (m : Bytes) : Nat :=
  num (m.extract (m.size - 78) (m.size - 12))

theorem hardened_queryScalar (s : Profile) (d : Nat) (cc : Bytes) (i : Nat) (hd : d < n) :
    queryScalar (query s "hd/hardened" [cc,be 66 d,be 4 i]) = d := by
  have grab (header : Bytes) :
      queryScalar (header ++ (be 66 d ++ frame (be 4 i))) = d := by
    have a : (be 66 d).size = 66 := by simp [be]
    have b : (frame (be 4 i)).size = 12 := by simp [frame,be]
    have c : (header ++ (be 66 d ++ frame (be 4 i))).size = header.size + 78 := by
      simp [Array.size_append,a,b]
    rw [queryScalar,c,show header.size + 78 - 78 = header.size by omega,
      show header.size + 78 - 12 = header.size + 66 by omega,Array.extract_append_right]
    have ea := Array.extract_append_left (as := be 66 d) (bs := frame (be 4 i))
    rw [Array.extract_size,a] at ea
    rw [ea]
    exact num_be _ _ (Nat.lt_trans hd (by decide))
  simp only [query,Security.query,derive,List.foldl_cons,List.foldl_nil]
  have eq (x : Bytes) : frame x = be 8 x.size ++ x := rfl
  rw [eq (be 66 d)]
  have glue (header length scalar index : Bytes) :
      header ++ (length ++ scalar) ++ index = (header ++ length) ++ (scalar ++ index) := by
    simp only [Array.append_assoc]
  rw [glue]
  exact grab _

-- This only recognizes a candidate by its public key. Accepting any
-- candidate suffices to solve the encoded discrete-log search problem.
def IsLog (pk : Bytes) (k : Nat) : Prop :=
  0 < k ∧ k < n ∧ packedParent k = pk

instance (pk : Bytes) (k : Nat) : Decidable (IsLog pk k) := by unfold IsLog; infer_instance

def extractLog (pk : Bytes) : List Bytes → Option Nat
  | [] => none
  | m :: ms => if IsLog pk (queryScalar m) then some (queryScalar m) else extractLog pk ms

theorem extractLog_sound (pk : Bytes) (log : List Bytes) (k : Nat)
    (h : extractLog pk log = some k) : IsLog pk k := by
  induction log with
  | nil => contradiction
  | cons m ms ih =>
    by_cases hk : IsLog pk (queryScalar m)
    · rw [extractLog,ite_eq_left hk,Option.some.injEq] at h
      exact h ▸ hk
    · rw [extractLog,ite_eq_right hk] at h
      exact ih h

theorem extractLog_complete (pk : Bytes) (log : List Bytes) (m : Bytes)
    (h : m ∈ log) (hk : IsLog pk (queryScalar m)) : (extractLog pk log).isSome := by
  induction log with
  | nil => contradiction
  | cons a ms ih =>
    by_cases ha : IsLog pk (queryScalar a)
    · simp only [extractLog,ite_eq_left ha,Option.isSome_some]
    · rw [extractLog,ite_eq_right ha]
      rcases List.mem_cons.mp h with rfl | h
      · contradiction
      · exact ih h

def expose (z : Nat) (cc : Bytes) : Option Node :=
  if z = 0 then none else some (z,cc)

-- The high seven bits remain visible in the raw answer. For each of
-- their 128 settings we use one representative of every scalar.
def balancedPrefix (d z quotient : Nat) : Nat := 2^521*quotient + (z+n-d)%n

theorem sub_add_mod (d z : Nat) (hd : d < n) (hz : z < n) :
    (d + (z+n-d)%n) % n = z := by
  have h : d + (z+n-d) = z+n := by omega
  rw [Nat.add_mod_mod, h, Nat.add_mod_right, Nat.mod_eq_of_lt hz]

theorem add_sub_mod (d t : Nat) (hd : d < n) (ht : t < n) :
    ((d+t)%n+n-d)%n = t := by
  by_cases h : d+t < n
  · rw [Nat.mod_eq_of_lt h, show d+t+n-d = t+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),Nat.mod_eq_of_lt (show d+t-n < n by omega),
      show d+t-n+n-d = t by omega,Nat.mod_eq_of_lt ht]

private theorem raw_lt (q r : Nat) (hq : q < 256^66/n) (hr : r < n) :
    2^521*q + r < 256^66 := by
  have step := Nat.mul_le_mul_left (2^521) (show q+1 ≤ 256^66/n from hq)
  rw [Nat.mul_add,Nat.mul_one,show 2^521 * (256^66/n) = 256^66 by decide] at step
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_trans hr (by decide : n < 2^521)) _) step

theorem balancedPrefix_lt (d z quotient : Nat) (hq : quotient < 256^66/n) :
    balancedPrefix d z quotient < 256^66 :=
  raw_lt _ _ hq (Nat.mod_lt _ (by decide))

-- Index the balanced subset densely, omitting the gap at the end
-- of each block. The parent permutes the residues within each block.
abbrev FullBlocks := Fin (n * (256^66/n))

def balancedChoice (d : Nat) (z : Fin n) (q : Fin (256^66/n)) : FullBlocks :=
  ⟨n*q.val + (z.val+n-d)%n,by
    have r := Nat.mod_lt (z.val+n-d) (show 0 < n by decide)
    have le := Nat.mul_le_mul_left n (show q.val+1 ≤ 256^66/n from q.isLt)
    rw [Nat.mul_add,Nat.mul_one] at le
    omega⟩

def balancedParts (d : Nat) (x : FullBlocks) : Fin n × Fin (256^66/n) :=
  (⟨(d+x.val)%n,Nat.mod_lt _ (by decide)⟩,
    ⟨x.val/n,(Nat.div_lt_iff_lt_mul (show 0 < n by decide)).mpr
      (by simpa only [Nat.mul_comm (256^66/n) n] using x.isLt)⟩)

theorem balanced_choice_parts (d : Nat) (hd : d < n) (x : FullBlocks) :
    balancedChoice d (balancedParts d x).1 (balancedParts d x).2 = x := by
  apply Fin.ext
  change n*(x.val/n) + ((d+x.val)%n+n-d)%n = x.val
  rw [← Nat.add_mod_mod,add_sub_mod d _ hd (Nat.mod_lt _ (by decide)),Nat.div_add_mod]

theorem balanced_parts_choice (d : Nat) (hd : d < n) (z : Fin n) (q : Fin (256^66/n)) :
    balancedParts d (balancedChoice d z q) = (z,q) := by
  apply Prod.ext <;> apply Fin.ext
  · change (d+(n*q.val+(z.val+n-d)%n))%n = z.val
    rw [Nat.add_left_comm,Nat.mul_add_mod,sub_add_mod d z.val hd z.isLt]
  · change (n*q.val+(z.val+n-d)%n)/n = q.val
    rw [Nat.mul_add_div (show 0 < n by decide),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),Nat.add_zero]

-- Restore the seven high bits above the 521-bit residue. A raw
-- observer can distinguish different high bits of the same scalar.
def expandBalanced (i : Nat) : Nat := 2^521*(i/n) + i%n

theorem expandBalanced_lt (i : FullBlocks) : expandBalanced i.val < 256^66 :=
  raw_lt _ _ (balancedParts 0 i).2.isLt (Nat.mod_lt _ (by decide))

theorem expandBalanced_injective : Function.Injective expandBalanced := by
  have undo (i : Nat) :
      n*(expandBalanced i / 2^521) + expandBalanced i % 2^521 = i := by
    have small := Nat.lt_trans (Nat.mod_lt i (by decide : 0 < n)) (by decide : n < 2^521)
    rw [expandBalanced,Nat.mul_add_div (by decide : 0 < 2^521),Nat.div_eq_of_lt small,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt small,Nat.div_add_mod]
  intro i j eq
  exact (undo i).symm.trans (by rw [eq,undo])

@[simp] theorem expandBalanced_choice (d : Nat) (z : Fin n) (q : Fin (256^66/n)) :
    expandBalanced (balancedChoice d z q).val = balancedPrefix d z.val q.val := by
  have small := Nat.mod_lt (z.val+n-d) (by decide : 0 < n)
  simp only [balancedChoice,expandBalanced,balancedPrefix,Nat.mul_add_div (by decide : 0 < n),
    Nat.div_eq_of_lt small,Nat.add_zero,Nat.mul_add_mod,Nat.mod_mod]

-- The omitted raw prefixes form 128 gaps of size 2^521 - n.
-- Count both outcomes so the bound applies to every test of the full prefix.
theorem balanced_prefix_bias (test : Nat → Bool) :
    let total := 256^66
    let cap := n*(total/n)
    let cut := total % n
    cap * Security.hits total test ≤ total * Security.hits cap (test ∘ expandBalanced) + cap*cut ∧
      total * Security.hits cap (test ∘ expandBalanced) ≤ cap * Security.hits total test + cap*cut ∧
      cut * 2^262 < total := by
  intro total cap cut
  have len : total = cap + cut := (Nat.div_add_mod total n).symm
  let kept := (List.range cap).map expandBalanced
  have distinct : kept.Nodup :=
    List.Pairwise.map expandBalanced (fun _ _ ne eq => ne (expandBalanced_injective eq))
      List.nodup_range
  have subset : kept ⊆ List.range total := by
    intro x mem
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (expandBalanced_lt ⟨i,List.mem_range.mp h⟩)
  have le (f : Nat → Bool) : kept.countP f ≤ (List.range total).countP f := by
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
    exact (distinct.sublist List.filter_sublist).length_le_of_subset (List.filter_subset f subset)
  have gap : (List.range total).countP test ≤ kept.countP test + cut := by
    have k := List.length_eq_countP_add_countP test (l := kept)
    have a := List.length_eq_countP_add_countP test (l := List.range total)
    rw [show kept.length = cap by simp [kept]] at k
    rw [List.length_range] at a
    have := le (fun x => ¬test x)
    omega
  unfold Security.hits
  rw [← List.countP_map]
  have hits : kept.countP test ≤ cap := by
    simpa only [kept,List.length_map,List.length_range] using
      (List.countP_le_length (p := test) (l := kept))
  constructor
  · have h := Nat.mul_le_mul_left cap gap
    rw [Nat.mul_add] at h
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : cap ≤ total)) _)
  constructor
  · rw [show total * kept.countP test = cap * kept.countP test + kept.countP test * cut by
      rw [Nat.mul_comm _ cut,← Nat.add_mul,← len]]
    exact Nat.add_le_add (Nat.mul_le_mul_left cap (le test)) (Nat.mul_le_mul_right cut hits)
  · exact (Security.wide_bias test).2.2

theorem balanced_decode (d z quotient : Nat) (c : Block 64)
    (hd : d < n) (hz : z < n) (hq : quotient < 256^66/n) :
    let b := decode (be 66 (balancedPrefix d z quotient) ++ c.val)
    ((d+b.1)%n,b.2) = (z,c.val) := by
  have a : (be 66 (balancedPrefix d z quotient)).size = 66 := by simp [be]
  have readTail :
      (be 66 (balancedPrefix d z quotient) ++ c.val).extract 66 130 = c.val := by
    have e := Array.extract_append_right (as := be 66 (balancedPrefix d z quotient))
      (bs := c.val) (i := c.val.size)
    rw [Array.extract_size,a,c.property] at e
    exact e
  have readHead := Array.extract_append_left (as := be 66 (balancedPrefix d z quotient))
    (bs := c.val)
  rw [Array.extract_size,a] at readHead
  simp only [decode,readTail,readHead]
  have small := Nat.lt_trans (Nat.mod_lt (z+n-d) (by decide : 0 < n)) (by decide : n < 2^521)
  rw [num_be _ _ (balancedPrefix_lt d z quotient hq),balancedPrefix,Nat.mul_add_mod,
    Nat.mod_eq_of_lt small,Nat.mod_mod,sub_add_mod d z hd hz]

-- A canonical, coherent XOF replacement. The tail supplies all bytes
-- after offset 130; callers can query any prefix length of the stream.
def prepared (d z quotient : Nat) (c : Block 64) (tail : Bytes) : Stream :=
  fun len => (be 66 (balancedPrefix d z quotient) ++ c.val ++ tail).extract 0 len

theorem prepared_output (d z quotient : Nat) (c : Block 64) (tail : Bytes)
    (hd : d < n) (hz : z < n) (hq : quotient < 256^66/n) :
    independentChild d (prepared d z quotient c tail) = expose z c.val := by
  have w : (be 66 (balancedPrefix d z quotient) ++ c.val).size = 130 := by
    simp [be,c.property]
  have pref : prepared d z quotient c tail 130 =
      be 66 (balancedPrefix d z quotient) ++ c.val := by
    unfold prepared
    rw [← w,Array.extract_append_left,Array.extract_size]
  have h := balanced_decode d z quotient c hd hz hq
  dsimp only at h
  simp only [independentChild,pref]
  change (if ((d + (decode (be 66 (balancedPrefix d z quotient) ++ c.val)).1)%n,
      (decode (be 66 (balancedPrefix d z quotient) ++ c.val)).2).1 ≠ 0 then
    some ((d + (decode (be 66 (balancedPrefix d z quotient) ++ c.val)).1)%n,
      (decode (be 66 (balancedPrefix d z quotient) ++ c.val)).2)
    else none) = expose z c.val
  rw [h]
  simp [expose]

-- The actual baseline needs no parent scalar. It uses only public
-- inputs, the independent exposed child and the attacker's coins.
def hardBaseline (s : Profile) (a : (Bytes × Bytes) → Option Node → Probe)
    (pub : Bytes × Bytes) (z : Nat) (c : Block 64) : Bool × List Bytes :=
  run s (a pub (expose z c.val))

def hardGame (s : Profile) (a : (Bytes × Bytes) → Option Node → Probe)
    (d : Nat) (cc : Bytes) (i z quotient : Nat) (c : Block 64) (tail : Bytes) : Bool :=
  let table := program s (query s "hd/hardened" [cc,be 66 d,be 4 i])
    (prepared d z quotient c tail)
  (run table (a (packedParent d,cc) (privateChild table (d,cc) i))).1

theorem hardened_extract (s : Profile) (a : (Bytes × Bytes) → Option Node → Probe)
    (d : Nat) (cc : Bytes) (i z quotient : Nat) (c : Block 64) (tail : Bytes)
    (hd : d < n) (nz : 0 < d) (hard : 2^31 ≤ i) (legal : i < 2^32)
    (hz : z < n) (hq : quotient < 256^66/n) :
    let real := hardGame s a d cc i z quotient c tail
    let base := hardBaseline s a (packedParent d,cc) z c
    real ≠ base.1 → (extractLog (packedParent d) base.2).isSome := by
  intro real base gap
  have hit := hardened_hit s (prepared d z quotient c tail) (a (packedParent d,cc))
    d cc i hard legal
  rw [prepared_output d z quotient c tail hd hz hq] at hit
  have found := hit gap
  refine extractLog_complete (packedParent d) base.2 _ found ?_
  rw [hardened_queryScalar s d cc i hd]
  exact ⟨nz,hd,rfl⟩

-- In normal derivation the same query is computable from the xpub;
-- knowing a single normal child secret and the parent xpub gives the
-- parent secret exactly, with no ideal-RO or DLog assumption.
def normalParent (s : Profile) (pub : Bytes × Bytes) (i x : Nat) : Nat :=
  let t := (split s "hd/normal" [pub.2,pub.1,be 4 i]).1
  (x+n-t)%n

theorem normal_recover_parent (s : Profile) (d : Nat) (cc : Bytes) (i : Nat) (x : Node)
    (hd : d < n) (normal : i < 2^31) (exposed : privateChild s (d,cc) i = some x) :
    normalParent s (packedParent d,cc) i x.1 = d := by
  have hi : i < 2^32 := Nat.lt_trans normal (by decide)
  simp only [privateChild,guard,ite_eq_left hi,pure_bind,child,ge_iff_le,
    Nat.not_le_of_lt normal,ite_false] at exposed
  split at exposed
  · cases Option.some.inj exposed
    unfold normalParent
    rw [Nat.add_comm d]
    exact add_sub_mod _ d (Nat.mod_lt _ (by decide)) hd
  · contradiction

end P521.Spec.HDOracle

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.HDOracle.hardened_queryScalar, ``P521.Spec.HDOracle.extractLog_sound,
      ``P521.Spec.HDOracle.balanced_choice_parts, ``P521.Spec.HDOracle.balanced_parts_choice,
      ``P521.Spec.HDOracle.expandBalanced_injective, ``P521.Spec.HDOracle.expandBalanced_choice,
      ``P521.Spec.HDOracle.balanced_prefix_bias,
      ``P521.Spec.HDOracle.hardened_extract, ``P521.Spec.HDOracle.normal_recover_parent] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
