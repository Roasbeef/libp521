import HardenedExtraction

/-!
Adaptive selection of one valid hardened child. The first phase receives
the parent's xpub and can query the XOF before selecting the child index.
The second phase can continue to query after receiving the child's full
private node (or rejection). On a pre-challenge cache hit the real side
keeps the original response rather than rewriting an answer already seen.
-/

namespace P521.Spec.HDOracle

structure Pick where
  index : Nat
  hard : 2^31 ≤ index
  legal : index < 2^32
  after : Option Node → Probe

inductive PickProbe where
  | choose (request : Pick)
  | ask (msg : Bytes) (len : Nat) (next : Bytes → PickProbe)

def choose (s : Profile) : PickProbe → Pick × List Bytes
  | .choose r => (r,[])
  | .ask m len next =>
    let out := choose s (next (s.expand m len))
    (out.1,m :: out.2)

def adaptiveBaseline (s : Profile) (a : (Bytes × Bytes) → PickProbe)
    (pub : Bytes × Bytes) (z : Nat) (c : Block 64) : Bool × List Bytes :=
  let (r,pre) := choose s (a pub)
  let (b,post) := run s (r.after (expose z c.val))
  (b,pre ++ post)

def adaptiveHard (s : Profile) (a : (Bytes × Bytes) → PickProbe)
    (d : Nat) (cc : Bytes) (z q : Nat) (c : Block 64) (tail : Bytes) : Bool :=
  let (r,pre) := choose s (a (packedParent d,cc))
  if query s "hd/hardened" [cc,be 66 d,be 4 r.index] ∈ pre then
    (run s (r.after (privateChild s (d,cc) r.index))).1
  else hardGame s (fun _ => r.after) d cc r.index z q c tail

private theorem extract_append (pk : Bytes) (lhs rhs : List Bytes)
    (haveRight : (extractLog pk rhs).isSome) : (extractLog pk (lhs ++ rhs)).isSome := by
  induction lhs with
  | nil => simpa
  | cons x xs ih =>
    rw [List.cons_append,extractLog]
    split
    · simp
    · exact ih

set_option exponentiation.threshold 2048

theorem adaptive_extract (s : Profile) (a : (Bytes × Bytes) → PickProbe)
    (d : Nat) (cc : Bytes) (z q : Nat) (c : Block 64) (tail : Bytes)
    (hd : d < n) (nz : 0 < d) (hz : z < n) (hq : q < 256^66/n) :
    let baseline := adaptiveBaseline s a (packedParent d,cc) z c
    adaptiveHard s a d cc z q c tail ≠ baseline.1 →
      (extractLog (packedParent d) baseline.2).isSome := by
  rcases h : choose s (a (packedParent d,cc)) with ⟨r,pre⟩
  simp only [adaptiveHard,adaptiveBaseline,h]
  let target := query s "hd/hardened" [cc,be 66 d,be 4 r.index]
  change (if target ∈ pre then (run s (r.after (privateChild s (d,cc) r.index))).1
    else hardGame s (fun _ => r.after) d cc r.index z q c tail) ≠
    (run s (r.after (expose z c.val))).1 →
    (extractLog (packedParent d) (pre ++ (run s (r.after (expose z c.val))).2)).isSome
  intro diff
  by_cases hc : target ∈ pre
  · refine extractLog_complete _ _ target (List.mem_append_left _ hc) ?_
    change IsLog (packedParent d)
      (queryScalar (query s "hd/hardened" [cc,be 66 d,be 4 r.index]))
    rw [hardened_queryScalar s d cc r.index hd]
    exact ⟨nz,hd,rfl⟩
  · rw [ite_eq_right hc] at diff
    exact extract_append _ _ _
      (hardened_extract s (fun _ => r.after) d cc r.index z q c tail hd nz
        r.hard r.legal hz hq diff)

end P521.Spec.HDOracle

open Lean Elab Command in
run_cmd do
  let name := ``P521.Spec.HDOracle.adaptive_extract
  let deps ← liftCoreM (collectAxioms name)
  let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{name} uses unexpected axioms {extra}"
