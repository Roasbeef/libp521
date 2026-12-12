import Drafts
import SecurityTranscript

/-!
MuSig2 NonceGen at the boundary between the executable specification and
a random oracle. Distinctness is about **requests**, not answers. In
particular, fresh bytes from a signer do not rule out earlier guesses
of either full query by an adversary.
-/

namespace P521.Spec.Security.MuSig

inductive Slot where
  | first
  | second

structure Session where
  group : Roster
  index : Nat
  secret : Nat
  message : Option Bytes
  fresh : Bytes

def Session.valid (s : Session) :=
  (0 < s.secret ∧ s.secret < n ∧ s.fresh.size = 32) ∧
    s.group.keys[s.index]? = some (compressed s.secret)

def label (m : Option Bytes) (j : Slot) : String :=
  match m, j with
  | none, .first => "musig/pre/nonce" ++ "1"
  | none, .second => "musig/pre/nonce" ++ "2"
  | some _, .first => "musig/nonce" ++ "1"
  | some _, .second => "musig/nonce" ++ "2"

def Session.fields (s : Session) : List Bytes :=
  s.fresh :: be 66 s.secret :: compressed s.secret :: s.group.digest ::
    s.group.pk :: s.message.toList

def Session.request (s : Session) (id : String) (j : Slot) : Bytes :=
  query id 98 (label s.message j) s.fields

private theorem label_size (m : Option Bytes) (j : Slot) :
    (text (label m j)).size < 2^64 := by cases m <;> cases j <;> simp only [label] <;> decide

variable {s t : Session} {id : String} {j k : Slot}

theorem same_domain (h : s.request id j = t.request id k) :
    j = k ∧ s.message.isSome = t.message.isSome := by
  have eq := (domain_inj (label_size s.message j) (label_size t.message k)
    (by decide : 98 < 2^64) (by decide : 98 < 2^64) h).1
  cases hm : s.message <;> cases hn : t.message <;> cases j <;> cases k <;>
    simp [hm, hn, label] at eq ⊢

theorem slots_ne (s : Session) (id : String) :
    s.request id .first ≠ s.request id .second := by
  intro h
  cases (same_domain h).1

-- This covers both preprocessing and known messages, including some #[].
theorem same_request (hs : ∀ b ∈ s.fields, b.size < 2^64)
    (ht : ∀ b ∈ t.fields, b.size < 2^64) (h : s.request id j = t.request id k) :
    j = k ∧ s.fresh = t.fresh ∧ s.message = t.message := by
  obtain ⟨_, _, parts⟩ := query_inj (label_size s.message j) (label_size t.message k)
    (by decide : 98 < 2^64) (by decide : 98 < 2^64) hs ht h
  simp only [Session.fields, List.cons.injEq] at parts
  refine ⟨(same_domain h).1, parts.1, ?_⟩
  have eq := parts.2.2.2.2.2
  cases hm : s.message <;> cases hn : t.message <;> simp [hm, hn] at eq ⊢
  exact eq

-- A 98-byte string is represented by its big-endian integer including
-- leading zeroes. Reduce both samples, do not resample on zero.
abbrev Draw := Fin (256^98)

def sampled (s : Session) (x y : Draw) : Option Secrets := do
  let a := x.val % n
  let b := y.val % n
  guard (a ≠ 0 ∧ b ≠ 0)
  return ⟨a, b, compressed a ++ compressed b, s.message, s.group, s.index⟩

theorem start_eq_sampled (sp : Profile) (hs : s.valid) (x y : Draw)
    (first : sp.expand (s.request sp.id .first) 98 = be 98 x.val)
    (second : sp.expand (s.request sp.id .second) 98 = be 98 y.val) :
    start sp s.group s.index s.secret s.message s.fresh = sampled s x y := by
  have nonce (j : Slot) (z : Draw) (answer : sp.expand (s.request sp.id j) 98 = be 98 z.val) :
      hash sp (label s.message j) s.fields = z.val % n := by
    unfold hash
    rw [derive_eq, ← Session.request, answer, Triple.num_be _ _ z.isLt]
  have a := nonce .first x first
  have b := nonce .second y second
  simp only [start, guard, hs.1, and_self, ite_true, Option.pure_def, hs.2, Option.bind_eq_bind,
    Option.bind_some, eq_self]
  cases hm : s.message <;>
    simp only [Session.fields, hm, label, Option.toList,
      List.nil_append, List.cons_append] at a b ⊢ <;>
    simp only [a, b, sampled, hm, guard, Option.pure_def, Option.bind_eq_bind]

end P521.Spec.Security.MuSig
