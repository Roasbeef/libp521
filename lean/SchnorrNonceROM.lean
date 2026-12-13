import Drafts
import SecurityTranscript

/-! Only the nonce address is programmed. The auxiliary mask and
    challenges use an arbitrary fixed expansion on separate domains. -/

namespace P521.Spec.Security.Nonce

abbrev Draw := Fin (256^66)

structure Request where
  sk : Bytes
  m : Bytes
  aux : Bytes

def Request.pk (s : Request) := be 66 (base (num s.sk)).x
def Request.secret (s : Request) := signed (num s.sk) (base (num s.sk)).y

def Request.valid (s : Request) :=
  publicX s.sk = some s.pk ∧ s.aux.size = 32

def Request.fields (s : Request) (sp : Profile) : List Bytes :=
  let mask := derive sp 66 "schnorr/aux" [s.aux]
  [(be 66 s.secret).zipWith (· ^^^ ·) mask, s.pk, s.m]

def Request.address (s : Request) (sp : Profile) :=
  query sp.id 66 "schnorr/nonce" (s.fields sp)

-- The caller supplies a nonce-domain table. On a miss it is the
-- caller's responsibility to sample and store before evaluating.
def cached (sp : Profile) (table : Bytes → Option Draw) : Profile :=
  ⟨sp.id, fun q w =>
    match w, table q with
    | 66, some x => be 66 x.val
    | _, _ => sp.expand q w⟩

-- The table contains only nonce addresses. This separation prevents
-- an entry from changing the self-check, even for the same key/message.
def IsNonceTable (sp : Profile) (table : Bytes → Option Draw) : Prop :=
  ∀ q, table q ≠ none → ∃ fields, q = query sp.id 66 "schnorr/nonce" fields

def sampled (sp : Profile) (s : Request) (x : Draw) : Option Bytes := do
  let k := x.val % n
  guard (k ≠ 0)
  let r := base k
  let rx := be 66 r.x
  let e := hash sp "schnorr/challenge" [rx, s.pk, s.m]
  let sig := rx ++ be 66 (response (signed k r.y) e s.secret)
  guard (verify sp s.pk s.m sig)
  return sig

variable {sp : Profile} {s t : Request} {table : Bytes → Option Draw}

theorem same_address (hs : ∀ b ∈ s.fields sp, b.size < 2^64)
    (ht : ∀ b ∈ t.fields sp, b.size < 2^64) (h : s.address sp = t.address sp) :
    s.pk = t.pk ∧ s.m = t.m := by
  obtain ⟨_, _, parts⟩ := query_inj (by decide : (text "schnorr/nonce").size < 2^64)
    (by decide : (text "schnorr/nonce").size < 2^64)
    (by decide : 66 < 2^64) (by decide : 66 < 2^64) hs ht h
  simp only [Request.fields, List.cons.injEq, and_true] at parts
  exact parts.2

private theorem challenge_eq (ht : IsNonceTable sp table) (xs : List Bytes) :
    hash (cached sp table) "schnorr/challenge" xs = hash sp "schnorr/challenge" xs := by
  have miss : table (query sp.id 66 "schnorr/challenge" xs) = none := by
    apply Classical.byContradiction
    intro h
    obtain ⟨ys, eq⟩ := ht _ h
    have labels := (domain_inj (by decide : (text "schnorr/challenge").size < 2^64)
      (by decide : (text "schnorr/nonce").size < 2^64)
      (by decide : 66 < 2^64) (by decide : 66 < 2^64) eq).1
    contradiction
  unfold hash
  rw [derive_eq, derive_eq]
  simp only [cached, miss]

theorem sign_cached (hs : s.valid) (ht : IsNonceTable sp table)
    {x : Draw} (hx : table (s.address sp) = some x) :
    signChecked (cached sp table) s.sk s.m s.aux = sampled sp s x := by
  have aux : derive (cached sp table) 66 "schnorr/aux" [s.aux] =
      derive sp 66 "schnorr/aux" [s.aux] := by
    -- The mask and nonce now have the same width. Their tags keep
    -- the cached nonce from changing the mask.
    have miss : table (query sp.id 66 "schnorr/aux" [s.aux]) = none := by
      apply Classical.byContradiction
      intro hit
      obtain ⟨ys, eq⟩ := ht _ hit
      have labels := (domain_inj (by decide : (text "schnorr/aux").size < 2^64)
        (by decide : (text "schnorr/nonce").size < 2^64)
        (by decide : 66 < 2^64) (by decide : 66 < 2^64) eq).1
      contradiction
    rw [derive_eq, derive_eq]
    simp [cached, miss]
  have nonce : hash (cached sp table) "schnorr/nonce" (s.fields sp) = x.val % n := by
    unfold hash
    rw [derive_eq]
    unfold Request.address at hx
    simp only [cached, hx, Triple.num_be _ _ x.isLt]
  have verify_eq (pk m sig : Bytes) : verify (cached sp table) pk m sig = verify sp pk m sig := by
    simp only [verify, equation, challenge_eq ht]
  unfold Request.fields Request.pk Request.secret at nonce
  simp only [signChecked, hs.1, guard, hs.2, eq_self, ite_true, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, schnorr, Request.pk, Request.secret, aux, nonce, verify_eq, challenge_eq ht,
    sampled]
  rfl

end P521.Spec.Security.Nonce
