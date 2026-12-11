import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

namespace P521.Lucas

-- Each step removes one prime power from the predecessor. At the end
-- there are no more prime divisors to check.
def checked (m a r : Nat) : Prop :=
  ∀ q : Nat, q.Prime → q ∣ r → (a : ZMod m)^((m-1)/q) ≠ 1

theorem done (m a : Nat) : checked m a 1 :=
  fun _ hq hd => False.elim (hq.not_dvd_one hd)

theorem take {m a : Nat} (q k r : Nat) (hp : q.Prime)
    (test : (a : ZMod m)^((m-1)/q) ≠ 1) (rest : checked m a r) :
    checked m a (q^k*r) := by
  intro d hd divides
  rcases hd.dvd_mul.mp divides with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hd hp).mp (hd.dvd_of_dvd_pow h)
    exact eq.symm ▸ test
  · exact rest d hd h

theorem certify (m a : Nat) (h : (a : ZMod m)^(m-1) = 1)
    (tests : checked m a (m-1)) : m.Prime :=
  lucas_primality m a h tests

end P521.Lucas
