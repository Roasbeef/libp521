import RoundInputs
import StartModel
import FinishModel

namespace P521.Spec.Triple

-- The captured index identifies one slot throughout the session.
-- Keep the actual group fields so the draft must recover them from
-- the key list, including the digest used to generate both nonces.
def sessionTrace (sp : Profile) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (m pair localBytes : Bytes) (pairs shares : List Bytes)
    (signature : Bytes) :=
  2 ≤ g.keys.length ∧ g.keys.eraseDups = g.keys ∧ pairs.eraseDups = pairs ∧
  g.digest = derive sp 64 "musig/list" [g.keys.foldl (· ++ ·) #[]] ∧
  ∃ xs rx b e odd total s a c,
    roundInputs sp g.keys pairs shares xs ∧
    checkedRound sp g.pk m rx xs b e odd total ∧
    g.weights = xs.map RawSigner.weight ∧ xs[i]? = some s ∧
    startTrace sp g i sk fresh bound a c (some pair) ∧
    (bound = none ∨ bound = some m) ∧ pairs[i]? = some pair ∧
    finishTrace (num sk) a c b e s.weight odd (some localBytes) ∧
    signature = rx ++ be 66 total

end P521.Spec.Triple
