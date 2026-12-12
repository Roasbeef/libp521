import RoundModel

namespace P521.Spec.Triple

def readsPoint (wire : Bytes) (a : Triple) :=
  ∃ tag body, wire = #[tag] ++ body ∧ body.size = 66 ∧ decoded tag body a

-- Carry each input at its original index. The binding and challenge
-- hashes are already part of checkedRound. The list digest instead
-- comes from the roster constructor.
def roundInputs (sp : Profile) (keys pairs shares : List Bytes) (xs : List RawSigner) :=
  let digest := derive sp 64 "musig/list" [keys.foldl (· ++ ·) #[]]
  keys.length = xs.length ∧ pairs.length = xs.length ∧ shares.length = xs.length ∧
  ∀ i (h : i < xs.length), ∃ k u v z,
    keys[i]? = some k ∧ pairs[i]? = some (u ++ v) ∧ shares[i]? = some z ∧
    readsPoint k xs[i].key ∧ readsPoint u xs[i].first ∧ readsPoint v xs[i].second ∧
    z.size = 66 ∧ num z = xs[i].z ∧ xs[i].coefficient ≠ 0 ∧
    xs[i].coefficient = if i = 1 then 1 else hash sp "musig/weight" [digest,k]

end P521.Spec.Triple
