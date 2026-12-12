import BucketModel
import MultiScalar

namespace Perennial
noncomputable section
open github_com.roasbeef.libp521.internal.curve
open P521.Spec

variable [GooseExts]

-- Both loops visit the same buckets, including the branch that
-- skips adding the running sum when its z coordinate vanishes.
omit [GooseExts] in
private theorem descend_walk (b : Piles) (q : Triple) (i : Nat) :
    descend b q i = Batch.walk b q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [descend,Batch.walk,ih]
    cases Batch.walk b q i
    rfl

theorem scanTerms_eq (xs : List term) (i : Nat) :
    scanTerms xs i = Batch.scan (fun t => decodeWords t.k') termPoint xs i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [scanTerms,Batch.scan,ih,descend_walk]
    rfl

end
end Perennial
