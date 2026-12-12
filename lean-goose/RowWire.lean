import RowModel
import Prepare

namespace Perennial
open P521 P521.Spec

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

def BatchRow.raw (row : BatchRow) : Batch.RawRow :=
  ⟨row.key,row.nonce,row.response,row.challenge⟩

-- Keep the two halves of the signature separate. This gives the
-- verifier and the batch equation exactly the same challenge bytes.
theorem prepareRow_exact (sp : Spec.Profile) (pk msg sig : List w8) :
    (prepareRow sp pk msg sig).map BatchRow.raw =
      Batch.prepare sp (transcriptBytes pk) (transcriptBytes msg)
        (transcriptBytes (sig.take 66)) (transcriptBytes (sig.drop 66)) := by
  unfold prepareRow Batch.prepare CanLift liftTriple rootValue rhsValue
    Batch.liftable Batch.evenTriple wideValue transcriptBytes
  simp only [Nat.zero_le, _root_.true_and, apply_ite (Option.map BatchRow.raw)]
  rfl

end Perennial
