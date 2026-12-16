import Drafts
import RoundModel

namespace P521.Spec.Triple

-- The optional message selects both the domain and the final field.
def nonceScalar (sp : Profile) (g : Roster) (sk key fresh : Bytes)
    (bound : Option Bytes) (j : String) :=
  let fields := [fresh,sk,key,g.digest,g.pk]
  match bound with
  | none => hash sp ("musig/pre/nonce" ++ j) fields
  | some m => hash sp ("musig/nonce" ++ j) (fields ++ [m])

def startTrace (sp : Profile) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (a c : Nat) (out : Option Bytes) :=
  sk.size = 66 ∧ fresh.size = 32 ∧ num sk < n ∧ num sk ≠ 0 ∧
  ∃ key, g.keys[i]? = some key ∧ packedBytes (accumulate (num sk) 105) key ∧
    a = nonceScalar sp g sk key fresh bound "1" ∧
    c = nonceScalar sp g sk key fresh bound "2" ∧
    let u := accumulate a 105
    let v := accumulate c 105
    if u.z = 0 ∨ v.z = 0 then out = none
    else ∃ left right, packedBytes u left ∧ packedBytes v right ∧ out = some (left ++ right)

end P521.Spec.Triple
