import StartModel
import OriginalRound
import OpenRound

namespace Perennial
open github_com.roasbeef.libp521.internal.curve
open github_com.roasbeef.libp521.schnorr.musig2 (Context)
open P521 P521.Spec

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable [GooseExts]

-- Start reads the roster digest and aggregate key. The weights are
-- read only later, when a signer submits the local response.
theorem start_trace (sp : Spec.Profile) (c : Context) (keys : List RosterKey)
    (ws : List scalar) (key : RosterKey) (fresh m : List w8) (early : Bool)
    (own : PublicNonce) (finish : GoFunc) (ok : Bool)
    (signer : matchedSigner c keys key) (width : c.key'.key'.arr.length = 66)
    (entropy : fresh.length = 32) :
    let sk := c.key'.key'.arr
    let g := c.group'
    let fields := [fresh,sk,key.arr,g.list'.arr,g.pk'.arr]
    let k := fun j => if early then Spec.hash sp ("musig/pre/nonce" ++ j) (fields.map transcriptBytes)
      else Spec.hash sp ("musig/nonce" ++ j) ((fields ++ [m]).map transcriptBytes)
    NonceOutput (k "1") (k "2") own finish ok →
      Triple.startTrace sp ⟨keys.map keyWire,ws.map decodeWords,transcriptBytes g.list'.arr,
        transcriptBytes g.pk'.arr⟩ (sint.nat c.index') (transcriptBytes sk)
        (transcriptBytes fresh) (if early then none else some (transcriptBytes m))
        (k "1") (k "2") (if ok then some (nonceWire own) else none) := by
  intro sk g fields k result
  obtain ⟨small,nz,_,slot,parsed⟩ := signer
  refine ⟨by simp [sk,transcriptBytes,width],by simp [transcriptBytes,entropy],
    small,nz,keyWire key,?_,compressed_sec _ _ parsed,?_,?_,?_⟩
  · change (keys.map keyWire)[(sint.Z c.index').toNat]? = _
    rw [List.getElem?_map,slot]
    rfl
  · cases early <;> rfl
  · cases early <;> rfl
  unfold NonceOutput at result
  dsimp only at result ⊢
  split at result
  · rename_i bad
    rw [ite_eq_left bad,result.1]
    rfl
  rename_i good
  rw [ite_eq_right good,result.1]
  exact ⟨_,_,compressed_sec _ _ result.2.1,compressed_sec _ _ result.2.2.1,rfl⟩

end Perennial
