import SessionModel
import Admission
import FinishWire
import StartWire

namespace Perennial
open github_com.roasbeef.libp521.internal.curve
open github_com.roasbeef.libp521.schnorr.musig2 (Context)
open P521 P521.Spec

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

variable [GooseExts]

-- Sign computes the round before binding the group's message.
-- Combine computes it again afterwards. Only the supplied message,
-- public key and nonce roster affect the two calculations.
theorem round_agreement (sp : Spec.Profile) (g h : SigningGroup)
    (m : List w8) (ns : List PublicNonce) (t u : round) (pk : g.pk' = h.pk')
    (first : RoundResult sp g m (sumNonces ns) t true)
    (second : RoundResult sp h m (sumNonces ns) u true) :
    decodeWords t.b' = decodeWords u.b' ∧ decodeWords t.e' = decodeWords u.e' ∧
      t.odd'.toNat = u.odd'.toNat := by
  obtain ⟨a,c,sums,left⟩ := round_trace _ _ _ _ _ first
  obtain ⟨a',c',sums',right⟩ := round_trace _ _ _ _ _ second
  rw [pk] at left
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (sums.symm.trans sums'))
  obtain ⟨x,y,hx,hy,b,_,rx,odd,e⟩ := left
  obtain ⟨z,w,hz,hw,b',_,rx',odd',e'⟩ := right
  rw [hz.2.trans hx.2.symm,hw.2.trans hy.2.symm] at b'
  have same := b.trans b'.symm
  rw [same] at rx odd
  rw [rx.trans rx'.symm] at e
  exact ⟨same,e.trans e'.symm,odd.trans odd'.symm⟩

private theorem signer_weights (sp : Spec.Profile) (keys : List RosterKey)
    (ws : List scalar) (ns : List PublicNonce) (zs : List ShareBytes)
    (count : ws.length = keys.length) :
    ws.map decodeWords =
      ((List.range keys.length).map (signerAt sp keys ws ns zs)).map Triple.RawSigner.weight := by
  apply List.ext_getElem
  · simp [count]
  intro i hi _
  have pos : i < ws.length := by simpa using hi
  simp only [List.getElem_map,List.getElem_range,signerAt,List.getElem?_eq_getElem pos,Option.getD_some]

variable [DecidableEq PublicNonce]

-- These facts come from the public constructor, session, signing
-- and collection results. Neither the caller's nonce scalars nor a
-- second set of binding and challenge values are free parameters.
theorem session_trace (sp : Spec.Profile) (c : Context) (keys : List RosterKey)
    (ws : List scalar) (key : RosterKey) (fresh original m : List w8) (early : Bool)
    (own : PublicNonce) (finish : GoFunc) (ns : List PublicNonce)
    (total : w64) (w : scalar) (z : ShareBytes) (zs received : List ShareBytes)
    (g h : SigningGroup) (sig : GoArray w8 132)
    (size : 2 ≤ keys.length) (distinct : distinctKeys keys keys.length)
    (kw : ∀ k ∈ keys, k.arr.length = 67) (count : ws.length = keys.length)
    (digest : transcriptBytes c.group'.list'.arr = rosterHash sp keys)
    (group : ∃ q, rosterSum sp (rosterHash sp keys) keys keys.length = some q ∧
      q.z ≠ 0 ∧ transcriptBytes c.group'.pk'.arr = be 66 (q.x*q.z^(p-2)%p) ∧
      weightsMatch sp (rosterHash sp keys) keys ws keys.length (rosterY q))
    (signer : matchedSigner c keys key) (width : c.key'.key'.arr.length = 66)
    (entropy : fresh.length = 32)
    (weight : ws[sint.nat c.index']? = some w)
    (nonces : NonceRoster c.index' total total own ns)
    (shares : ShareRoster c.index' total total z received zs)
    (before : g.pk' = c.group'.pk') (after : h.pk' = c.group'.pk') :
    let sk := c.key'.key'.arr
    let fields := [fresh,sk,key.arr,c.group'.list'.arr,c.group'.pk'.arr]
    let k := fun j => if early then Spec.hash sp ("musig/pre/nonce" ++ j) (fields.map transcriptBytes)
      else Spec.hash sp ("musig/nonce" ++ j) ((fields ++ [original]).map transcriptBytes)
    NonceOutput (k "1") (k "2") own finish true →
    FinishResult sp g c.index' early original m key own ns w (wideValue sk)
      (k "1") (k "2") z true →
    CombineResult sp h m keys ws ns zs sig true →
    Triple.sessionTrace sp ⟨keys.map keyWire,ws.map decodeWords,
      transcriptBytes c.group'.list'.arr,transcriptBytes c.group'.pk'.arr⟩
      (sint.nat c.index') (transcriptBytes sk) (transcriptBytes fresh)
      (if early then none else some (transcriptBytes original))
      (transcriptBytes m) (nonceWire own) (transcriptBytes z.arr)
      (ns.map nonceWire) (zs.map fun x => transcriptBytes x.arr) (transcriptBytes sig.arr) := by
  intro sk fields k opened signedResult combined
  have init := start_trace sp c keys ws key fresh original early own finish true
    signer width entropy opened
  have guards : ns.length = sint.nat g.keys'.len ∧ (early = true ∨ m = original) := by
    unfold FinishResult at signedResult
    split at signedResult
    · rename_i valid
      exact ⟨valid.1,valid.2.2⟩
    cases signedResult.1
  obtain ⟨t,valid,first,localTrace⟩ := finish_trace sp g c.index' early original m key own ns w
    _ _ _ finish z true signer.2.2.2.2 opened total ⟨nonces,guards.1⟩ guards.2 signedResult
  cases valid
  · cases localTrace.1
  obtain ⟨u,second,len,shareLen,checked,wire,_⟩ := combined_signature _ _ _ _ _ _ _ _ combined
  obtain ⟨binding,challenge,sign⟩ := round_agreement sp g h m ns t u
    (before.trans after.symm) first second
  simp only [ite_true,binding,challenge,sign] at localTrace
  obtain ⟨q,agg,finite,pk,weights⟩ := group
  have roundOk := checked_round sp h m keys ws ns zs q u agg finite
    (by rw [after,pk]) weights len shareLen second checked
  rw [after] at roundOk
  let i := sint.nat c.index'
  have pos : i < keys.length := by
    have slot : keys[i]? = some key := signer.2.2.2.1
    exact (List.getElem?_eq_some_iff.mp slot).choose
  refine ⟨by simpa using size,distinct_keys_wire keys distinct,distinct_pairs_wire nonces,?_,
    _,_,_,_,_,_,signerAt sp keys ws ns zs i,k "1",k "2",
    ordered_round sp keys ws ns zs q u kw nonces.width shares.width agg len shareLen checked,
    roundOk,signer_weights sp keys ws ns zs count,?_,init,?_,?_,?_,wire⟩
  · simp only [digest,key_list,Array.empty_append,rosterHash]
  · simp [i,pos]
  · cases early
    · have same := guards.2.resolve_left (by decide)
      simp [same]
    · simp
  · simp [nonces.localPair]
  · unfold i signerAt
    rw [weight]
    exact localTrace.2.2

end Perennial
