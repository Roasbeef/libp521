import SessionExact
import MuSigTranscript

/-!
The local signer need not be the signer whose share we inspect. The
selected position refers to the ordered public slices in the session
trace. Neither the secret nor the nonce seed is input to the reader.
-/
namespace P521.Spec.Security.MuSig

open SchnorrCurve Triple

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

namespace Transcript

/-- The session trace is the conclusion of the Go session replay. -/
def recorded (t : Transcript) (sp : Profile) : Prop :=
  t.slot < t.keys.length ∧
  ∃ g i sk fresh bound pair localBytes, t.keys = g.keys ∧
    sessionTrace sp g i sk fresh bound t.message pair localBytes t.pairs t.shares t.signature

/-- Decode only the selected key and nonce pair. The two offsets match
    the compressed encodings in the nonce registration message. -/
def points (t : Transcript) : Option J × Option J × Option J :=
  (t.keys[t.slot]?.bind unpack,
   t.pairs[t.slot]?.bind fun raw => unpack (raw.extract 0 67),
   t.pairs[t.slot]?.bind fun raw => unpack (raw.extract 67 134))

private theorem pair_decode (s : RawSigner) (hu : parsed s.first) (hv : parsed s.second) :
    unpack ((pairBytes s).extract 0 67) = some (materialize s.first) ∧
    unpack ((pairBytes s).extract 67 134) = some (materialize s.second) := by
  let u := pack (materialize s.first)
  let v := pack (materialize s.second)
  have a : u.size = 67 := by simp [u,pack,be]
  have b : v.size = 67 := by simp [v,pack,be]
  have left : (u ++ v).extract 0 67 = u := by
    rw [← a,Array.extract_append_left]
    simp
  have right : (u ++ v).extract 67 134 = v := by
    rw [show 134 = u.size + v.size by omega,← a,Array.extract_append_right]
    simp
  unfold pairBytes
  rw [left,right]
  exact ⟨parsed_unpack _ hu,parsed_unpack _ hv⟩

/-- The same slot supplies all three points and the checked response.
    In particular, no independently constructed Round is an input. -/
theorem replay {t : Transcript} {sp : Profile} (ok : t.recorded sp) :
    ∃ row p u v, t.read sp = some row ∧
      t.points = (some (affinePoint p), some (affinePoint u), some (affinePoint v)) ∧
      row.accepts p u v := by
  obtain ⟨idx,g,i,sk,fresh,bound,pair,localBytes,keys,trace⟩ := ok
  obtain ⟨made,_,_,_,combined,_⟩ := session_exact _ _ _ _ _ _ _ _ _ _ _ _ trace
  obtain ⟨_,_,unique,_,xs,rx,b,e,odd,total,_,_,_,inputs,checked,_⟩ := trace
  have width : g.pk.size = 66 := by rw [checked.2.1]; simp [be]
  obtain ⟨_,r,prep,all,_⟩ := (combine_exact _ _ _ _ _ _ width).mp combined
  have count := inputs.1
  have pos : t.slot < xs.length := by rwa [← count,← keys]
  have ready := checked.2.2.2.1
  have valid := ready xs[t.slot] (List.getElem_mem pos)
  obtain ⟨_,ps,_,_,_⟩ := recover_inputs _ _ _ _ _ inputs
  rw [ps] at unique prep
  obtain ⟨r',prep',pairs,_⟩ := prepare_round sp g t.message rx xs b e odd count.symm unique
    (fun s hs => ⟨(ready s hs).2.1,(ready s hs).2.2.1⟩) checked.2.2.1
  have same := Option.some.inj (prep'.symm.trans prep)
  subst r'
  rw [← ps] at prep
  obtain ⟨k,_,_,z,slot,_,stored,decoded,_⟩ := inputs.2.2.2 t.slot pos
  have passed := all (z,t.slot) (List.mem_zipIdx_iff_getElem?.mpr stored)
  let s := xs[t.slot]
  have key : g.keys[t.slot]?.bind unpack = some (materialize s.key) := by
    obtain ⟨tag,body,rfl,width,parsed⟩ := decoded
    exact Option.bind_eq_some_iff.mpr ⟨_,slot,unpack_decoded _ _ _ width parsed⟩
  refine ⟨⟨g,r,t.slot,z⟩,Batch.value s.key,Batch.value s.first,Batch.value s.second,
    ?_,?_,key,?_,passed⟩
  · simp only [read,keys,made,Option.bind_eq_bind,Option.bind_some,combined,
      guard_true,prep,stored,Option.pure_def]
  · obtain ⟨u,v⟩ := pair_decode s valid.2.1 valid.2.2.1
    have wire : t.pairs[t.slot]? = some (pairBytes s) := by
      simp only [ps,List.getElem?_map,List.getElem?_eq_getElem pos,Option.map_some,s]
    unfold points
    rw [keys]
    refine Prod.ext key (Prod.ext ?_ ?_)
    · exact Option.bind_eq_some_iff.mpr ⟨_,wire,u⟩
    · exact Option.bind_eq_some_iff.mpr ⟨_,wire,v⟩
  · change r.pairs[t.slot]? = some (pairPoints s)
    simp only [pairs,List.getElem?_map,List.getElem?_eq_getElem pos,Option.map_some,s]

/-- An independently decoded key and pair identify the same equation.
    Only their affine coordinates need to agree. -/
theorem accepts {t : Transcript} {sp : Profile} {row : ShareRow} {p u v : Point}
    (ok : t.recorded sp) (read : t.read sp = some row)
    (decoded : t.points = (some (affinePoint p), some (affinePoint u), some (affinePoint v))) :
    row.accepts p u v := by
  obtain ⟨a,x,y,z,ha,points,key,pair,check⟩ := replay ok
  obtain rfl := Option.some.inj (ha.symm.trans read)
  have eq := points.symm.trans decoded
  simp only [Prod.mk.injEq,Option.some.injEq] at eq
  rw [eq.1] at key
  rw [eq.2.1,eq.2.2] at pair
  exact ⟨key,pair,check⟩

end Transcript

/-- Three completed sessions can select different positions. The
    determinant is computed on the rows recovered from the bytes. -/
theorem TranscriptFork.recorded_wins {t : TranscriptFork} {sp : Profile} {p u v : Point}
    (sessions : ∀ s ∈ [t.a,t.b,t.c], s.recorded sp ∧
      s.points = (some (affinePoint p), some (affinePoint u), some (affinePoint v)))
    (independent : ∀ a b c, t.a.read sp = some a → t.b.read sp = some b →
      t.c.read sp = some c → (ShareFork.mk a b c).det ShareRow.coefficient ≠ 0) :
    t.wins sp p := by
  obtain ⟨ha,pa⟩ := sessions t.a (by simp)
  obtain ⟨hb,pb⟩ := sessions t.b (by simp)
  obtain ⟨hc,pc⟩ := sessions t.c (by simp)
  obtain ⟨a,_,_,_,ra,_⟩ := Transcript.replay ha
  obtain ⟨b,_,_,_,rb,_⟩ := Transcript.replay hb
  obtain ⟨c,_,_,_,rc,_⟩ := Transcript.replay hc
  exact ⟨a,b,c,ra,rb,rc,independent a b c ra rb rc,u,v,
    Transcript.accepts ha ra pa,Transcript.accepts hb rb pb,Transcript.accepts hc rc pc⟩

end P521.Spec.Security.MuSig
