import Roster
import CombineSig
import SignFromStart

namespace Perennial
open github_com.roasbeef.libp521.schnorr.musig2

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

-- A peer share has no signer tag. The arrival order determines its
-- slot, even when two peers submit identical bytes. The last call
-- checks the whole list before the round can cache a signature.
structure ShareRoster (index count total : w64) (own : ShareBytes)
    (received xs : List ShareBytes) : Prop where
  len : xs.length = sint.nat total
  slot : 0 ≤ sint.Z index ∧ sint.Z index < sint.Z total
  bounds : 1 ≤ sint.Z count ∧ sint.Z count ≤ sint.Z total
  size : received.length + 1 = sint.nat count
  localShare : xs[sint.nat index]? = some own
  width : ∀ z ∈ xs, z.arr.length = 66
  peer : ∀ i : w64, 1 ≤ sint.Z i → sint.Z i < sint.Z count →
    xs[sint.nat (peerSlot index i)]? = received[sint.nat i - 1]?

theorem signed_roster (index total : w64) (slot : 0 ≤ sint.Z index ∧ sint.Z index < sint.Z total)
    (z : ShareBytes) (width : z.arr.length = 66) :
    ShareRoster index (W64 1) total z []
      ((List.replicate (sint.nat total) (zero_val ShareBytes)).set (sint.nat index) z) := by
  have inside : sint.nat index < sint.nat total := by word
  refine ⟨by simp,slot,by word,rfl,by simp [inside],?_,?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with old | eq
    · have zero := (List.mem_replicate.mp old).2
      rw [zero]
      rfl
    exact eq.symm ▸ width
  intro i lo hi
  exfalso
  word

theorem ShareRoster.submit {index count total : w64} {own : ShareBytes}
    {received xs : List ShareBytes} (h : ShareRoster index count total own received xs)
    (room : sint.Z count < sint.Z total) (z : ShareBytes) (width : z.arr.length = 66) :
    ShareRoster index (count + W64 1) total own (received ++ [z])
      (xs.set (sint.nat (peerSlot index count)) z) := by
  have bounds := h.bounds
  have slot := h.slot
  have size := h.size
  have len := h.len
  have pos := peer_bounds index count total bounds.1 room
  have inside : sint.nat (peerSlot index count) < xs.length := by word
  have away : sint.nat (peerSlot index count) ≠ sint.nat index := by word
  refine ⟨by simp [len],slot,by word,?_,?_,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]
    word
  · rw [List.getElem?_set_ne away]
    exact h.localShare
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with old | eq
    · exact h.width _ old
    exact eq.symm ▸ width
  intro i lo hi
  by_cases eq : i = count
  · subst i
    rw [show sint.nat count - 1 = received.length by omega]
    simp [inside]
  have before : sint.Z i < sint.Z count := by word
  have order := peer_distinct index i count lo before
  have first := peer_bounds index i total lo (by omega)
  have diff : sint.nat (peerSlot index count) ≠ sint.nat (peerSlot index i) := by word
  rw [List.getElem?_set_ne diff,List.getElem?_append_left (by word)]
  exact h.peer i lo before

variable [GooseExts]

-- Full nonce and share lists use the same skip over the local
-- index. This identifies the expected signer for each submission.
-- It makes no assumption about who actually sent those bytes.
theorem ShareRoster.full {index total : w64} {own : ShareBytes}
    {received xs : List ShareBytes} (h : ShareRoster index total total own received xs)
    {pair : github_com.roasbeef.libp521.internal.curve.PublicNonce} {ns}
    (nonces : NonceRoster index total total pair ns)
    (j : w64) (pos : 0 ≤ sint.Z j) (lt : sint.Z j < sint.Z total) (peer : j ≠ index) :
    ∃ i : w64, 1 ≤ sint.Z i ∧ sint.Z i < sint.Z total ∧ peerSlot index i = j ∧
      xs[sint.nat j]? = received[sint.nat i - 1]? ∧
      ∃ p, ns[sint.nat j]? = some p ∧ p ≠ pair := by
  obtain ⟨i,lo,hi,atSlot,p,stored,distinct,_⟩ := nonces.full j pos lt peer
  have placed := h.peer i lo hi
  rw [atSlot] at placed
  exact ⟨i,lo,hi,atSlot,placed,p,stored,distinct⟩

theorem ShareRoster.collected {st : round} {own : ShareBytes}
    {received xs : List ShareBytes}
    (h : ShareRoster st.index' st.numShares' st.shares'.len own received xs)
    (room : st.numShares' ≠ st.shares'.len) (z : ShareBytes) (width : z.arr.length = 66) :
    let next := Perennial.collected st
    let shares := submitted st xs z
    (1 ≤ sint.Z st.numShares' ∧ sint.Z st.numShares' < sint.Z st.shares'.len) ∧
    ShareRoster next.index' next.numShares' next.shares'.len own (received ++ [z]) shares ∧
    (¬sint.Z next.numShares' < sint.Z st.shares'.len ↔ next.numShares' = next.shares'.len) := by
  have bounds := h.bounds
  have lt : sint.Z st.numShares' < sint.Z st.shares'.len := by word
  refine ⟨⟨bounds.1,lt⟩,h.submit lt z width,?_⟩
  simp only [Perennial.collected]
  word

end Perennial
