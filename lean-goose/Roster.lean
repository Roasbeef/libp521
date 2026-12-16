import NewSession
import Register
import NonceGen

namespace Perennial
open github_com.roasbeef.libp521.internal.curve (PublicNonce)
open github_com.roasbeef.libp521.schnorr.musig2 (Context)

set_option exponentiation.threshold 2048

variable [GooseExts]

def pairWidth (p : PublicNonce) :=
  p.First'.arr.length = 66 ∧ p.Second'.arr.length = 66

-- The local signer occupies its slot before any peer arrives. Counts
-- include that signer. A peer stored at count i stays in that slot.
structure NonceRoster (index count total : w64) (own : PublicNonce)
    (ns : List PublicNonce) : Prop where
  len : ns.length = sint.nat total
  slot : 0 ≤ sint.Z index ∧ sint.Z index < sint.Z total
  bounds : 1 ≤ sint.Z count ∧ sint.Z count ≤ sint.Z total
  localPair : ns[sint.nat index]? = some own
  width : ∀ pair ∈ ns, pairWidth pair
  vacant : ∀ i : w64, sint.Z count ≤ sint.Z i → sint.Z i < sint.Z total →
    ns[sint.nat (peerSlot index i)]? = some (zero_val PublicNonce)
  accepted : ∀ i : w64, 1 ≤ sint.Z i → sint.Z i < sint.Z count →
    ∃ p, ns[sint.nat (peerSlot index i)]? = some p ∧ p ≠ own ∧
      ∀ j : w64, 1 ≤ sint.Z j → sint.Z j < sint.Z i →
        ns[sint.nat (peerSlot index j)]? ≠ some p


theorem initial_roster (index total : w64) (own : PublicNonce)
    (slot : 0 ≤ sint.Z index ∧ sint.Z index < sint.Z total)
    (k1 k2 : Nat) (finish : GoFunc) (out : NonceOutput k1 k2 own finish true) :
    NonceRoster index (W64 1) total own
      ((List.replicate (sint.nat total) (zero_val PublicNonce)).set (sint.nat index) own) ∧
      finish ≠ func.nil := by
  have bytes (q : P521.Spec.Triple) (bs : GoArray w8 66) (h : Packed q bs true) :
      bs.arr.length = 66 := by
    unfold Packed at h
    split at h
    · simp at h
    have len := congrArg Array.size h.2
    simpa [P521.Spec.pack,P521.Spec.be] using len
  unfold NonceOutput at out
  dsimp only at out
  split at out
  · simp at out
  have good : pairWidth own := ⟨bytes _ _ out.2.1,bytes _ _ out.2.2.1⟩
  refine ⟨⟨by simp,slot,by word,?_,?_,?_,?_⟩,out.2.2.2⟩
  · simp [show sint.nat index < sint.nat total by word]
  · intro pair mem
    rcases List.mem_or_eq_of_mem_set mem with old | eq
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp old
      exact ⟨rfl,rfl⟩
    exact eq.symm ▸ good
  · intro i lo hi
    have pos := peer_bounds index i total (by word) hi
    have away : sint.nat index ≠ sint.nat (peerSlot index i) := by word
    have inside : sint.nat (peerSlot index i) < sint.nat total := by word
    rw [List.getElem?_set_ne away]
    simp [inside]
  · intro i lo hi
    exfalso
    word

-- This characterizes the duplicate check for every pair, including zero.
-- No value in an unregistered peer slot can affect the result.
theorem NonceRoster.fresh_iff {index count total : w64} {own : PublicNonce}
    {ns : List PublicNonce} (h : NonceRoster index count total own ns)
    (room : count ≠ total) (pair : PublicNonce) :
    freshNonce index count own ns pair ↔ pair ≠ own ∧
      ∀ i : w64, 1 ≤ sint.Z i → sint.Z i < sint.Z count →
        ns[sint.nat (peerSlot index i)]? ≠ some pair := by
  have bounds := h.bounds
  have slot := h.slot
  have next := peer_bounds index count total bounds.1 (by word)
  constructor
  · intro fresh
    refine ⟨Ne.symm fresh.1,?_⟩
    intro i lo hi seen
    apply fresh.2
    have pos := peer_bounds index i total lo (by omega)
    have order := peer_distinct index i count lo hi
    have earlier : sint.nat (peerSlot index i) < sint.nat (peerSlot index count) := by word
    exact List.mem_of_getElem? ((List.getElem?_take_of_lt earlier).trans seen)
  rintro ⟨localNe,peers⟩
  refine ⟨Ne.symm localNe,?_⟩
  intro seen
  obtain ⟨j,inside,atJ⟩ := List.getElem_of_mem seen
  have lt : j < sint.nat (peerSlot index count) := by
    rw [List.length_take] at inside
    omega
  have stored : ns[j]? = some pair := by
    rw [← List.getElem?_take_of_lt lt,List.getElem?_eq_getElem inside,atJ]
  by_cases here : j = sint.nat index
  · rw [here,h.localPair] at stored
    exact localNe (Option.some.inj stored.symm)
  let i := if j < sint.nat index then W64 j + W64 1 else W64 j
  have range : 1 ≤ sint.Z i ∧ sint.Z i < sint.Z count := by
    unfold i
    unfold peerSlot at lt
    split at lt <;> split <;> word
  apply peers i range.1 range.2
  have eq : sint.nat (peerSlot index i) = j := by
    unfold peerSlot i
    split <;> split <;> word
  rw [eq,stored]

-- These are exactly the successful store and count update in
-- wp_register. Rejection leaves both the slice and count unchanged.
theorem NonceRoster.register {index count total : w64} {own : PublicNonce}
    {ns : List PublicNonce} (h : NonceRoster index count total own ns)
    (room : count ≠ total) (pair : PublicNonce) (width : pairWidth pair)
    (fresh : freshNonce index count own ns pair) :
    NonceRoster index (count + W64 1) total own
      (ns.set (sint.nat (peerSlot index count)) pair) := by
  have bounds := h.bounds
  have slot := h.slot
  have len := h.len
  have lt : sint.Z count < sint.Z total := by word
  have place := peer_bounds index count total bounds.1 lt
  have inside : sint.nat (peerSlot index count) < ns.length := by word
  have away : sint.nat (peerSlot index count) ≠ sint.nat index := by word
  have earlier (i : w64) (lo : 1 ≤ sint.Z i) (hi : sint.Z i < sint.Z count) :
      sint.nat (peerSlot index count) ≠ sint.nat (peerSlot index i) := by
    have order := peer_distinct index i count lo hi
    have first := peer_bounds index i total lo (by omega)
    word
  refine ⟨by simp [len],slot,by word,?_,?_,?_,?_⟩
  · rw [List.getElem?_set_ne away]
    exact h.localPair
  · intro p mem
    rcases List.mem_or_eq_of_mem_set mem with old | eq
    · exact h.width _ old
    exact eq.symm ▸ width
  · intro i lo hi
    have after : sint.Z count < sint.Z i := by word
    have later := peer_bounds index i total (by omega) hi
    have order := peer_distinct index count i bounds.1 after
    have diff : sint.nat (peerSlot index count) ≠ sint.nat (peerSlot index i) := by word
    rw [List.getElem?_set_ne diff]
    exact h.vacant i (by omega) hi
  intro i lo hi
  by_cases eq : i = count
  · subst i
    refine ⟨pair,by simp [inside],?_,?_⟩
    · exact ((h.fresh_iff room pair).mp fresh).1
    intro j hj hj'
    rw [List.getElem?_set_ne (earlier j hj hj')]
    exact ((h.fresh_iff room pair).mp fresh).2 j hj hj'
  have before : sint.Z i < sint.Z count := by word
  obtain ⟨p,atSlot,different,distinct⟩ := h.accepted i lo before
  rw [List.getElem?_set_ne (earlier i lo before)]
  refine ⟨p,atSlot,different,?_⟩
  intro j hj hj'
  rw [List.getElem?_set_ne (earlier j hj (by omega))]
  exact distinct j hj hj'

-- Before the store, the peer slot still contains the zero pair
-- allocated by NewSession, regardless of earlier rejections.
theorem NonceRoster.next_empty {index count total : w64} {own : PublicNonce}
    {ns : List PublicNonce} (h : NonceRoster index count total own ns)
    (room : count ≠ total) :
    ns[sint.nat (peerSlot index count)]? = some (zero_val PublicNonce) := by
  have bounds := h.bounds
  exact h.vacant count (by omega) (by word)

-- Every nonlocal position in a full roster comes from one successful
-- registration. Positions before the local signer use count j+1.
theorem NonceRoster.full {index total : w64} {own : PublicNonce} {ns : List PublicNonce}
    (h : NonceRoster index total total own ns) (j : w64)
    (pos : 0 ≤ sint.Z j) (lt : sint.Z j < sint.Z total) (peer : j ≠ index) :
    ∃ i : w64, 1 ≤ sint.Z i ∧ sint.Z i < sint.Z total ∧ peerSlot index i = j ∧
      ∃ p, ns[sint.nat j]? = some p ∧ p ≠ own ∧
        ∀ k : w64, 1 ≤ sint.Z k → sint.Z k < sint.Z i →
          ns[sint.nat (peerSlot index k)]? ≠ some p := by
  have slot := h.slot
  let i := if sint.Z j < sint.Z index then j + W64 1 else j
  have range : 1 ≤ sint.Z i ∧ sint.Z i < sint.Z total := by
    unfold i
    split <;> word
  have location : peerSlot index i = j := by
    unfold peerSlot i
    split <;> split <;> word
  refine ⟨i,range.1,range.2,location,?_⟩
  have selected := h.accepted i range.1 range.2
  rw [location] at selected
  exact selected

-- wp_register constructs the pair directly from the two wire halves.
theorem NonceRoster.register_wire {index count total : w64} {own : PublicNonce}
    {ns : List PublicNonce} (h : NonceRoster index count total own ns)
    (room : count ≠ total) (xs ys : List w8)
    (hx : xs.length = 66) (hy : ys.length = 66) :
    let pair := PublicNonce.mk (array.mk 66 xs) (array.mk 66 ys)
    freshNonce index count own ns pair → NonceRoster index (count + W64 1) total own
      (ns.set (sint.Z (peerSlot index count)).toNat pair) := by
  intro pair fresh
  exact h.register room pair ⟨by simp [pair,hx],by simp [pair,hy]⟩ fresh

-- The matched signer and the allocated slice length come from
-- newRound and ownSlice_len. No extra index assumption is needed.
theorem roster_from_session (c : Context) (ks : List (GoArray w8 66))
    (pk : GoArray w8 66) (matched : matchedSigner c ks pk)
    (k1 k2 : Nat) (finish : GoFunc) (own : PublicNonce)
    (out : NonceOutput k1 k2 own finish true) (ns : GoSlice)
    (len : ks.length = sint.nat ns.len) :
    NonceRoster c.index' (W64 1) ns.len own
      ((List.replicate ks.length (zero_val PublicNonce)).set (sint.Z c.index').toNat own) ∧
      finish ≠ func.nil := by
  obtain ⟨_,_,lo,slot,_⟩ := matched
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  rw [len]
  exact initial_roster _ _ _ (by word) k1 k2 finish out

-- Sign uses the original share slice. Registration never changes
-- its length or the position reserved for the local response.
theorem NonceRoster.sign_inputs {index count total : w64} {own : PublicNonce}
    {ns : List PublicNonce} (h : NonceRoster index count total own ns)
    (shares : List (GoArray w8 66)) (size : shares.length = ns.length) :
    (0 ≤ sint.Z index ∧ sint.Z index < shares.length) ∧
    (∀ p ∈ ns, p.First'.arr.length = 66 ∧ p.Second'.arr.length = 66) ∧
    ns[sint.nat index]? = some own := by
  have len := h.len
  have slot := h.slot
  exact ⟨by word,h.width,h.localPair⟩

end Perennial
