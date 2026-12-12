import ScalarBytes

/-! The exact inputs to the expansion function, not an injectivity assumption
    about its outputs. Lengths must fit the profile's unsigned 64-bit fields. -/

namespace P521.Spec.Security

open Triple

def query (id : String) (size : Nat) (label : String) (parts : List Bytes) : Bytes :=
  derive ⟨id, fun msg _ => msg⟩ size label parts

theorem derive_eq (s : Profile) (w : Nat) (l : String) (xs : List Bytes) :
    derive s w l xs = s.expand (query s.id w l xs) w := rfl

private def frames : List Bytes → Bytes
  | [] => #[]
  | x :: xs => frame x ++ frames xs

private theorem fold_eq (ys : List Bytes) (acc : Bytes) :
    ys.foldl (fun a x => a ++ frame x) acc = acc ++ frames ys := by
  induction ys generalizing acc with
  | nil => simp [frames]
  | cons y ys ih => rw [List.foldl_cons, ih, frames, Array.append_assoc]

private theorem drop_frame {x y a b : Bytes} (hx : x.size < 2^64) (hy : y.size < 2^64)
    (h : frame x ++ a = frame y ++ b) : x = y ∧ a = b := by
  unfold frame at h
  rw [Array.append_assoc, Array.append_assoc] at h
  obtain ⟨hl, rest⟩ := Array.append_inj h (by simp [be])
  have len := congrArg num hl
  rw [num_be 8 _ hx, num_be 8 _ hy] at len
  exact Array.append_inj rest len

private theorem frames_inj {xs ys : List Bytes} (hx : ∀ x ∈ xs, x.size < 2^64)
    (hy : ∀ y ∈ ys, y.size < 2^64) (h : frames xs = frames ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := congrArg Array.size h; simp [frames, frame, be] at this <;> omega
  | cons x xs ih =>
    cases ys with
    | nil => have := congrArg Array.size h; simp [frames, frame, be] at this
    | cons y ys =>
      obtain ⟨rfl, rest⟩ := drop_frame (hx x (by simp)) (hy y (by simp)) h
      rw [ih (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) rest]

variable {id l r : String} {w v : Nat} {xs ys : List Bytes}

private theorem parse_header (hl : (text l).size < 2^64) (hr : (text r).size < 2^64)
    (hw : w < 2^64) (hv : v < 2^64) (h : query id w l xs = query id v r ys) :
    l = r ∧ w = v ∧ frames xs = frames ys := by
  unfold query derive at h
  dsimp only at h
  rw [fold_eq, fold_eq] at h
  simp only [Array.append_assoc] at h
  have rest := (Array.append_inj (Array.append_inj h rfl).2 rfl).2
  obtain ⟨label, tail⟩ := drop_frame hl hr rest
  obtain ⟨width, parts⟩ := Array.append_inj tail (by simp [be])
  have len := congrArg num width
  rw [num_be 8 _ hw, num_be 8 _ hv] at len
  have eq : l.toUTF8 = r.toUTF8 := ByteArray.ext label
  have same : l = r := by cases l; cases r; cases eq; rfl
  exact ⟨same, len, parts⟩

-- Even before parsing any payload, a different label or output length
-- means a different oracle input (SHAKE is prefix-consistent).
theorem domain_inj (hl : (text l).size < 2^64) (hr : (text r).size < 2^64)
    (hw : w < 2^64) (hv : v < 2^64) (h : query id w l xs = query id v r ys) :
    l = r ∧ w = v := by
  obtain ⟨label, width, _⟩ := parse_header hl hr hw hv h
  exact ⟨label, width⟩

theorem query_inj (hl : (text l).size < 2^64) (hr : (text r).size < 2^64)
    (hw : w < 2^64) (hv : v < 2^64) (hx : ∀ x ∈ xs, x.size < 2^64)
    (hy : ∀ y ∈ ys, y.size < 2^64) (h : query id w l xs = query id v r ys) :
    l = r ∧ w = v ∧ xs = ys := by
  obtain ⟨label, width, parts⟩ := parse_header hl hr hw hv h
  exact ⟨label, width, frames_inj hx hy parts⟩

end P521.Spec.Security
