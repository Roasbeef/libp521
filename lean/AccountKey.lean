import AccountPath

namespace P521.Spec.HD

-- Neuter and normal derivation both call the same public-key
-- helper. Its bytes depend on the scalar alone. The child index
-- enters the transcript only after this point has been encoded.
theorem account_key (account : Wire) (key : Bytes) (i : Nat) (low : i < 2^31)
    (valid : ready account)
    (input : Triple.privateInput account.1 i "hd/normal" key) :
    (key,account.2) = neuter (num account.1,account.2) := by
  obtain ⟨_,_,_,⟨small,nz⟩,finite⟩ := valid
  rw [Triple.privateInput,ite_eq_right (Nat.not_le_of_lt low)] at input
  have enc := compressed_agreement _ small nz
  rw [Triple.compressedBytes,ite_eq_right finite,← input.2.2] at enc
  exact Prod.ext (Option.some.inj enc) rfl

-- Use the bytes passed across the account boundary. The two
-- traces start from separate private and public encodings.
theorem watch_account (seed : Bytes) (root account : Wire) (key : Bytes)
    (path branch : List Nat) (priv pub : Option Wire) (bound : ∀ i ∈ path, i < 2^32)
    (normal : ∀ i ∈ branch, i < 2^31)
    (start : Triple.masterTrace shake seed (some root))
    (steps : walk (privateStep shake) root path (some account))
    (input : ∀ i, i < 2^31 → Triple.privateInput account.1 i "hd/normal" key)
    (secret : walk (privateStep shake) account branch priv)
    (watch : walk (publicStep shake) (key,account.2) branch pub) :
    pub = priv.map (fun node => neuter (num node.1,node.2)) ∧
    pub = ((master shake seed).bind fun node =>
      (Spec.walk (privateChild shake) node (path ++ branch)).toOption).map neuter := by
  have valid := account_ready _ _ _ _ start steps
  rw [account_key account key 0 (by decide) valid (input 0 (by decide))] at watch
  exact account_branches _ _ _ _ _ _ _ bound normal start steps secret watch

end P521.Spec.HD

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.HD.account_key, ``P521.Spec.HD.watch_account] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
