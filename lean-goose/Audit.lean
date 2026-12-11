import Correction
import Lean

open Lean Elab Command in
run_cmd do
  for name in [``P521.add_eq, ``P521.sub_eq, ``P521.mac_bound,
      ``P521.high_word, ``P521.high_top, ``P521.correction_bound,
      ``P521.inverse_of_fermat, ``P521.field_product, ``P521.field_square, ``Perennial.wp_chooseWord, ``Perennial.wp_correction] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => ![``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
