(** Import the whole predicate a second time, with every arithmetic,
    list and logical argument already supplied by Lean. *)
From LeanImport Require Lean.
Lean Import "concrete.out".
Print Assumptions P521_Waystone_Refinement_concrete.
