(** Import the wire encodings and the shared acceptance rule from the Lean export. *)
From LeanImport Require Lean.
Lean Import "wire.out".
Print Assumptions WaystoneWire_accepts.
Print Assumptions WaystoneDecision_accepts.
