module

public import P20.SingleCell.Final133

@[expose] public section

/-!
# E136F override for the module `Final123`

The P20 build (`E136F/checks/build_p20.py`) compiles this file under the module name `Final123`,
so every downstream `import Final123` (E123A `Single123`, and through it E128, E129T, E132C) gets
E88 global through the chain certificates of E133S (`Final133`: `residL`, `e88` with the statements
of E123A `Final123`). The E123A tree route (`E123A/proofs/Final123.lean`, 104 TB modules) stays in the
repository as a record and is not built.
-/
