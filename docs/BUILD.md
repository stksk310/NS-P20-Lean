# Build record

| | |
|---|---|
| Date | 23 December 2026 (UTC) |
| Command | `scripts/build.sh 4`, from an empty `.lake` directory |
| Lean | 4.37.1, commit 6be762c4573d, x86_64 Linux |
| Machine | 4 cores, 16 GB of memory |
| Duration | about 48 minutes |
| Result | `Build completed successfully`, all 2,660 modules of `P20`, `Challenge` and `Solution`, no failures |

Output of `verification/Axioms.lean`, shortened:

```text
Textbook.type_le_five : ∀ (S : Textbook.NumSemigroup),
  S.EmbDim 5 → S.NearlyGorenstein → ∀ (t : Nat), S.HasType t → t ≤ 5 ∧ (t = 5 → S.AlmostSymmetric)
'Textbook.type_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'P20.p20' depends on axioms: [propext, Classical.choice, Quot.sound]
'P20.problem20' depends on axioms: [propext, Classical.choice, Quot.sound]
'P20.problem20'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Textbook.goal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Textbook.Examples.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Independent kernel

`con-ron`, the independent kernel shipped with Lean 4.37.1, read the exported proof of `Textbook.type_le_five` (804 MB, written
by `leanexport`) and compared its statement with `Challenge.lean`. It accepted all 71,492 declarations in 16 minutes with
two workers.

`lake comparator` of Lean 4.37.1, run on the exported files and without its sandbox, also accepted the solution: the statements
agree, only the three axioms are used, and Lean's kernel checked the exported proof again. This took 1 hour and 11 minutes.

These runs were made by the project itself. A build by other people has not been recorded.

## Version 1.0.0

Version 1.0.0 was built in full with Lean 4.19.0 on 22 December 2026 (2,650 modules, about 4 hours on the same kind of machine).
Its build record is part of that version, [10.5281/zenodo.25547083](https://doi.org/10.5281/zenodo.25547083).
