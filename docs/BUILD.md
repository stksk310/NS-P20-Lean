# Build record

| | |
|---|---|
| Date | 22 December 2026 (UTC) |
| Command | `scripts/build.sh 4` |
| Lean | 4.19.0, commit 6caaee842e94, x86_64 Linux |
| Machine | 4 cores, 16 GB of memory |
| Duration | about 4 hours |
| Result | `Build completed successfully`, all 2,650 modules, no failures |

Output of `verification/Axioms.lean`:

```text
def P20.Goal : Prop :=
∀ (S : P20.NS), S.Five → S.NG → S.Bound 5 ∧ (¬S.AS → S.Bound 4)
def Textbook.Problem20 : Prop :=
∀ (S : Textbook.NumSemigroup),
  S.EmbDim 5 → S.NearlyGorenstein → ∀ (t : Nat), S.HasType t → t ≤ 5 ∧ (t = 5 → S.AlmostSymmetric)
P20.p20 : P20.Goal
P20.problem20 : Textbook.Problem20
P20.problem20' : Textbook.Problem20'
'P20.p20' depends on axioms: [propext, Classical.choice, Quot.sound]
'P20.problem20' depends on axioms: [propext, Classical.choice, Quot.sound]
'P20.problem20'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Textbook.goal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Textbook.Examples.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Before this, the original files in the research repository were compiled separately from an empty directory with a
different build script, also with success and with the same axioms. The SHA-256 values of the 2,648 modules in that record
agree with those in [`PROVENANCE.tsv`](../PROVENANCE.tsv).

After this build, one word in a comment of `P20/Statement/Textbook144.lean` and the version number in `lakefile.toml`
were changed. The modules affected by this (`Textbook144`, `Examples144`, `P20.Main`, `P20`) were built again with success, and the
output above is unchanged.

An independent check by other people, or with another proof checker, has not been recorded.
