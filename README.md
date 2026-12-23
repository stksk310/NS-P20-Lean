# NS-P20-Lean

Lean 4 proof that a nearly Gorenstein numerical semigroup of embedding dimension five has type at most five.

> **Status: complete, version 1.1.0.** The theorem is proved without further hypotheses. Version 1.1.0 is the proof of
> version 1.0.0, ported from Lean 4.19.0 to Lean 4.37.1 and its module system, with faster certificate checkers; see
> [docs/BUILD.md](docs/BUILD.md).

## The theorem

Let `S` be a nearly Gorenstein numerical semigroup with exactly five minimal generators. Its type, the number of
its pseudo-Frobenius numbers, is at most five. If `S` is not almost symmetric, its type is at most four. Both bounds are sharp.

This answers a question of Moscariello and Strazzanti
([arXiv:2003.05391](https://arxiv.org/abs/2003.05391), Question 4.2), which is Problem 20 in the
collection of Moscariello and Sammartano ([arXiv:2406.00790](https://arxiv.org/abs/2406.00790)).

```lean
import P20

#check (P20.problem20 : Textbook.Problem20)

-- def Textbook.Problem20 : Prop := ∀ S : NumSemigroup, S.EmbDim 5 → S.NearlyGorenstein →
--   ∀ t, S.HasType t → t ≤ 5 ∧ (t = 5 → S.AlmostSymmetric)
```

`problem20` has no hypotheses beyond those of the problem. To check that it says what it should, read
[`P20/Statement/Textbook144.lean`](P20/Statement/Textbook144.lean) from `namespace Textbook` through
`Problem20'`, just before the section "Comparison". This part defines numerical semigroups, embedding
dimension, type, almost symmetric and nearly Gorenstein as in the literature, and uses only core Lean.
The file imports `P20.Basic` for the comparison proofs that follow.

| Declaration | Content |
|---|---|
| `P20.problem20` | the theorem, with the canonical-ideal definitions |
| `P20.problem20'` | the same, with the definitions by pseudo-Frobenius numbers and NG-vectors |
| `P20.p20` | the internal form `P20.Goal` |
| `Textbook.goal_iff` | equivalence of the internal and textbook formulations |
| `Textbook.Examples.sharp` | the bounds 5 and 4 cannot be lowered |

The examples behind `sharp` are ⟨15,19,20,24,32⟩, which is almost symmetric of type 5, and ⟨12,14,15,17,25⟩,
which is not almost symmetric and has type 4. Their generators and pseudo-Frobenius numbers are verified
in `A_atoms`, `A_pf`, `B_atoms` and `B_pf` in the same file.

The nearly Gorenstein property is the combinatorial one, `M(S) ⊆ K(S) + (S − K(S))`, where
`S − K(S) = {z ∈ ℤ | z + K(S) ⊆ S}`. Its equivalence with the trace definition for semigroup rings is not formalized here.

## Challenge and solution

[`Challenge.lean`](Challenge.lean) states the theorem and all definitions it needs in 80 lines, with core Lean only. This is
the file to read. Its `sorry` is deliberate: [`Solution.lean`](Solution.lean) proves the same statement from `P20.problem20`, and
`comparator.json` names the two for Lean's `lake comparator`, which checks that they agree. Metadata are in
[`formalization.yaml`](formalization.yaml).

## What is trusted

- Lean 4.37.1 and the standard library shipped with it. **Mathlib is not used**, and the proof has no external package dependencies.
- The three standard axioms `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry` outside `Challenge.lean`, no axioms of our own, and no `native_decide`: the finite checks are evaluated by the Lean kernel.

2,186 of the 2,660 modules, in `P20/Certificates`, were written by programs and contain finite
certificates. Those programs need not be trusted. The checkers that read the certificates are proved
sound in Lean, and so are the faster versions in `P20/Fast` that most certificate modules evaluate.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```bash
scripts/build.sh 3        # about 16 GB of memory; run it again to resume
```

The script needs Bash and a `sort` with the option `-V` (as on Linux). It was run with 4 parallel jobs on 16 GB. Plain
`lake build` also works, but it may build several of the largest modules at once, so it needs much more memory
on a machine with many cores. The build is long because of the certificates
(about 50 minutes on a machine with 4 cores and 16 GB, using `scripts/build.sh 4`). The 58 modules in
`P20/Certificates/Roots` need up to 4 GB each, and the script builds them one at a time.

Further checks (the last two need Python 3):

```bash
lake env lean verification/Axioms.lean    # final statements and their axioms
python3 scripts/check_sources.py          # import closure, forbidden constructs, checksums
python3 generation/regenerate.py          # rebuild all generated modules and compare
```

## Contents

| Path | Content |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statement, and the statement with its proof |
| `P20/Main.lean` | the final theorems |
| `P20/Statement` | the textbook statement and the examples |
| `P20/…` | the proof; see [docs/PROOF_MAP.md](docs/PROOF_MAP.md) |
| `P20/Certificates` | generated modules |
| `generation` | the certificate data and the programs that write `P20/Certificates` |
| `PROVENANCE.tsv`, [docs/PROVENANCE.md](docs/PROVENANCE.md) | origin of each module under `P20/` |

## Author

Keisuke Sato, Independent Researcher, Japan. ORCID [0009-0005-4230-0268](https://orcid.org/0009-0005-4230-0268)

The proofs, the Lean code and the certificate programs were produced with extensive use of AI systems:
ChatGPT (OpenAI), Claude (Anthropic) and Google Antigravity. The author selected the problem, set the
direction and the priorities, and directed and coordinated these systems. The author takes
responsibility for the contents of this release, but has not checked the proof in detail. No human expert has reviewed it yet. Details are in [docs/PROVENANCE.md](docs/PROVENANCE.md).

Version 1.0.0 is archived on Zenodo: [10.5281/zenodo.25547083](https://doi.org/10.5281/zenodo.25547083)
(all versions: [10.5281/zenodo.25547082](https://doi.org/10.5281/zenodo.25547082)). The archive is commit `d6e0b5a`;
the DOIs were added to this README and to CITATION.cff afterwards.

The present version 1.1.0 is not archived there yet.

To cite this software, see [CITATION.cff](CITATION.cff). License: [Apache-2.0](LICENSE).
