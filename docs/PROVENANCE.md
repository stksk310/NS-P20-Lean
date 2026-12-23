# Provenance

The 2,648 modules reachable from `P20.Main`, together with `P20.Statement.Examples144`, come from a private research
repository. The public package adds the entry point `P20.lean`. Import paths were updated to match the new
directory layout, and one phrase was changed in a comment in each of `P20/Assembly/Core132.lean` and
`P20/Statement/Textbook144.lean`. Nothing else in these files was changed for version 1.0.0.

For version 1.1.0 every file received a `module` header, `public import` lines and an `@[expose] public section`, and 44
of the non-generated modules were adapted to Lean 4.37.1 in about 90 lines: renamed lemmas of the standard library, `simp`
calls without effect, and limits for instance search. No statement of a definition or theorem was changed.

Version 1.1.0 also adds the ten modules in `P20/Fast`. They contain faster versions of the certificate checkers and proofs that
the original checkers accept whatever the faster ones accept. In 1,989 of the 2,186 modules in `P20/Certificates` the proofs of the
certificate checks go through them; the certificate data and the statements are the same as before. The port and these modules
were made with Claude (Anthropic).

[`PROVENANCE.tsv`](../PROVENANCE.tsv) records the original names, the source files or generation scripts, and
the SHA-256 values of the original files, before these changes, for the 2,649 modules under `P20/` that come from version 1.0.0. To verify the distributed files,
use [`SHA256SUMS`](../SHA256SUMS).

The research was organised in numbered runs (E103, E104, …). Names of modules and declarations, and comments,
still carry these numbers.

## Who wrote what

All work was directed by Keisuke Sato. The table names the AI tools used to develop the 463 non-generated Lean modules
under `P20/`, according to the project records.

| Runs | Folders | Written with |
|---|---|---|
| E103–E113 | `Basic`, `Midpoint`, `Counting`, `Reduction`, `MissingColour`, `Rectangle` | ChatGPT Codex (OpenAI) |
| E124P, E125H, E201C, E202N | `Checker`; in `SingleCell`: `Base124`, `Ext124`, `Close124`, `Paired124`, `Base125`, `Schema125`, `FormA125`, `FormBB125`; `Assembly/Final201` | Google Antigravity |
| other runs | the remaining non-generated modules under `P20/` | Claude (Anthropic) |

`P20/Fast` was written with Claude (Anthropic) and is not counted in the 463 modules. The 2,186 modules in `P20/Certificates` were written by programs, not by hand; the programs and their data are in
`generation`. ChatGPT was also used to develop mathematical arguments and to search for certificates, including the
E88 and E89 data and the classification used in `Owned`.
