# Provenance

The 2,648 modules reachable from `P20.Main`, together with `P20.Statement.Examples144`, come from a private research
repository. The public package adds the entry point `P20.lean`. Import paths were updated to match the new
directory layout, and one phrase was changed in a comment in each of `P20/Assembly/Core132.lean` and
`P20/Statement/Textbook144.lean`. Nothing else in these files was changed.

[`PROVENANCE.tsv`](../PROVENANCE.tsv) records the original names, the source files or generation scripts, and
the SHA-256 values of the original files for the 2,649 modules under `P20/`. To verify the distributed files,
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

The 2,186 modules in `P20/Certificates` were written by programs, not by hand; the programs and their data are in
`generation`. ChatGPT was also used to develop mathematical arguments and to search for certificates, including the
E88 and E89 data and the classification used in `Owned`.
