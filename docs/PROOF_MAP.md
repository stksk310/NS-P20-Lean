# Map of the proof

`P20.Goal` splits into the almost symmetric case (type at most 5) and the remaining case (type at most 4).
Write `F` for the Frobenius number and `P` for the other pseudo-Frobenius numbers.

In the almost symmetric case the sets `{p, F−p}` with `p` in `P` are called *colours*. The colour of the midpoint `F/2`, if it
occurs, has one element. A colour occurs in *column* `x` if, for some member `p` of the colour and some minimal
generator `i`, every factorization of `p + i` uses only the generator `x`. The proof of this case is by contradiction and assumes
type at least six. The remaining case is separate and does not use this assumption.

| Folder | Content | Main declarations |
|---|---|---|
| `P20/Basic.lean` | semigroups, pseudo-Frobenius numbers, `P20.Goal` | `reduction` |
| `Statement` | textbook statement, equivalence, examples | `goal_iff`, `sharp` |
| `Midpoint` | an isolated midpoint forces type four | `isolatedType` |
| `Counting` | reflection counts for five generators | `unitType` |
| `Reduction` | reduction of both cases | `sufficient106` (both cases), `ng106` (not almost symmetric) |
| `MissingColour` | missing entries, relations on a pentagon | `centerCap107` |
| `Rectangle` | two colours do not cross | `crossFree113` |
| `ThreeInput` | no column with three entries | `lastCase115` |
| `Owned` | the counting identity; every colour owns a column | `identity117`, `owned120` |
| `SingleCell`, `TwoColour` | each non-midpoint colour occurs in at least two columns | `twiceOfCore128` |
| `Checker` | certificate checker and its soundness | `checkTrace_sound` |
| `Fast` | faster versions of the certificate checkers; if they accept, the original checkers accept | `singleK_sound`, `pairK_sound`, `partK_sound`, `midsK_sound`, `covM_fast` |
| `LastCases` | colours with few entries, without and with a midpoint | `nn129`, `mn129` |
| `NonAS/Aligned` | not almost symmetric, common label | `alignedVisible116N` |
| `NonAS/Exchange` | not almost symmetric, no common label | `exchangeCase119` |
| `Assembly`, `Main.lean` | final assembly | `goal132`, `p20`, `problem20` |

Generated certificates:

| Folder in `P20/Certificates` | Modules | Used by |
|---|---|---|
| `SingleCell` | 104 | `SingleCell` |
| `TwoColour`, `TwoColourMid` | 231, 106 | `TwoColour` |
| `Tables`, `MidTables` | 648, 24 | `LastCases` (one colour) |
| `Pairs`, `MidPairs` | 561, 419 | `LastCases` (two colours) |
| `Roots`, `Cover` | 58, 24 | `LastCases` (the lists of cases are complete) |
| `Index` | 11 | indices that collect the above |
