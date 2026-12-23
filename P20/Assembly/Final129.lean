module

public import P20.Assembly.Goal129
public import P20.TwoColour.MidTwo128

@[expose] public section

/-!
# E129T Final129: P20 from the E102-B entry, nn and mn

`twice` is `twiceOfCore128` (E128 E89 + E123A E88/§4 combinatorics) applied to `Core123`.
The remaining obligations of `P20.Goal` are exactly `Core123`, `NN129`, `MN129`
(the latter two have the statements of E201C `NN201`, `MN201`; all three are E99/E102-B).
-/
namespace P20.NS

theorem twice129 (core : P20.Chk.Core123) : Twice129 := P20.Chk.twiceOfCore128 core

/-- **P20 from the three E102-B obligations.** -/
theorem goal129 (core : P20.Chk.Core123) (nn : NN129) (mn : MN129) : P20.Goal :=
  goalOf129 (twice129 core) nn mn

end P20.NS
