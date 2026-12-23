module

public import P20.Assembly.Core132
public import P20.ThreeInput.Last115
public import P20.Assembly.Final129

@[expose] public section

/-!
# E132C Final132: P20 from `nn` and `mn` only
-/
namespace P20.NS

theorem core132 (nn : NN129) (mn : MN129) : P20.Chk.Core123 :=
  coreOf132 lastCase115 nn mn

/-- **P20 from the two E99/E102-B obligations** (`Core123` is no longer needed). -/
theorem goal132 (nn : NN129) (mn : MN129) : P20.Goal :=
  goal129 (core132 nn mn) nn mn

end P20.NS
