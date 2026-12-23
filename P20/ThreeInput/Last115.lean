module

public import P20.ThreeInput.ColC115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical

/-! E115 final connection: LastCase114 is proved.  The three shapes of W left by
`finReduce115` are closed by `xclose115` (W = μx), `col115` (W = (α_a−2)a₁) and
`ncol115` (U(W) = {a₁,b₁}). -/

theorem lastCase115 : LastCase114 := by
  intro S l g t a b c x d A L4
  exact S.finReduce115 t L4 (fun _ _ _ Q sg => S.xclose115 t Q sg)
    (fun _ _ _ Q sg => S.col115 t Q sg) (fun _ _ _ Q bW => S.ncol115 t Q bW)

/-- The remaining obligations after E115: AfterTwo113 and the two non-AS cases. -/
theorem reduce115 (w : AfterTwo113) (a : AlignedVisible107) (e : ExchangeCase) :
    P20.Goal :=
  reduce114 lastCase115 w a e

end
end P20.NS
