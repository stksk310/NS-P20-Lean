module

public import P20.SingleCell.Q3_127
public import P20.SingleCell.Q2_127

@[expose] public section

/-! # Final127Q: E98-Q (selection S24) is impossible. -/

namespace P20.NS
variable {S : NS}

/-- **E98-Q**: the S24 table data cannot have both columns `a` and `j` full. -/
theorem noFormQ127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) (fa : S.FullAt a) (fj : S.FullAt j) : False := by
  by_cases h : F.E < F.A
  · exact q2_127 F h fj
  · exact q3_127 F (by omega) fa

end P20.NS
