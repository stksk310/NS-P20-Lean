module

public import P20.ThreeInput.Last115
public import P20.NonAS.Exchange.SymDisp119
public import P20.NonAS.Exchange.Final119

@[expose] public section

/-!
E121C: final connection with two remaining obligations.
LastCase114 is closed by `lastCase115` (E115) and ExchangeCase by `exchangeCase119` (E119X).
-/
namespace P20.NS

/-- P20.Goal from the two remaining obligations AfterTwo113 and AlignedVisible107. -/
theorem reduce121 (w : AfterTwo113) (a : AlignedVisible107) : P20.Goal :=
  reduce115 w a exchangeCase119

/-- the same connection through the E119X route (`reduce119`), as a cross-check. -/
theorem reduce121' (w : AfterTwo113) (a : AlignedVisible107) : P20.Goal :=
  reduce119 lastCase115 w a

end P20.NS
