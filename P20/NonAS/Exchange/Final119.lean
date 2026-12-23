module

public import P20.NonAS.Exchange.SymDisp119
public import P20.NonAS.Exchange.Herzog119
public import P20.ThreeInput.One114

@[expose] public section

namespace P20.NS

/-- Final connection: `ExchangeCase` is now a theorem (`exchangeCase119`), so only
`LastCase114`, `AfterTwo113` and `AlignedVisible107` remain as hypotheses. -/
theorem reduce119 (u : LastCase114) (w : AfterTwo113)
    (a : AlignedVisible107) : P20.Goal :=
  reduce114 u w a exchangeCase119
end P20.NS
