module

public import P20.Assembly.Final121
public import P20.NonAS.Aligned.Chain116N

@[expose] public section

/-!
# E126N: one-argument final connection

`AlignedVisible107` is now proved (`alignedVisible116N`, E116N) and `ExchangeCase` / `LastCase114`
are closed (E119X / E115, joined in E121C `reduce121`). The only remaining obligation is
`AfterTwo113`.
-/

namespace P20.NS

/-- **P20 from `AfterTwo113` alone.** -/
theorem reduce126N (w : AfterTwo113) : P20.Goal := reduce121 w alignedVisible116N

end P20.NS
