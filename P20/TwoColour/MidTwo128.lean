module

public import P20.TwoColour.Reduce139

@[expose] public section

/-!
# E145B override for the module `MidTwo128` (shortenings S5 and S13)

Compiled under the module name `MidTwo128`, so E129T `Final129`'s `import MidTwo128` gets the E89
part from E139 (`secondLow139`, `secondMid139`, `twiceOfCore139`, same statements as E128's): only
pairs with a common empty column are certified, the midpoint certificates are E134's.
-/
namespace P20.Chk
open P20 P20.NS

theorem secondMid128 : SecondMid123 := secondMid139
theorem secondLow128 : SecondLow123 := secondLow139

theorem twiceOfCore128 (core : Core123) :
    ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g → S.NoCross → S.TwoInputs g →
      ∀ p ∈ l, S.Low p → 2 ≤ S.seen g p :=
  twiceOfCore139 core

end P20.Chk
