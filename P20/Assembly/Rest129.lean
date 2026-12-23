module

public import P20.Owned.Own120

@[expose] public section

/-!
# E129T Rest129: AfterTwo113 from its three remaining parts

`AfterTwo113` (E113) is equivalent to `AfterTwo117` (E117A); `own` is `owned120` (E120A).
What remains are `twice`, `nn`, `mn`, stated here exactly as E201C's `Twice201`, `NN201`, `MN201`.
-/
namespace P20.NS

def Twice129 : Prop :=
  ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g → S.NoCross → S.TwoInputs g →
    ∀ p ∈ l, S.Low p → 2 ≤ S.seen g p

def NN129 : Prop :=
  ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g → S.NoCross → S.TwoInputs g →
    ∀ p ∈ l, ∀ q ∈ l, S.NNEnd l g p → S.NNEnd l g q → p = q

def MN129 : Prop :=
  ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g → S.NoCross → S.TwoInputs g →
    l.length = 5 → num g (S.mark l) = 1 → num g S.CenterAt = 2 → S.edge l →
    ∀ p ∈ l, S.Low p → ¬ S.Thin l g p

/-- `AfterTwo113` from `twice`, `nn`, `mn` (own is `owned120`). -/
theorem afterTwoOf129 (tw : Twice129) (nn : NN129) (mn : MN129) : AfterTwo113 :=
  afterTwoIff117.mp (afterTwo120 fun S l g t v nc two =>
    ⟨tw S l g t v nc two, nn S l g t v nc two, mn S l g t v nc two⟩)

end P20.NS
