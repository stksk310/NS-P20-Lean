module

public import P20.Rectangle.Flat.Stamp113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

def ThreeCase113 := ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g →
  S.NoCross → ∀ z, S.Triple113 g z →
  (∀ y, S.Triple113 g y → z=y) →
  (∀ p i, S.Entry p i z → ∃ y∈g, y≠z ∧
    (∃ q j, (q=p ∨ q=S.F-p) ∧ S.Entry q j y) ∧
    ∀ q j, S.Entry q j y → q=p ∨ q=S.F-p) → False

def AfterTwo113 := ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g →
  S.NoCross → S.TwoInputs g → S.Remaining107 l g

theorem countEquiv113 : After108 ↔ ThreeCase113 ∧ AfterTwo113 := by
  constructor
  · intro x
    refine ⟨?_,fun S l g t vis nc _ => x S l g t vis nc⟩
    intro S l g t vis nc z e _ _
    exact (S.twoIff113 t nc).mp (x S l g t vis nc).two ⟨z,e⟩
  rintro ⟨u,w⟩ S l g t vis nc
  apply w S l g t vis nc
  apply (S.twoIff113 t nc).mpr
  rintro ⟨z,e⟩
  apply u S l g t vis nc z e (fun y h => S.only113 t nc e h)
  intro p i f
  obtain ⟨hz,q,j,o,n⟩ := e
  exact S.mono113 t nc hz f (by rw [S.sameColumn hz f o];exact n)

theorem complete113 (u : ThreeCase113) (w : AfterTwo113)
    (a : AlignedVisible107) (e : ExchangeCase) : P20.Goal :=
  final113 (countEquiv113.mpr ⟨u,w⟩) a e

end
end P20.NS
