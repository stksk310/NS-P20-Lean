module

public import P20.MissingColour.Sites

@[expose] public section

namespace P20.NS
variable (S : NS) {p : Int} {x : Ix5 → Int} {A B : Ix5 → Nat}

theorem siteUnique (t : S.Wheel x p) (hp : S.P p) (mid : S.Mid p)
    (r : WheelRows x p A B) (u : WPlus x p) (i j : Ix5)
    (a : S.StrictSite x A B i) (b : S.StrictSite x A B j) : i=j := by
  obtain ⟨f,g⟩ := S.siteExclude t hp mid r u i a
  obtain ⟨h,k⟩ := S.siteExclude t hp mid r u j b
  have pos := (by decide : ∀ i j : Ix5, i=j ∨ j=i+4 ∨ j=i+2 ∨ i=j+4 ∨ i=j+2) i j
  rcases pos with e|e|e|e|e
  · exact e
  · exact (f (e ▸ b)).elim
  · exact (g (e ▸ b)).elim
  · exact (h (e ▸ a)).elim
  · exact (k (e ▸ a)).elim

theorem cyclicFour (five : S.Five) (asym : S.AS) (hp : S.P p)
    (mid : S.Mid p) (c : S.CyclicMid p) : S.Bound 4 := by
  obtain ⟨x,t⟩ := S.wheelOfCycle c
  obtain ⟨A,B,r⟩ := S.wMixed t
  rcases S.wSigns t with u|u
  · exact S.plusFour five asym t mid r u (S.siteUnique t hp mid r u)
  · exact S.minusFour five asym t hp mid r u

theorem missingFour (five : S.Five) (asym : S.AS) (hp : S.P p)
    (u : S.Missing p) (v : S.Missing (S.F-p)) : S.Bound 4 := by
  obtain ⟨m,c⟩ := S.missingEquality five asym hp u v
  exact S.cyclicFour five asym hp m c

theorem directed107 : DirectedCase := by
  apply cyclicDirected
  intro T five asym p hp mid c l nd all
  have := T.cyclicFour five asym hp mid c l nd all
  omega

theorem visibleAS107 (v : VisibleCase) : P20.ASBranch := as106 directed107 v

theorem sufficientVisible (v : VisibleCase) (a : AlignedCase) (e : ExchangeCase) :
    P20.Goal := sufficient106 directed107 v a e
end P20.NS
