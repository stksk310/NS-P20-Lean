module

public import P20.NonAS.Aligned.DModel116N

@[expose] public section

/-!
# E116N: the η=F hypotheses, restricted to genuine counterexample configurations

`FHypNG116N` asks for coprimality and no wrap-around only for a five-generated nearly
Gorenstein semigroup of type at least five in the visible aligned η=F case.
It is implied by `FHyp116N` and still suffices for `AlignedVisible107`.
-/

namespace P20.NS
open P20.Knap116N

/-- The η=F residual hypotheses, only for genuine counterexample configurations. -/
def FHypNG116N : Prop := ∀ T : NS, T.Five → T.NG → ¬ T.Bound 4 → ∀ c k g η θ n m : Int,
  T.AlignedNG c k g η θ n m → η = T.F →
  (∀ p, T.ExternalNG g p → ¬ (T.Missing p ∧ T.Missing (η-p))) →
  Nat.gcd c.natAbs (c-k).natAbs = 1 ∧ ∀ L : Nat, g + c = (L:Int)*k → NoWrap T c k L

theorem fHypNG116N (H : FHyp116N) : FHypNG116N :=
  fun T five _ _ c k g η θ n m t h _ => H T five c k g η θ n m t h

/-- The restricted hypotheses already give `AlignedVisible107`. -/
theorem alignedVisibleOfHypNG (H : FHypNG116N) : AlignedVisible107 := by
  intro T five ng c k g η θ n m t v
  apply Classical.byContradiction
  intro b
  apply b
  apply T.orbitBound
  rcases t.order with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  · obtain ⟨cop, nw⟩ := H T five ng b c k g η θ n m t h v
    obtain ⟨L, D, eL⟩ := fSet t h cop
    obtain ⟨x, y, z, hx, hy, hz, xc, xk, yc, yk, zc, zk, xy, xz, yz, cover⟩ :=
      residual3 five t.right t.left (by have := t.lt; omega)
    exact T.envelopeOrbit t (D.labels (nw L eL) hx hy hz xc xk yc yk zc zk xy xz yz cover)
  · exact gOrbit116N five t h
end P20.NS
