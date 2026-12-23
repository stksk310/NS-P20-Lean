module

public import P20.Rectangle.Complement.Block112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem colors112 (D : S.Double112 a b x y c k l d e n m R V T W)
    (high : Point108 a x y d 1 r v c) (top : Point108 b y x n 1 t w c) :
    V+W<v ∧ V+W<w := by
  have f := D.f
  have g := D.g
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have hn := (S.endRange108 g.toRect108 g.dx).2
  have hm := (S.endRange108 (S.flipAxis108 g.toRect108) g.ey).2
  have := S.orient108 f.toRect108 high f.low (pointRev108 g.low)
    (pointRev108 top) hd he f.wide f.tall hm hn g.tall g.wide
  have := S.stairOrder108 f high hd f.wide f.tall
  omega

theorem pureLow112 (f : S.Stair108 a b x y c k l d e R V) :
    S.Single (mult a R) a := by
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have tip := S.endTip108 (S.flipAxis108 f.toRect108) f.ey
  exact (S.tipAxes108 f (by
    exact ⟨S.swapTouch108 tip.1,fun i j hi hj h0 => by
      have := tip.2 j i hj hi (S.swapTouch108 h0);omega⟩)
    (by have := f.kl;omega) he f.low).1

theorem cut112 (f : S.Stair108 a b x y c k l d e R V)
    (top : Point108 b y x n 1 t w c) (ne : n≤e) (vw : V<w)
    (p0 : Point108 a x y I J s h c) (ik : I≤k) (jl : J≤l) : s≤R := by
  apply Nat.le_of_not_gt
  intro gt
  have eq := f.eq
  have low := f.low
  have ra := S.diffMult f.ha.1 (show R+1≤s by omega)
  have dy := S.diffMult f.hj.1 ne
  have dc := S.diffMult f.hk.1 (Nat.le_of_lt vw)
  simp only [Point108,nextMult,zeroMult] at ra p0 top low
  exact S.gap (S.via (S.add
    (S.add (S.diffMult f.hi.1 ik) (S.diffMult f.hj.1 jl))
    (S.add (S.add ra dy) (S.add dc
      (S.add (S.mult_mem f.hx.1 t) (S.mult_mem f.hk.1 h))))) (by omega))

theorem bound112 (f : S.Stair108 a b x y c k l d e R V)
    (p0 : Point108 a x y I J s h c) (pure : S.Single (mult c h) c)
    (u0 : Point108 a x y i j r v c) (ik : I≤k) (jl : J≤l) (sr : s≤R) (ii : i≤I) (jj : j≤J) :
    v≤h ∧ (v<h → r<s ∧ i<I ∧ j<J) := by
  have nd := f.nd
  simp at nd
  constructor
  · apply Nat.le_of_not_gt
    intro lt
    have cc := S.usesDiff f.hk lt
    unfold Uses at cc
    unfold Point108 at p0 u0
    rw [nextMult a] at p0 u0
    have := S.pureLow112 f c f.hk (S.via (S.add
      (S.add (S.diffMult f.hi.1 ii) (S.diffMult f.hj.1 jj))
      (S.add (S.add (S.diffMult f.ha.1 sr) (S.mult_mem f.ha.1 r)) cc)) (by omega))
    omega
  intro lt
  obtain ⟨rs,u⟩ := S.peel110 f.toRect108 u0 p0 ii jj lt pure
  have := S.touch110 f.toRect108 u (by omega) (by omega)
  omega

end P20.NS
