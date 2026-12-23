module

public import P20.Rectangle.Stairs.Peel110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}
variable {R V T W r s H t B D Z U : Nat}

theorem axisCut110 (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k l k T W)
    (p0 : Point108 a x y d 1 r v c) (pv : W<v)
    (q0 : Point108 b x y 1 l t H c)
    (p1 : Point108 b x y I J s h c)
    (ix : I≤k) (jy : J≤l) (wh : W<h) (hh : h<H)
    (hc : S.Single (mult c H) c) : I<k ∧ J<l := by
  have nd := f.nd
  simp at nd
  have base := g.low
  have fr := S.flipRow108 f.toRect108
  obtain ⟨hi,hj,_⟩ := S.touch110 fr p1 ix jy
  have low := pointRev108 base
  have lim : s≤T := by
    apply Nat.le_of_not_gt
    intro gt
    have dx := (S.endRange108 f.toRect108 f.dx).2
    have g1 := S.diffMult f.hi.1 dx
    have g2 := S.diffMult f.hk.1 (Nat.le_of_lt pv)
    have g3 := S.diffMult f.hx.1 (show T+1≤s by omega)
    have eq := f.eq
    have xx := S.diffMult f.hi.1 ix
    have yy := S.diffMult f.hj.1 jy
    unfold Point108 at p0 low p1
    simp only [nextMult,zeroMult] at p0 low p1
    rw [nextMult] at g3
    exact S.gap (S.via (S.add (S.add (S.add xx yy) (S.mult_mem f.hk.1 h)) (S.add (S.add g1 g2)
      (S.add g3 (S.mult_mem f.ha.1 r)))) (by omega))
  constructor
  · by_cases z0 : I=k
    · subst I
      have := S.peel110 fr low p1 (by omega) hj wh (S.belowSingle
        (S.diffMult f.hk.1 (Nat.le_of_lt hh)) hc)
      omega
    omega
  by_cases z0 : J=l
  · subst J
    have sb := (S.tipAxes108 g (by
      have tip := S.endTip108 (S.flipAxis108 g.toRect108) g.ey
      exact ⟨S.swapTouch108 tip.1,fun m n h1 h2 h3 => by
        have := tip.2 n m h2 h1 (S.swapTouch108 h3);omega⟩)
      (by have := f.ll;omega) (by omega) base).1
    have x0 := S.diffMult f.hi.1 hi
    have c0 := S.usesDiff f.hk hh
    unfold Uses at c0
    unfold Point108 at q0 p1
    rw [nextMult b] at q0 p1
    have := sb c f.hk (S.via (S.add (S.add x0 c0)
      (S.add (S.mult_mem f.hx.1 t) (S.diffMult f.hx.1 lim))) (by omega))
    omega
  omega

end P20.NS
