module

public import P20.Rectangle.Complement.Cap112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem forkClosed112 {L G} (big : S.LargeAS L G)
    (E : S.Fork112 a b x y c p q k l e n R V T W r v t w) : False := by
  have := S.forkMid112 E
  subst q
  have vh := S.forkHeight112 big E
  have f := E.f
  have g := E.g
  have := f.eq
  have := E.sum
  have := g.wide
  have := f.wide
  have := E.tr
  have := E.colors
  have := S.pos112 E.toDouble112
  have hn := (S.endRange108 g.toRect108 g.dx).2
  have diag : e+n=l+1 := by
    by_cases sm : e+n=l+1
    · exact sm
    have no : ¬ S.Touch108 b x y 1 (n-1) := fun p0 =>
      g.dx.2 (n-1) (by omega) (by simpa [Touch108,Int.add_comm] using p0)
    have hp : S.P (mult x (k-1)+mult y (e-1)-a) := by
      apply Classical.byContradiction
      intro u0
      exact no ((S.threshold108 E.asym f E.fl (by omega) (by omega) (by omega)
        (by omega)).mpr (.inr (.inr ⟨by omega,by omega,.inr (.inr u0)⟩)))
    obtain ⟨_,_,_,_,h,high,top⟩ := S.eta108 E.asym f g hp
    have := S.stairUnique108 f E.high high (by omega) f.wide f.tall
    have := S.stairUnique108 g E.top top hn g.wide g.tall
    omega
  obtain ⟨j,pa,jl,_⟩ := S.axis112 E
  rw [←vh] at pa
  have high := E.high
  simp only [Point108,nextMult,zeroMult] at high
  by_cases le : e≤j+1
  · have low := f.low
    have dx := S.diffMult f.hi.1 (show 1≤k by omega)
    have ds := S.diffMult f.hj.1 le
    have da := S.diffMult f.ha.1 (show r+1≤R by omega)
    simp only [Point108,nextMult,zeroMult] at low dx ds da
    exact E.hp.1.1.1 (S.via (S.add (S.add dx ds) (S.add da (S.mult_mem f.hk.1 V))) (by omega))
  have dy := S.diffMult f.hj.1 (show j+1+n≤l by omega)
  have top := E.top
  have dc := S.usesDiff f.hk (show 0<w by omega)
  simp only [Point108,Uses,mult_split y (j+1),nextMult,zeroMult] at dy top dc
  exact S.rev111 E.sum (S.forkX112 E) (S.via (S.add (S.add dy dc)
    (S.add (S.add (S.mult_mem f.ha.1 r) f.ha.1) (S.mult_mem f.hx.1 t))) (by omega))

end P20.NS
