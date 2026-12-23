module

public import P20.Rectangle.Complement.Common112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem balance112 (D : S.Duo112 a b x y c p q k l d l l m R V T W)
    (dk : d<k) (mk : m<k) (pc : S.Uses (p+c) b) : d+m=k+1 := by
  have f := D.f
  have g := D.g
  have := f.wide
  have := f.tall
  have := g.tall
  have edge : S.Touch108 b x y m 1 := by simpa [Touch108] using g.ey.1
  rw [S.threshold108 D.asym f D.fl (by omega) (by omega) (by omega) (by omega)] at edge
  by_cases ok : d+m=k+1
  · exact ok
  have no : ¬ S.Touch108 b x y (m-1) (l-1) := fun u => D.gl (S.swapTouch108 u)
  rw [S.threshold108 D.asym f D.fl (by omega) (by omega) (by omega) (by omega)] at no
  have hp : S.P (mult x (d-1)+mult y (l-1)-a) := by
    apply Classical.byContradiction
    intro u0
    exact no (.inr (.inr ⟨by omega,by omega,.inr (.inr u0)⟩))
  obtain ⟨_,_,_,_,v,high,top⟩ := S.eta108 D.asym f g hp
  have l2 : l=2 := by
    by_cases sm : l=2
    · exact sm
    exact (no (.inr (.inr ⟨by omega,by omega,.inr (.inl (by omega))⟩))).elim
  obtain ⟨i,j,h,eq,hh,pure⟩ := S.cleanBlock112 f.toFrame D.hp.1.1 D.sp.1.1
    D.sp.1.2.1 D.sp.2.1
  have := S.commonHeight112 D high top pc eq pure
  rw [show j=0 by omega,zeroMult,show h=v by omega] at eq
  have dx := S.diffMult f.hi.1 (show i+1≤k by omega)
  have := f.eq
  simp only [Point108,nextMult,zeroMult] at top dx
  exact (D.sp.2.2.2.2 (S.via dx (by omega))).elim

end P20.NS
