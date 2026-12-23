module

public import P20.Rectangle.Complement.Reduce112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem special112 (D : S.Double112 a b x y c k l d e l k R V T W) :
    d=2 ∧ e=2 ∧ ∃ v, Point108 a x y d 1 0 v c ∧ Point108 b y x l 1 0 v c := by
  have f := D.f
  have g := D.g
  have := f.wide
  have := f.tall
  have := g.wide
  have := g.tall
  have no : ¬ S.Touch108 b x y (k-1) (l-1) := fun u => D.gl (S.swapTouch108 u)
  rw [S.threshold108 D.asym f D.fl (by omega) (by omega) (by omega) (by omega)] at no
  have hp : S.P (mult x (d-1)+mult y (e-1)-a) := by
    apply Classical.byContradiction
    intro u0
    exact no (.inr (.inr ⟨by omega,by omega,.inr (.inr u0)⟩))
  have := S.eta108 D.asym f g hp
  refine ⟨?_,by omega,this.2.2.2.2⟩
  by_cases eq : d=2
  · exact eq
  exact (no (.inr (.inr ⟨by omega,by omega,.inl (by omega)⟩))).elim

theorem specialPoint112 (D : S.Double112 a b x y c k l 2 2 l k R V T W)
    (high : Point108 a x y 2 1 0 v c) (top : Point108 b y x l 1 0 v c)
    (pt : Point108 b x y I J s h c) (ik : I≤k) (jl : J≤l)
    (hs : 0<s) (pure : S.Single (mult c h) c) :
    I=k ∧ h=W := by
  have f := D.f
  have g := D.g
  have := g.tall
  have := S.colors112 D high top
  have fr := S.flipRow108 f.toRect108
  obtain ⟨hi,hj,ok⟩ := S.touch110 fr pt ik jl
  have cap := S.cut112 g high (by omega) (by omega) (pointRev108 pt) jl ik
  by_cases eq : I=k
  · have := S.bound112 g (pointRev108 pt) pure g.low jl ik cap hj (by omega)
    exact ⟨eq,by omega⟩
  have := (S.flatIff108 g D.gl hj hi).mp (S.swapTouch108 ok)
  have := S.bound112 g (pointRev108 pt) pure top jl ik cap (by omega) hi
  have : h=v := by omega
  subst h
  have h0 := S.usesDiff f.hx hs
  rw [show J=l by omega] at pt
  simp only [Point108,Uses,nextMult,zeroMult] at h0 pt top
  have := S.shortSingle f.xcrit (show I<k+1 by omega) b f.hx
    (S.via (S.add f.hi.1 h0) (by omega))
  have nd := f.nd
  simp at nd
  omega

end P20.NS
