module

public import P20.Rectangle.Complement.Corner112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem align112 (D : S.Duo112 a b x y c p q k l d e n m R V T W)
    (no : ¬ S.Uses (p+c) b) :
    d=k ∧ m=k ∧ (e+n=l+1 ∨ (e+n=l+2 ∧ k=2 ∧ n<e)) := by
  have f := D.f
  have g := D.g
  have := f.wide
  have := f.tall
  have := g.wide
  have := g.tall
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have hn := (S.endRange108 g.toRect108 g.dx).2
  have hm := (S.endRange108 (S.flipAxis108 g.toRect108) g.ey).2
  have diag := S.diagonal108 f.toRect108 f.dx g.dx
  have diag' := S.diagonal108 (S.flipAxis108 f.toRect108) f.ey g.ey
  have sum := D.sum
  have w0 := S.corner112 D no
  have ix := S.tooFar111 g (p:=q) (q:=p) (by omega) D.sq.1.1
    (I:=min e n-1) (J:=min d m-1) (by omega) (by omega)
  have edge : S.Touch108 b x y 1 n := by simpa [Touch108,Int.add_comm] using g.dx.1
  rw [S.threshold108 D.asym f D.fl (by omega) (by omega) (by omega) hn] at edge
  by_cases small : e+n≤l+1
  · omega
  have block : ¬ S.Touch108 b x y (m-1) (n-1) := fun u0 => D.gl (S.swapTouch108 u0)
  rw [S.threshold108 D.asym f D.fl (by omega) (by omega) (by omega) (by omega)] at block
  have h0 : m-1+d=k+1 := by
    by_cases t0 : m-1+d=k+1
    · exact t0
    exact (block (.inr (.inr ⟨by omega,by omega,.inl t0⟩))).elim
  have h1 : n-1+e=l+1 := by
    by_cases t0 : n-1+e=l+1
    · exact t0
    exact (block (.inr (.inr ⟨by omega,by omega,.inr (.inl t0)⟩))).elim
  have hp : S.P (mult x (d-1)+mult y (e-1)-a) := by
    apply Classical.byContradiction
    intro u0
    exact block (.inr (.inr ⟨by omega,by omega,.inr (.inr u0)⟩))
  by_cases le : e≤n
  · have w1 := S.cant111 D.asym f g (p:=q) (q:=p) (by omega) D.sq.1.2.1 hp
    rw [show min d m=d by omega,show min e n=e by omega] at w0
    exact (w1 w0).elim
  omega

end P20.NS
