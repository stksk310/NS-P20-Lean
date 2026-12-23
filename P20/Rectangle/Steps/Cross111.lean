module

public import P20.Rectangle.Steps.Common111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem cant111 (asym : S.AS) (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (sum : p+q=S.F) (pc : S.Uses (p+a) c)
    (center : S.P (mult x (d-1)+mult y (e-1)-a))
    (w : q+c=mult x (d-1)+mult y (e-1)) : False := by
  have := f.eq
  have := (S.eta108 asym f g center).1
  exact f.xa.1.1 (S.via pc (by omega))

theorem crossFlat111 (asym : S.AS) (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (fl : S.Flat108 a x y d e) (gl : S.Flat108 b y x n m)
    (sum : p+q=S.F) (pc : S.Uses (p+b) c) (pa : S.Uses (p+a) c)
    (nb : ¬ S.Uses (p+b) a) (na : ¬ S.Uses (p+a) b)
    (w : q+c=mult x I+mult y J) (hi : 0<I) (hj : 0<J) : False := by
  have wr : q+c=mult y J+mult x I := by omega
  have u : ¬ S.Touch108 a x y I J := fun h => S.rev111 sum pa (S.via h (by omega))
  have z0 : ¬ S.Touch108 b y x J I := fun h => S.rev111 sum pc (S.via h (by omega))
  rw [S.flatIff108 f fl hi hj] at u
  rw [S.flatIff108 g gl hj hi] at z0
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have hn := (S.endRange108 g.toRect108 g.dx).2
  have hm := (S.endRange108 (S.flipAxis108 g.toRect108) g.ey).2
  have jy := S.tooFar111 f sum nb w (by omega)
  have ix := S.tooFar111 g sum na wr (by omega)
  have g0 : ¬ S.Touch108 b x y (m-1) (n-1) := fun w0 => gl (S.swapTouch108 w0)
  rw [S.threshold108 asym f fl (by omega) (by omega) (by omega) (by omega)] at g0
  have f0 : ¬ S.Touch108 a y x (e-1) (d-1) := fun w0 => fl (S.swapTouch108 w0)
  rw [S.threshold108 asym g gl (by omega) (by omega) (by omega) (by omega)] at f0
  have h0 : m-1+d=k+1 ∧ n-1+e=l+1 ∧ S.P (mult x (d-1)+mult y (e-1)-a) := by
    apply Classical.byContradiction
    intro h
    exact g0 (.inr (.inr ⟨by omega,by omega,by
      by_cases r0 : m-1+d=k+1
      · by_cases r1 : n-1+e=l+1
        · exact .inr (.inr (fun w0 => h ⟨r0,r1,w0⟩))
        exact .inr (.inl r1)
      exact .inl r0⟩))
  rcases S.diagonal108 f.toRect108 f.dx g.dx with heq|heq
  · have g1 : S.P (mult y (n-1)+mult x (m-1)-b) := by
      apply Classical.byContradiction
      intro no
      exact f0 (.inr (.inr ⟨by omega,by omega,.inr (.inr no)⟩))
    apply S.cant111 asym g f sum pc g1
    rwa [←show J=n-1 by omega,←show I=m-1 by omega]
  apply S.cant111 asym f g sum pa h0.2.2
  rwa [←show I=d-1 by omega,←show J=e-1 by omega]

end P20.NS
