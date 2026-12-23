module

public import P20.Rectangle.Steps.End111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem stepClosed111 (asym : S.AS)
    (t : S.Step111 a b x y c k l e j R V T W v)
    (hk : 2<k) (hj : 1<j) (he : 2<e) : False := by
  obtain ⟨cap,or0,hp⟩ := S.last111 asym t hk hj
  have := show j=2 by omega
  subst j
  let p := mult y e+mult c (W+1)-a
  have hq : S.PF (S.F-p) := by
    apply asym
    · exact fun u0 => S.left111 t (n:=e) (z:=W+1) (by omega) (by omega)
        (S.via u0 (by unfold p;omega))
    intro w
    exact hp.1 (S.via w (by unfold p;omega))
  exact S.end111 (p:=p) (q:=S.F-p) ⟨t,he,cap,hp,hq,by omega,by unfold p;omega⟩

theorem flatOther111 (g : S.Stair108 b a y x c l k n m T W)
    (h : S.Cover108 b x y k l [(k,1),(1,j+1),(2,j)])
    (n0 : n=j+1) (z0 : k=2 ∨ j=1) :
    m=2 ∧ S.Flat108 b y x n m := by
  have := g.wide
  have := g.tall
  have := (S.endRange108 g.toRect108 g.dx).2
  have := (S.endRange108 (S.flipAxis108 g.toRect108) g.ey).2
  have m0 : m=2 := by
    by_cases q0 : 2<m
    · have w : S.Touch108 b x y 2 1 := by
        rw [h 2 1 (by omega) (by omega) (by omega) (by omega)]
        simp;omega
      exact (g.ey.2 2 q0 (by simpa [Touch108] using w)).elim
    omega
  refine ⟨m0,?_⟩
  intro u0
  have := (h _ _ (by omega) (by omega) (by omega) (by omega)).mp (S.swapTouch108 u0)
  simp at this
  omega

theorem height111 (asym : S.AS) (f : S.Stair108 a b x y c k l k e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (flat : S.Flat108 a x y k e)
    (cov : S.Cover108 b x y k l [(k,1),(1,j+1),(2,j)])
    (nj : n=j+1) (jy : j+e=l+1)
    (high : Point108 a x y k 1 0 v c) (top : Point108 b y x n 1 0 v c)
    (he : 2<e) : m=2 ∧ S.Flat108 b y x n m := by
  have := f.wide
  have := g.wide
  by_cases z0 : k=2 ∨ j=1
  · exact S.flatOther111 g cov nj z0
  have u0 : S.Touch108 b x y m 1 := by simpa [Touch108] using g.ey.1
  have hm := (S.endRange108 (S.flipAxis108 g.toRect108) g.ey).2
  have := (cov m 1 (Nat.le_of_lt g.tall) (by omega) hm (by omega)).mp u0
  simp at this
  have := show m=k by omega
  subst m n
  exact (S.stepClosed111 asym (v:=v) (j:=j) ⟨f,g,flat,cov,jy,high,top⟩
    (by omega) (by omega) he).elim

end P20.NS
