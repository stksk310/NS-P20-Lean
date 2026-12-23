module

public import P20.Rectangle.Complement.Clean112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

structure Duo112 (a b x y c p q : Int) (k l d e n m R V T W : Nat) : Prop
    extends S.Double112 a b x y c k l d e n m R V T W where
  sum : p+q=S.F
  hp : S.Outer108 a b x y k l p
  hq : S.Outer108 a b x y k l q
  sp : S.Whole111 a b c p
  sq : S.Whole111 a b c q

theorem mirror112 (D : S.Duo112 a b x y c p q k l d e n m R V T W) :
    S.Duo112 a b x y c q p k l d e n m R V T W :=
  ⟨D.toDouble112,by have := D.sum;omega,D.hq,D.hp,D.sq,D.sp⟩

theorem corner112 (D : S.Duo112 a b x y c p q k l d e n m R V T W)
    (no : ¬ S.Uses (p+c) b) :
    p+c=mult x (min d m-1)+mult y (min e n-1) := by
  have f := D.f
  have sum := D.sum
  have hp := D.hp.1.1
  obtain ⟨i,j,w⟩ := S.extractij_ f.toFrame (hp.2 _ f.hk.1 f.hk.2.1)
    D.sp.1.2.2.2 no (S.noLoop hp _)
  simp [word5] at w
  have hi : 0<i := by
    by_cases h : i=0
    · exact (S.noAxis111 (S.flipAxis108 f.toRect108) hp (by omega)
        D.sq.1.2.1 (i:=j) (by simpa [h] using w)).elim
    omega
  have hj : 0<j := by
    by_cases h : j=0
    · exact (S.noAxis111 f.toRect108 hp (by omega)
        D.sq.1.2.1 (i:=i) (by simpa [h] using w)).elim
    omega
  have u0 : ¬S.Touch108 a x y i j := fun h0 => D.sp.1.2.2.2 (S.via h0 (by omega))
  have u1 : ¬S.Touch108 b y x j i := fun h0 => no (S.via h0 (by omega))
  rw [S.flatIff108 f D.fl hi hj] at u0
  rw [S.flatIff108 D.g D.gl hj hi] at u1
  have ix : i=min d m-1 := by
    by_cases lt : i+1<min d m
    · apply False.elim
      apply S.clean112 D.toDouble112 (i:=i+1) (by omega) hj (by omega) (by omega)
        (by omega) (by omega)
      unfold Uses
      rw [nextMult]
      exact S.via (hp.2 _ f.hi.1 f.hi.2.1) (by omega)
    omega
  have jy : j=min e n-1 := by
    by_cases lt : j+1<min e n
    · apply False.elim
      apply S.clean112 D.toDouble112 (j:=j+1) hi (by omega) (by omega) (by omega)
        (by omega) (by omega)
      unfold Uses
      rw [nextMult]
      exact S.via (hp.2 _ f.hj.1 f.hj.2.1) (by omega)
    omega
  rwa [←ix,←jy]

end P20.NS
