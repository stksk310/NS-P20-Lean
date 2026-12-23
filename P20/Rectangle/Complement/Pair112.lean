module

public import P20.Rectangle.Complement.Balance112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

structure Pair112 (a b x y c p : Int) (k d m R V T W r v t w i : Nat) : Prop
    extends S.Duo112 a b x y c p p k 2 d 2 2 m R V T W where
  dm : d+m=k+1
  high : Point108 a x y d 1 r v c
  top : Point108 b y x 2 1 t w c
  rv : r<R
  tw : t<T
  pure : S.Single (mult c v) c
  pa : p+a=mult x i+mult c v
  lim : i+d≤k

theorem pairMid112 (D : S.Duo112 a b x y c p q k 2 d 2 2 m R V T W)
    (high : Point108 a x y d 1 r v c) (top : Point108 b y x 2 1 t w c)
    (pc : S.Uses (p+c) b) :
    ∃ i, p+a=mult x i+mult c v ∧ i+d≤k ∧ S.Single (mult c v) c := by
  have f := D.f
  obtain ⟨i,j,h,eq,_,pure⟩ := S.cleanBlock112 f.toFrame D.hp.1.1 D.sp.1.1
    D.sp.1.2.1 D.sp.2.1
  have := S.commonHeight112 D high top pc eq pure
  rw [show j=0 by omega,zeroMult,Int.add_zero,show h=v by omega] at eq
  rw [show h=v by omega] at pure
  exact ⟨i,eq,by omega,pure⟩

theorem pairRange112 (E : S.Pair112 a b x y c p k d m R V T W r v t w i) :
    w<v ∧ i+1<m := by
  have f := E.f
  have := E.pa
  have := E.lim
  have := E.dm
  have := E.tw
  have := f.wide
  have := f.eq
  have top := E.top
  have low := E.g.low
  have dx := S.diffMult f.hi.1 (show i+1≤k by omega)
  simp only [Point108,nextMult,zeroMult] at top low dx
  have eq0 := f.eq
  simp only [nextMult,zeroMult] at eq0
  by_cases le : v≤w
  · exact (E.sp.2.2.2.2 (S.via (S.add dx (S.add (S.diffMult f.hk.1 le)
      (S.mult_mem f.hx.1 t))) (by omega))).elim
  by_cases eq : i+1=m
  · rw [←eq,nextMult] at low
    have db := S.usesDiff f.hx E.tw
    unfold Uses at db
    exact (E.sp.1.1 (S.via (S.add (S.add db f.hj.1)
      (S.add (S.mult_mem f.hk.1 W) (S.diffMult f.hk.1 (show w≤v by omega)))) (by omega))).elim
  omega

end P20.NS
