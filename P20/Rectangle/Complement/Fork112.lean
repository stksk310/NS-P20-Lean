module

public import P20.Rectangle.Complement.Order112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

structure Fork112 (a b x y c p q : Int) (k l e n R V T W r v t w : Nat) : Prop
    extends S.Duo112 a b x y c p q k l k e n k R V T W where
  en : e<n
  high : Point108 a x y k 1 r v c
  top : Point108 b y x n 1 t w c
  colors : V+W<v ∧ V+W<w
  tr : t<T ∧ r<R

theorem splitPoint112 (E : S.Fork112 a b x y c p q k l e n R V T W r v t w)
    (pt : Point108 b x y I J s h c) (ik : I≤k) (jl : J≤l)
    (pure : S.Single (mult c h) c) :
    (I=k ∧ h=W) ∨ (I=1 ∧ J=n ∧ h=w) := by
  have f := E.f
  have g := E.g
  have := E.colors
  have := E.en
  have := S.pos112 E.toDouble112
  have fr := S.flipRow108 f.toRect108
  obtain ⟨hi,hj,ok⟩ := S.touch110 fr pt ik jl
  have cap := S.cut112 g E.high (by omega) (by omega) (pointRev108 pt) jl ik
  by_cases eq : I=k
  · have := S.bound112 g (pointRev108 pt) pure g.low jl ik cap hj (by omega)
    exact .inl ⟨eq,by omega⟩
  have := (S.flatIff108 g E.gl hj hi).mp (S.swapTouch108 ok)
  have j2 : n≤J := by omega
  have ge := S.bound112 g (pointRev108 pt) pure E.top jl ik cap j2 hi
  right
  by_cases gt : w<h
  · have sub := (S.peel110 fr (pointRev108 E.top) pt hi j2 gt pure).2
    obtain ⟨u1,u2,u3⟩ := S.touch110 fr sub (by omega) (by omega)
    have := (S.flatIff108 g E.gl u2 u1).mp (S.swapTouch108 u3)
    omega
  have heq : h=w := by omega
  subst h
  have nd := f.nd
  simp at nd
  have dx := S.diffMult f.hi.1 hi
  have dy := S.diffMult f.hj.1 j2
  have top := E.top
  have tb := S.mult_mem f.hx.1 t
  simp only [Point108,nextMult,zeroMult] at top pt dx dy
  have i0 : I=1 := by
    by_cases t0 : 1<I
    · have u0 := S.usesDiff f.hi t0
      simp only [Uses,nextMult,zeroMult] at u0
      have := S.pureLow112 g x f.hi (S.via (S.add (S.add (S.add u0 dy)
        (S.diffMult f.hx.1 cap)) tb) (by omega))
      omega
    omega
  have j0 : J=n := by
    by_cases t0 : n<J
    · have u0 := S.usesDiff f.hj t0
      simp only [Uses,nextMult,zeroMult] at u0
      have := S.pureLow112 g y f.hj (S.via (S.add (S.add (S.add dx u0)
        (S.diffMult f.hx.1 cap)) tb) (by omega))
      omega
    omega
  exact ⟨i0,j0,rfl⟩

end P20.NS
