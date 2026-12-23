module

public import P20.Rectangle.Complement.Two112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem stack112 (E : S.Two112 a b x y c p q k l e R T W r w)
    (pt : Point108 b x y I J s h c) (ik : I≤k) (jl : J≤l)
    (pure : S.Single (mult c h) c) :
    (I=k ∧ h=W) ∨ (I<k ∧ J=I+I ∧ s+1=I ∧ h=I*w) := by
  have f := E.f
  have g := E.g
  have := E.ww
  have := f.wide
  have := E.diag
  have fr := S.flipRow108 f.toRect108
  induction I using Nat.strongRecOn generalizing J s h with
  | ind I ih =>
    obtain ⟨hi,hj,ok⟩ := S.touch110 fr pt ik jl
    have cap := S.cut112 g E.high (by omega) (by omega) (pointRev108 pt) jl ik
    by_cases eq : I=k
    · have := S.bound112 g (pointRev108 pt) pure g.low jl ik cap hj (by omega)
      exact .inl ⟨eq,by omega⟩
    have := (S.flatIff108 g E.gl hj hi).mp (S.swapTouch108 ok)
    have j2 : 2≤J := by omega
    have ge := S.bound112 g (pointRev108 pt) pure E.top jl ik cap j2 hi
    right
    by_cases gt : w<h
    · have sub := (S.peel110 fr (pointRev108 E.top) pt hi j2 gt pure).2
      have lt := ge.2 gt
      have a0 := ih (I-1) (by omega) sub (by omega) (by omega)
        (S.belowSingle (S.diffMult f.hk.1 (by omega)) pure)
      rcases a0 with u0|⟨_,j0,s0,h0⟩
      · omega
      have mul := Nat.succ_mul (I-1) w
      rw [show (I-1).succ=I by omega] at mul
      omega
    have heq : h=w := by omega
    subst h
    have nd := f.nd
    simp at nd
    have dx := S.diffMult f.hi.1 hi
    have dy := S.diffMult f.hj.1 j2
    have top := E.top
    simp only [Point108,nextMult,zeroMult] at top pt dx dy
    have i0 : I=1 := by
      by_cases t0 : 1<I
      · have u0 := S.usesDiff f.hi t0
        simp only [Uses,nextMult,zeroMult] at u0
        have := S.pureLow112 g x f.hi (S.via (S.add (S.add u0 dy)
          (S.diffMult f.hx.1 cap)) (by omega))
        omega
      omega
    have j0 : J=2 := by
      by_cases t0 : 2<J
      · have u0 := S.usesDiff f.hj t0
        simp only [Uses,nextMult,zeroMult] at u0
        have := S.pureLow112 g y f.hj (S.via (S.add (S.add dx u0)
          (S.diffMult f.hx.1 cap)) (by omega))
        omega
      omega
    subst I J
    simp only [nextMult,zeroMult] at pt
    have s0 : s=0 := by
      by_cases p0 : 0<s
      · have := posMult f.hx.2.1 p0;omega
      omega
    simp [s0];omega

end P20.NS
