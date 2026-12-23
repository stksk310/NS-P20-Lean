module

public import P20.Rectangle.Complement.BadLow112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem tip112 (E : S.Fork112 a b x y c p q k l e n R V T W r v t w) :
    ∃ i j, p+a=mult x i+mult y j+mult c (w+1) ∧ i+1<k ∧ j+n≤l ∧
      q+c=mult b t+mult x (k-1-i)+mult y (l-n-j) ∧ S.Single (mult c (w+1)) c := by
  have f := E.f
  have g := E.g
  have := E.tr
  have := E.sum
  have := g.wide
  have hn := (S.endRange108 g.toRect108 g.dx).2
  obtain ⟨i,j,h,eq,hh,pure⟩ := S.cleanBlock112 f.toFrame E.hp.1.1 E.sp.1.1
    E.sp.1.2.1 E.sp.2.1
  obtain ⟨s,I,J,qc⟩ := S.extractxij_ f.toFrame (E.hq.1.1.2 _ f.hk.1 f.hk.2.1)
    E.sq.1.2.2.2 (S.noLoop E.hq.1.1 _)
  simp [word5] at qc
  have wd : S.F+a=word5 b a x y c s 0 (I+i) (J+j) (h-1) := by
    have := predMult c hh
    simp only [word5,zeroMult,mult_split];omega
  obtain ⟨_,ik,jl,pt⟩ := (S.gateWords108 (S.flipRow108 f.toRect108)).mp wd
  have lim := S.touch110 (S.flipRow108 f.toRect108) pt (by omega) (by omega)
  rcases S.splitPoint112 E pt (by omega) (by omega)
    (S.belowSingle (S.diffMult f.hk.1 (by omega)) pure) with low|high
  · rw [show i=0 by omega,zeroMult,Int.zero_add] at eq
    exact (S.badLow112 E eq (by omega) pure (by omega)).elim
  rw [high.1,high.2.1] at pt
  have := S.stairUnique108 g E.top (pointRev108 pt) hn g.wide g.tall
  rw [show s=t by omega,show I=k-1-i by omega,show J=l-n-j by omega] at qc
  have : h=w+1 := by omega
  subst h
  refine ⟨i,j,eq,?_,by omega,qc,pure⟩
  by_cases ii : i+1=k
  · have low := g.low
    have top := E.top
    have db := S.usesDiff f.hx (show t<T by omega)
    have dy := S.diffMult f.hj.1 (show 1≤n by omega)
    rw [←ii] at low
    simp only [Point108,Uses,nextMult,zeroMult] at low top db dy eq
    exact (E.sp.1.1 (S.via (S.add (S.add db dy)
      (S.add (S.mult_mem f.hk.1 W) (S.add f.hk.1 (S.mult_mem f.hj.1 j)))) (by omega))).elim
  omega

theorem forkRev112 (E : S.Fork112 a b x y c p q k l e n R V T W r v t w) :
    S.Fork112 a b x y c q p k l e n R V T W r v t w :=
  ⟨S.mirror112 E.toDuo112,E.en,E.high,E.top,E.colors,E.tr⟩

theorem forkX112 (E : S.Fork112 a b x y c p q k l e n R V T W r v t w) :
    S.Uses (q+c) x := by
  obtain ⟨i,j,_,hi,_,eq,_⟩ := S.tip112 E
  have ux := S.usesDiff E.f.hi (show 0<k-1-i by omega)
  simp only [Uses,zeroMult] at ux
  exact S.via (S.add (S.add (S.mult_mem E.f.hx.1 t) ux)
    (S.mult_mem E.f.hj.1 (l-n-j))) (by omega)

end P20.NS
