module

public import P20.Rectangle.Complement.Tip112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem forceC112 {z0 : Int} (E : S.Fork112 a b x y c p q k l e n R V T W r v t w)
    (hz : S.Atom z0) (pa : p+a-z0=mult x i+mult y j+mult c (w+1))
    (pure : S.Single (mult c (w+1)) c) : ¬ S.Uses (p+c) z0 := by
  intro use
  have f := E.f
  have := E.sum
  have := E.colors
  obtain ⟨s,I,J,eq⟩ := S.extractxij_ f.toFrame (E.hq.1.1.2 _ hz.1 hz.2.1)
    (S.rev111 E.sum (a:=a) (b:=z0) (S.via (S.add (S.add (S.mult_mem f.hi.1 i)
      (S.mult_mem f.hj.1 j)) (S.mult_mem f.hk.1 (w+1))) (by omega)))
    (S.rev111 E.sum use)
  simp [word5] at eq
  have wd : S.F+a=word5 b a x y c s 0 (I+i) (J+j) (w+1) := by
    simp only [word5,zeroMult,mult_split x,mult_split y];omega
  obtain ⟨_,ik,jl,pt⟩ := (S.gateWords108 (S.flipRow108 f.toRect108)).mp wd
  have := S.splitPoint112 E pt (by omega) (by omega) pure
  omega

theorem axis112 (E : S.Fork112 a b x y c p q k l e n R V T W r v t w) :
    ∃ j, p+a=mult y j+mult c (w+1) ∧ j+n≤l ∧
      q+c=mult b t+mult x (k-1)+mult y (l-n-j) ∧ S.Single (mult c (w+1)) c := by
  obtain ⟨i,j,pa,hi,hj,qc,pure⟩ := S.tip112 E
  by_cases pos : 0<i
  · have := predMult x pos
    exact (S.forceC112 E E.f.hi (i:=i-1) (j:=j) (by omega) pure
      (S.forkX112 (S.forkRev112 E))).elim
  simp [show i=0 by omega] at pa qc
  exact ⟨j,pa,hj,qc,pure⟩

theorem forkMid112 (E : S.Fork112 a b x y c p q k l e n R V T W r v t w) :
    p=q := by
  obtain ⟨i,pa,_⟩ := S.axis112 E
  obtain ⟨j,qa,_⟩ := S.axis112 (S.forkRev112 E)
  by_cases le : i≤j
  · exact (S.cap111 E.hq.1.1 E.hp.1.1 (S.via (S.diffMult E.f.hj.1 le) (by omega))).symm
  exact S.cap111 E.hp.1.1 E.hq.1.1 (S.via (S.diffMult E.f.hj.1 (show j≤i by omega)) (by omega))

end P20.NS
