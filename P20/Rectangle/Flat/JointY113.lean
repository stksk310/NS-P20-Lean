module

public import P20.Rectangle.Flat.Joint113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem commonY113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w)
    (by0 : S.Uses (q+b) y) (cy : S.Uses (q+c) y) :
    S.Uses (p+y) x ∧ ¬ S.Uses (q+b-y) y ∧ V=0 := by
  have f := E.f
  have := E.sum
  obtain ⟨s,i,j,eq⟩ := S.residual113 E f.hj.1 by0
  obtain ⟨u,I,py⟩ := S.extractai_ f.toFrame (E.hp.1.1.2 _ f.hj.1 f.hj.2.1)
    (S.rev111 (p:=q) (q:=p) (by omega) by0) (S.noLoop E.hp.1.1 _)
    (S.rev111 (p:=q) (q:=p) (by omega) cy)
  simp [word5] at py
  have wd : S.F+b=word5 a b x y c (s+u) 0 (i+I) j 0 := by
    simp only [word5,mult_split,zeroMult];omega
  have dry := S.dry113 E wd
  rw [dry.1,zeroMult] at eq
  have pos : 0<s := by
    by_cases z0 : s=0
    · rw [z0,zeroMult] at eq
      have it : 1≤i := by
        by_cases iz : i=0
        · rw [iz,zeroMult] at eq
          have := S.atomOnly f.hj a f.ha (S.via E.sq.1.2.2.1 (by omega))
          have nd := f.nd
          simp at nd
          omega
        omega
      have ok : S.Touch108 a x y i 1 := by
        simp only [Touch108,nextMult,zeroMult]
        exact S.via E.sq.1.2.2.1 (by omega)
      have := (S.flatIff108 f E.fl it (by omega)).mp ok
      have := E.ll
      have := E.color
      have high := E.high
      have dc := S.usesDiff f.hk (show 0<v by omega)
      simp only [Uses,Point108,nextMult,zeroMult] at dc high
      exact (S.rev111 E.sum E.pc (S.via (S.add (S.diffMult f.hi.1 (show d≤i by omega))
        (S.add (S.add (S.mult_mem f.ha.1 r) f.ha.1) dc)) (by omega))).elim
    omega
  refine ⟨?_,?_,dry.2.2⟩
  · by_cases hi : 0<I
    · have ux := S.usesDiff f.hi hi
      simp only [Uses,zeroMult] at ux
      exact S.via (S.add (S.mult_mem f.ha.1 u) ux) (by omega)
    rw [show I=0 by omega,zeroMult] at py
    have da := S.diffMult f.ha.1 (show u+1≤R by omega)
    rw [nextMult] at da
    have nd := f.nd
    simp at nd
    have := S.pureLow112 f y f.hj (S.via (S.add da
      (E.hp.1.1.2 _ f.ha.1 f.ha.2.1)) (by omega))
    omega
  intro use
  obtain ⟨A,B,X,Y,C,h0⟩ := S.factor5 f.toFrame use
  have wd' : S.F+b=word5 a b x y c (u+A) B (I+X) (Y+1) C := by
    unfold word5 at h0 ⊢
    rw [mult_split a u,mult_split x I,nextMult y]
    omega
  have nc : C=0 := by
    by_cases lt : 0<C
    · have dc := S.usesDiff f.hk lt
      simp only [Uses,zeroMult] at dc
      unfold word5 at h0
      exact (S.rev111 E.sum E.pc (S.via (S.add (S.add (S.add
        (S.add (S.mult_mem f.ha.1 A) (S.mult_mem f.hx.1 B))
        (S.mult_mem f.hi.1 X)) (S.mult_mem f.hj.1 Y))
        (S.add dc (S.add f.hj.1 f.hj.1))) (by omega))).elim
    omega
  have nb := ((S.gateWords108 f.toRect108).mp wd').1
  subst B C
  have := S.dry113 E wd'
  omega

end P20.NS
