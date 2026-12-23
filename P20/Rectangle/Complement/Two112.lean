module

public import P20.Rectangle.Complement.Short112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

structure Two112 (a b x y c p q : Int) (k l e R T W r w : Nat) : Prop
    extends S.Edge112 a b x y c p q k l e 2 R 0 T W r (w+1) w where
  diag : l=e+1
  qc : S.Uses (q+c) b

theorem zero112 (E : S.Edge112 a b x y c p q k l e 2 R V T W r v w)
    (qc : S.Uses (q+c) b) : V=0 ∧ v=w+1 ∧ l=e+1 := by
  have f := E.f
  have := f.tall
  have := f.wide
  have := S.diagonal112 E (by omega) qc
  have vw := (S.match112 E (by omega) qc).1
  have high := E.high
  have low := f.low
  have top := E.top
  have := E.rv
  have nd := f.nd
  simp at nd
  by_cases v0 : 0<V
  · have cc := S.diffMult f.hk.1 v0
    have dx := S.diffMult f.hi.1 (show 2≤k by omega)
    have ra := S.diffMult f.ha.1 (show r≤R by omega)
    rw [vw] at high
    have dy := show mult y l=mult y e+y by rw [show l=e+1 by omega,nextMult]
    simp only [Point108,nextMult,zeroMult] at high low top dx cc
    have := S.shortSingle f.ycrit (show l<l+1 by omega) b f.hx
      (S.via (S.add (S.add dx ra) cc) (by omega))
    omega
  omega

theorem effect112 (E : S.Two112 a b x y c p q k l e R T W r w) :
    r+1<R ∧ q+y=mult x (k-1)+mult a (R-(r+1)) ∧
    q+b=mult a R+c ∧ ¬ S.Uses (p+a) y ∧ ¬ S.Uses (q+c) x := by
  have f := E.f
  have := f.wide
  have := f.tall
  have := E.diag
  have := E.rv
  have := E.ww
  have qb := S.back112 E.toEdge112 (by omega)
  rw [show l-(min e 2-1+e)=0 by omega] at qb
  simp only [nextMult,zeroMult,Int.zero_add] at qb
  have qy : q+y=mult x (k-1)+mult a (R-(r+1)) := by
    have top := E.top
    have high := E.high
    have dx := predMult x (show 0<k by omega)
    have ra := mult_split a (R-(r+1)) (r+1)
    rw [Nat.sub_add_cancel (by omega)] at ra
    simp only [Point108,nextMult,zeroMult] at high top ra
    omega
  have lt : r+1<R := by
    by_cases h0 : R=r+1
    · rw [h0,Nat.sub_self,zeroMult,Int.add_zero] at qy
      have nd := f.nd
      simp at nd
      have dx := predMult x (show 0<k by omega)
      have := S.shortSingle f.xcrit (show k<k+1 by omega) y f.hj
        (S.via (E.hq.1.1.2 _ f.hi.1 f.hi.2.1) (by omega))
      omega
    omega
  have use := S.usesDiff f.ha (show 0<R-(r+1) by omega)
  have use' := S.usesDiff f.hk (show 0<w+1-1 by omega)
  simp only [Uses,zeroMult] at use use'
  have px := S.left112 E.toEdge112
  rw [show min e 2-2=0 by omega,zeroMult,Int.zero_add] at px
  refine ⟨lt,qy,qb,S.rev111 (p:=q) (by have := E.sum;omega)
    (S.via (S.add use (S.mult_mem f.hi.1 (k-1))) (by omega)),?_⟩
  exact S.rev111 E.sum (S.via (S.add use' (S.mult_mem f.ha.1 (r+1))) (by omega))

end P20.NS
