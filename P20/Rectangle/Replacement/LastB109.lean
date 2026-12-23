module

public import P20.Rectangle.Replacement.Block109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

set_option maxHeartbeats 900000 in
theorem lastB109 (f : S.Mix109 a b x y c 2 2 u v) (hp : S.P p)
    (sum : p+p=S.F) (pb : p+b=mult a (u+1+(u+1))) (pa : p+a=mult c (v+1+(v+1)))
    (pc : p+c=x+mult b h) (pos : 0<h)
    (sa : S.Single (mult a (u+1+(u+1))) a) (sc : S.Single (mult c (v+1+(v+1))) c)
    (px : p+x=mult y 2) : False := by
  have eq := f.eq
  rw [show (2:Nat)=1+1 by decide,nextMult x,nextMult x,zeroMult] at eq
  rw [show (2:Nat)=1+1 by decide] at px
  have g := f.xb.1.2 _ f.ha.1 f.ha.2.1
  rw [show (2:Nat)=1+1 by decide,nextMult x,nextMult x,zeroMult] at g
  obtain ⟨A,B,I,J,C,r⟩ := S.factor5 f.toFrame g
  unfold word5 at r
  have e0 : S.F+b=word5 a b x y c (A+(u+u)) B (I+1) J C := by
    unfold word5
    rw [mult_split a,nextMult x]
    rw [show u+1+(u+1)=u+u+1+1 by omega,nextMult,nextMult] at pb
    omega
  have w := (S.gateWords108 f.toRect108).mp e0
  rw [w.1] at e0
  simp only [word5,zeroMult] at e0
  have m := S.add (S.mult_mem f.hi.1 (I+1)) (S.mult_mem f.hj.1 J)
  have a0 : A+(u+u)≤u+1+(u+1) := by
    apply Nat.le_of_not_gt
    intro gt
    have t := S.usesDiff f.ha gt
    unfold Uses at t
    exact S.gap (S.via (S.add (S.add (S.add m t) (S.mult_mem f.hk.1 C))
      (hp.1.2 _ f.ha.1 f.ha.2.1)) (by omega))
  have c0 : C≤v+1+(v+1) := by
    apply Nat.le_of_not_gt
    intro gt
    have t := S.usesDiff f.hk gt
    have s := S.usesDiff f.hx pos
    simp only [Uses,zeroMult] at t s
    exact S.gap (S.via (S.add (S.add (S.add (S.add m t)
      (S.mult_mem f.ha.1 (A+(u+u)))) s) (S.add f.hi.1 f.ha.1)) (by omega))
  obtain ⟨d0,h0,h1,_,h2,_⟩ := S.line109 (i:=I+1) (j:=J) f (by omega) (S.belowSingle (S.diffMult f.ha.1 a0) sa)
    (S.belowSingle (S.diffMult f.hk.1 c0) sc)
  rw [show d0=1 by omega,Nat.one_mul] at h2
  have u0 : u=0 := by omega
  rw [u0] at pb
  simp only [nextMult,zeroMult] at pb
  clear pa pc pos sa sc g r e0 w m a0 c0 h0 h1 h2
  have nd := f.nd
  simp at nd
  omega
end P20.NS
