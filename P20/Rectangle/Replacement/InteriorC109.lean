module

public import P20.Rectangle.Replacement.ReduceX109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem midC109 (f : S.Mix109 a b x y c (k+1) 2 u v)
    (hp : S.P p) (sum : p+p=S.F) (pc : p+c=y+mult a u)
    (pa : p+a=mult b n) :
    p+y=mult x (k+1) := by
  have nd := f.nd
  simp at nd
  have no : ¬S.Uses (p+y) c := S.opposite sum (S.via (S.mult_mem f.ha.1 u) (by omega))
  rcases S.reduceX109 f.toRect108 (hp.1.2 _ f.hj.1 f.hj.2.1) (S.noLoop hp.1 _) no
    with ans|⟨H,B,L,r,lt⟩
  · exact ans
  unfold xyz109 at r
  have le : B≤n := by
    apply Nat.le_of_not_gt
    intro gt
    have use : S.Uses y a := S.via (S.add (S.add (S.mult_mem f.ha.1 H)
      (S.diffMult f.hx.1 (Nat.le_of_lt gt))) (S.mult_mem f.hi.1 L)) (by omega)
    have := S.atomOnly f.hj _ f.ha use
    omega
  have hh : H<u := by
    apply Nat.lt_of_not_ge
    intro ge
    have use : S.Uses (mult y 2) c := by
      unfold Uses
      rw [show (2:Nat)=1+1 by decide,nextMult,nextMult,zeroMult]
      exact S.via (S.add (S.add (S.diffMult f.ha.1 ge)
        (S.mult_mem f.hx.1 B)) (S.mult_mem f.hi.1 L)) (by omega)
    have := S.shortSingle f.ycrit (show 2<2+1 by decide) _ f.hk use
    omega
  have sw := f.swap
  rw [nextMult a] at sw
  have use : S.Uses (mult x (L+1)) a := by
    unfold Uses
    rw [nextMult]
    have t := S.usesDiff f.ha hh
    unfold Uses at t
    exact S.via (S.add (S.add (S.diffMult f.hx.1 le) (S.mult_mem f.hk.1 (v+1))) t) (by omega)
  have := S.shortSingle f.xcrit (show L+1<k+1+1 by omega) _ f.ha use
  omega
end P20.NS
