module

public import P20.Rectangle.Replacement.Gap109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem midA109 (f : S.Mix109 a b x y c (k+1) 2 u v)
    (hp : S.P p) (sum : p+p=S.F) (pa : p+a=y+mult c (v+1))
    (pc : p+c=mult b n) (pure : S.Single (p+c) b) : False := by
  have e0 := f.eq
  rw [nextMult x] at e0
  have nd := f.nd
  simp at nd
  have no : ¬S.Uses (p+y) a := S.opposite sum
    (S.via (S.mult_mem f.hk.1 (v+1)) (by omega))
  obtain ⟨B,L,H,r⟩ := S.extractxik_ f.toFrame (hp.1.2 _ f.hj.1 f.hj.2.1)
    no (S.noLoop hp.1 _)
  simp only [word5,zeroMult] at r
  have le : B≤n := by
    apply Nat.le_of_not_gt
    intro lt
    have use : S.Uses y c := S.via (S.add (S.add (S.diffMult f.hx.1 (Nat.le_of_lt lt))
      (S.mult_mem f.hi.1 L)) (S.mult_mem f.hk.1 H)) (by omega)
    have := S.atomOnly f.hj _ f.hk use
    omega
  have lt : H≤v := by
    apply Nat.le_of_not_gt
    intro gt
    have use : S.Uses (mult y 2) a := by
      unfold Uses
      rw [show (2:Nat)=1+1 by decide,nextMult,nextMult,zeroMult]
      exact S.via (S.add (S.add (S.mult_mem f.hx.1 B) (S.mult_mem f.hi.1 L))
        (S.diffMult f.hk.1 (show v+1≤H by omega))) (by omega)
    have := S.shortSingle f.ycrit (show 2<2+1 by decide) _ f.ha use
    omega
  have t := S.shortOfUse108 f.toRect108 (S.mixPair109 f).1
  obtain ⟨R,W,w0⟩ := S.endWord108 (S.flipRow108 (S.flipAxis108 f.toRect108)) t.2.2.2
  unfold Point108 at w0
  rw [show (1:Nat)=0+1 by decide,nextMult x,zeroMult,Int.zero_add,nextMult b] at w0
  rw [nextMult] at pa
  have w1 := S.bigC109 f (n:=n) (N:=R) (h:=W) (by omega) (by omega)
  have e1 : S.F+a=mult x L+mult b B+mult c (H+v+1) := by
    rw [nextMult,mult_split]
    omega
  have le0 : L≤k := by
    apply Nat.le_of_not_gt
    intro gt
    have d0 := S.diffMult f.hi.1 (show k+1≤L by omega)
    rw [nextMult] at d0
    exact f.yb.1.1 (S.via (S.add (S.add d0 (S.mult_mem f.hx.1 B))
      (S.mult_mem f.hk.1 (H+v+1))) (by omega))
  have d0 := S.usesDiff f.hk (show H+v+1<W by omega)
  unfold Uses at d0
  have use : S.Uses (p+c) c := S.via
    (S.add (S.add (S.diffMult f.hx.1 le) (S.mult_mem f.hx.1 R))
      (S.add (S.diffMult f.hi.1 le0) d0)) (by omega)
  have := pure _ f.hk use
  omega
end P20.NS
