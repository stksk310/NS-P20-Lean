module

public import P20.Rectangle.Replacement.Return109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem bigC109 (f : S.Mix109 a b x y c (k+1) 2 u v)
    (e0 : S.F+a=y+mult b n+mult c v)
    (e1 : S.F+a=mult x k+mult b N+mult c h) : v+v+2≤h := by
  have eq := f.eq
  have swap := f.swap
  rw [nextMult x,show (2:Nat)=1+1 by decide,nextMult y,nextMult y,zeroMult] at eq
  rw [nextMult a] at swap
  have nd := f.nd
  simp at nd
  have pos : 0<k := by have := f.kl;omega
  have m := S.mult_mem f.ha.1 u
  have mx := S.mult_mem f.hi.1 k
  have my := f.hj.1
  by_cases h0 : h≤v
  · have d0 := S.diffMult f.hk.1 h0
    by_cases d1 : N≤n
    · have use : S.Uses (mult x k) y := S.via (S.add d0 (S.diffMult f.hx.1 d1)) (by omega)
      have := S.shortSingle f.xcrit (show k<k+1+1 by omega) _ f.hj use
      omega
    have d2 := S.usesDiff f.hx (show n<N by omega)
    unfold Uses at d2
    have d3 := S.diffMult f.hk.1 (show v≤v+1 by omega)
    exact (S.gap (S.via (S.add (S.add (S.add mx mx) m)
      (S.add (S.add d3 (S.mult_mem f.hk.1 h)) d2)) (by omega))).elim
  by_cases d1 : n≤N
  · have d2 := S.usesDiff f.hi pos
    simp only [Uses,zeroMult] at d2
    have use : S.Uses y x := S.via (S.add d2
      (S.add (S.diffMult f.hx.1 d1) (S.diffMult f.hk.1 (show v≤h by omega)))) (by omega)
    have := S.atomOnly f.hj _ f.hi use
    omega
  apply Nat.le_of_not_gt
  intro lt
  have d2 := S.usesDiff f.hx (show N<n by omega)
  unfold Uses at d2
  have d3 := S.diffMult f.hk.1 (show h≤v+1+v by omega)
  rw [mult_split c (v+1) v] at d3
  exact S.gap (S.via (S.add (S.add (S.add my my) m) (S.add d3 d2)) (by omega))
end P20.NS
