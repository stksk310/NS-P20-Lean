module

public import P20.Rectangle.Replacement.Two109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem twoC109 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (sum : p+p=S.F)
    (no : ¬ S.P (a-c))
    (t : S.Strip109 x y c (p+b) k l i 0 (l*(v+1)+1))
    (s : S.Strip109 x y a (p+c) k l j 0 (l*(u+1)-1))
    (r : S.Strip109 x y b (p+a) k l d 0 h)
    (h0 : i+j+l=k) : k=2 ∧ l=2 := by
  obtain ⟨l0,j0,d0⟩ := S.thinC109 f hp sum t s r h0
  subst l j d
  by_cases i0 : i=0
  · omega
  have pos : 0<u := by
    by_cases a0 : u=0
    · subst u
      have eq := s.eq
      have e : p+c=a := by simpa [xyz109] using eq
      exact (no (by rw [show a-c=p by omega];exact hp)).elim
    omega
  have use := S.stripX109 f.hi f.hk t (by omega)
  have nb := S.opposite sum use
  have na := S.opposite sum (S.stripX109 f.hi f.hx r (by decide))
  obtain ⟨J,G,e0⟩ := S.extractjk_ f.toFrame (hp.1.2 _ f.hi.1 f.hi.2.1)
    na nb (S.noLoop hp.1 _)
  simp only [word5,zeroMult] at e0
  have lt : J≤1 := by
    apply Nat.le_of_not_gt
    intro gt
    have m := S.add (S.diffMult f.hj.1 (show 2≤J by omega)) (S.mult_mem f.hk.1 G)
    have := S.pos m
    have := S.offB109 f.toRect108 sum (.inr use)
    exact nb (S.via (f.yb.1.2 _ m (by omega)) (by omega))
  have m := S.firstWord109 f
  have nd := f.nd
  simp at nd
  have eq := r.eq
  simp only [xyz109,zeroMult,Int.add_zero] at eq
  by_cases le : G≤v+1
  · have dy := S.diffMult f.hj.1 lt
    rw [show (1:Nat)=0+1 by decide,nextMult,zeroMult] at dy
    have da := S.usesDiff f.ha pos
    simp only [Uses,zeroMult] at da
    have z0 : p+x=mult b 0+(mult y J+mult c G) := by rw [zeroMult];omega
    exact (S.noPack109 f.hi f.hx f.ha (by omega) f.xcrit r.nx eq z0
      (S.add (S.mult_mem f.hj.1 J) (S.mult_mem f.hk.1 G))
      (S.via (S.add (S.add dy (S.mult_mem f.hi.1 (k-1)))
        (S.add da (S.diffMult f.hk.1 le))) (by omega))).elim
  have pb := t.eq
  simp only [xyz109,zeroMult,Int.add_zero,Nat.two_mul,nextMult c,mult_split] at pb
  have dc := S.diffMult f.hk.1 (show v+1+1≤G by omega)
  rw [nextMult c] at dc
  have dx := S.diffMult f.hi.1 (show i+1≤k-1 by omega)
  rw [nextMult x] at dx
  rw [nextMult c] at m dc
  exact (S.gap (S.via (S.add (S.add (S.add (S.mult_mem f.hj.1 J) f.hj.1)
    (S.mult_mem f.ha.1 u)) (S.add dx dc)) (by omega))).elim
end P20.NS
