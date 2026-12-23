module

public import P20.Rectangle.Replacement.Thin109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem offB109 (f : S.Rect108 a b x y c k l)
    (sum : p+p=S.F) (use : S.Uses (p+a) x ∨ S.Uses (p+b) x) : p+x≠mult y l := by
  intro h0
  have := f.eq
  unfold Uses at use
  exact use.elim (fun r => f.xb.1.1 (S.via r (by omega))) (fun r => f.xa.1.1 (S.via r (by omega)))

theorem firstWord109 (f : S.Mix109 a b x y c k 2 u v) :
    S.F+b=mult x (k-1)+y+mult a u+mult c (v+1) := by
  have kl := f.kl
  have e0 := f.eq
  have e1 := f.swap
  rw [nextMult a] at e1
  rw [show (2:Nat)=1+1 by decide,nextMult y,nextMult y,zeroMult] at e0
  have := predMult x (show 0<k by omega)
  omega

theorem stripX109 (hx : S.Atom x) (hz : S.Atom z)
    (r : S.Strip109 x y z p k l i 0 n) (pos : 0<i) : S.Uses p x := by
  have e0 := r.eq
  simp only [xyz109,zeroMult] at e0
  have h0 := S.usesDiff hx pos
  simp only [Uses,zeroMult] at h0
  exact S.via (S.add h0 (S.mult_mem hz.1 n)) (by omega)

theorem twoA109 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (sum : p+p=S.F)
    (t : S.Strip109 x y a (p+b) k l i 0 n)
    (s : S.Strip109 x y c (p+a) k l j 0 N)
    (r : S.Strip109 x y b (p+c) k l d 0 h)
    (h0 : i+j+l=k) : k=2 ∧ l=2 := by
  obtain ⟨l0,i0,d0⟩ := S.thinA109 f hp sum t s r h0
  subst l i d
  by_cases j0 : j=0
  · omega
  have use := S.stripX109 f.hi f.hk s (by omega)
  have no := S.opposite sum use
  have nc := S.opposite sum (S.stripX109 f.hi f.hx r (by decide))
  have off := S.offB109 f.toRect108 sum (.inl use)
  obtain ⟨A,B,L,e0,lt⟩ := (S.reduceX109 (S.flipAxis108 f.toRect108)
    (hp.1.2 _ f.hi.1 f.hi.2.1) (S.noLoop hp.1 _) nc).resolve_left off
  unfold xyz109 at e0
  have z0 : A=0 := by
    by_cases a0 : A=0
    · exact a0
    have g := S.usesDiff f.ha (show 0<A by omega)
    simp only [Uses,zeroMult] at g
    exact (no (S.via (S.add (S.add g (S.mult_mem f.hx.1 B)) (S.mult_mem f.hj.1 L)) (by omega))).elim
  subst A
  rw [zeroMult,Int.zero_add] at e0
  have eq := r.eq
  simp only [xyz109,zeroMult,Int.add_zero] at eq
  have m := S.firstWord109 f
  have dy := S.diffMult f.hj.1 (show L≤1 by omega)
  rw [show (1:Nat)=0+1 by decide,nextMult,zeroMult] at dy
  rw [nextMult c] at m
  have nd := f.nd
  simp at nd
  exact (S.noPack109 f.hi f.hx f.hk (by omega) f.xcrit r.nx eq e0 (S.mult_mem f.hj.1 L)
    (S.via (S.add (S.add dy (S.mult_mem f.hi.1 (k-1)))
      (S.add (S.mult_mem f.ha.1 u) (S.mult_mem f.hk.1 v))) (by omega))).elim
end P20.NS
