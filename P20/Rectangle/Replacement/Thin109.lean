module

public import P20.Rectangle.Replacement.Top109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem thinOne109 (f : S.Frame z b x y w) (cx : S.Critical x (k+1))
    (swap : x+y=mult z (u+1)+mult w (v+1))
    (hp : S.P p) (sum : p+p=S.F)
    (t : S.Strip109 x y z (p+b) k l i 0 n)
    (s : S.Strip109 x y w (p+z) k l j 0 N)
    (r : S.Strip109 x y b (p+w) k l d 0 h)
    (pos : 0<d) : d=1 := by
  have no := S.opposite sum (S.topThin109 f cx hp sum t s r pos)
  by_cases one : d=1
  · exact one
  have dx := S.diffMult f.hi.1 (show 1+1≤d by omega)
  simp only [nextMult,zeroMult] at dx
  have e0 := r.eq
  simp only [xyz109,zeroMult] at e0
  rw [nextMult w] at swap
  exact (no (S.via (S.add (S.add dx (S.mult_mem f.hx.1 h))
    (S.add (S.mult_mem f.ha.1 (u+1)) (S.mult_mem f.hk.1 v))) (by omega))).elim

theorem turn109 (f : S.Frame a b x y c) : S.Frame c b x y a := by
  refine ⟨f.hk,f.hx,f.hi,f.hj,f.ha,?_,?_⟩
  · intro z0 hz
    have := f.gen z0 hz
    omega
  have nd := f.nd
  simp at nd ⊢
  omega

theorem thinA109 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (sum : p+p=S.F)
    (t : S.Strip109 x y a (p+b) k l i 0 n)
    (s : S.Strip109 x y c (p+a) k l j 0 N)
    (r : S.Strip109 x y b (p+c) k l d 0 h)
    (h0 : i+j+l=k) : l=2 ∧ i=0 ∧ d=1 := by
  have u0 := S.tipA109 f sum r s
  unfold TipAxis109 at u0
  have := f.ll
  have := S.thinOne109 f.toFrame f.xcrit f.swap hp sum t s r (by omega)
  omega

theorem thinC109 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (sum : p+p=S.F)
    (t : S.Strip109 x y c (p+b) k l i 0 n)
    (s : S.Strip109 x y a (p+c) k l j 0 N)
    (r : S.Strip109 x y b (p+a) k l d 0 h)
    (h0 : i+j+l=k) : l=2 ∧ j=0 ∧ d=1 := by
  have u0 := S.tipC109 f sum r t
  unfold TipAxis109 at u0
  have := f.ll
  have := S.thinOne109 (S.turn109 f.toFrame) f.xcrit (f.swap.trans (Int.add_comm _ _))
    hp sum t s r (by omega)
  omega
end P20.NS
