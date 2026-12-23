module

public import P20.Rectangle.Steps.Axes111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

structure Last111 (a b x y c p q : Int) (k l e R V T W v : Nat) : Prop
    extends S.Step111 a b x y c k l e 2 R V T W v where
  tall : 2<e
  cap : v=V+W+2
  hp : S.PF p
  hq : S.PF q
  sum : p+q=S.F
  pa : p+a=mult y e+mult c (W+1)

theorem returns111 (t : S.Last111 a b x y c p q k l e R V T W v) :
    p+c=mult x (k-1)+y+mult a (R-1) ∧
    a-b=mult x (k-1)-mult y 2 ∧ q+b=a+mult c (V+1) ∧
    S.Uses (p+a) c := by
  have f := t.f
  have := t.jy
  have := t.tall
  have := t.pa
  have := t.sum
  have := f.eq
  have low := f.low
  have high := t.high
  have top := t.top
  have dx := predMult x (show 0<k by have := f.wide;omega)
  have da := predMult a (S.less111 t.toStep111).1
  have dy := show mult y l=mult y e+y by rw [show l=e+1 by omega,nextMult]
  have dc : mult c v=mult c (V+1)+mult c (W+1) := by
    rw [←mult_split,show v=V+1+(W+1) by have := t.cap;omega]
  simp only [Point108,nextMult,zeroMult] at low high top dc
  rw [nextMult c] at *
  refine ⟨by omega,by simp only [nextMult,zeroMult];omega,by omega,?_⟩
  exact S.via (S.add (S.mult_mem f.hj.1 e) (S.mult_mem f.hk.1 W)) (by omega)

theorem noXY111 (t : S.Last111 a b x y c p q k l e R V T W v)
    (eq : p+b=mult x k ∨ p+b=mult y l ∨ p+b=mult x 1+mult y 2) : False := by
  have f := t.f
  obtain ⟨pc,ab,qb,pa⟩ := S.returns111 t
  have := t.sum
  have := f.eq
  have := t.jy
  have := t.tall
  have := f.wide
  have high := t.high
  have top := t.top
  have dx := predMult x (show 0<k by omega)
  have nd := f.nd
  simp at nd
  simp only [Point108,nextMult,zeroMult] at eq high top ab
  rcases eq with a0|b0|c0
  · have rc : 0<R-1 := by
      by_cases h0 : R-1=0
      · rw [h0,zeroMult] at pc
        have u0 := S.shortSingle f.ycrit (show l<l+1 by omega) c f.hk
          (S.via (S.add (S.diffMult f.hj.1 (show 4≤l by omega))
            (S.mult_mem f.hk.1 v)) (by simp only [nextMult,zeroMult];omega))
        omega
      omega
    have use := S.usesDiff f.ha rc
    simp only [Uses,zeroMult] at use
    have y0 := S.diffMult f.hj.1 (show 3≤l by omega)
    have x0 := S.diffMult f.hi.1 (show 2≤k by omega)
    have c1 := S.diffMult f.hk.1 (show 1≤v by have := t.cap;omega)
    simp only [nextMult,zeroMult] at y0 x0 c1
    exact S.gap (S.via (S.add (S.add y0 x0) (S.add c1
      (S.add (S.add f.hj.1 f.hx.1) use))) (by omega))
  · have c1 := S.usesDiff f.hk (show 0<v by have := t.cap;omega)
    simp only [Uses,zeroMult] at c1
    exact S.gap (S.via (S.add c1 (S.add (S.mult_mem f.hi.1 (k-1))
      (S.mult_mem f.ha.1 (R-1)))) (by omega))
  have := S.shortSingle f.xcrit (show k<k+1 by omega) c f.hk
    (S.via pa (by omega))
  omega

end P20.NS
