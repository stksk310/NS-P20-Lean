module

public import P20.Rectangle.Steps.Step111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem left111 (t : S.Step111 a b x y c k l e j R V T W v)
    (ne : e≤n) (wz : W<z) : ¬ S.mem (S.F+a-mult y n-mult c z) := by
  intro ok
  have f := t.f
  have g := t.g
  obtain ⟨J,I,u,h,p0,lim,le,zh⟩ := S.slice110 g.toRect108 ok
  have := t.jy
  have := f.tall
  have fr := S.flipRow108 f.toRect108
  have p1 := pointRev108 p0
  obtain ⟨hi,hj,use⟩ := S.touch110 fr p1 le (by omega)
  have pos := (t.cov I J hi hj le (by omega)).mp use
  simp at pos
  have ik : I=k := by omega
  subst I
  have cap := S.pointPressure108 f.toRect108 t.high f.low p1 le f.wide
    (S.less111 t).1 (by omega)
  have p2 := (S.peel110 fr (pointRev108 g.low) p1 le hj (by omega)
    (S.belowSingle (S.diffMult f.hk.1 (by omega)) (S.less111 t).2.2)).2
  have := S.touch110 fr p2 (by omega) (by omega)
  omega

theorem right111 (t : S.Step111 a b x y c k l e j R V T W v)
    (ne : e≤n) (nl : n<l) (lt : n+1<e+e) (zp : 0<z) (vz : V+z<v) :
    ¬ S.Uses (mult y n+mult c z) a := by
  intro ok
  have f := t.f
  have := f.tall
  have := f.wide
  have ne0 : n-1+1=n := by omega
  obtain ⟨J,I,u,h,p0,lim,le,ik,lo,hv⟩ := S.replaceCut110 t.g.toRect108
    (pointRev108 t.high) (i:=n-1) (V:=z-1) (by
      rwa [ne0,show z-1+1=z by omega]) (by omega) (by omega)
  have p1 := pointRev108 p0
  obtain ⟨hi,hj,use⟩ := S.touch110 f.toRect108 p1 ik le
  have cap := (S.flatIff108 f t.flat hi hj).mp use
  have pure := (S.less111 t).2.2
  by_cases q0 : e≤J
  · have p2 := (S.peel110 f.toRect108 f.low p1 hi q0 (by omega)
      (S.belowSingle (S.diffMult f.hk.1 (by omega)) pure)).2
    obtain ⟨h0,h1,q1⟩ := S.touch110 f.toRect108 p2 (by omega) (by omega)
    have := (S.flatIff108 f t.flat h0 h1).mp q1
    omega
  have ik0 : I=k := by omega
  subst I
  have ur := (S.stairOrder108 f p1 ik f.wide (by omega)).1
  have tip : S.Tip108 a x y 1 e := by
    have w := S.endTip108 (S.flipAxis108 f.toRect108) f.ey
    exact ⟨S.swapTouch108 w.1,fun m n h1 h2 h3 => by
      have := w.2 n m h2 h1 (S.swapTouch108 h3);omega⟩
  have sa := (S.tipAxes108 f tip (by omega) (by omega) f.low).1
  have nd := f.nd
  simp at nd
  have high := t.high
  have ch := S.usesDiff f.hk hv
  have y1 := S.diffMult f.hj.1 hj
  simp only [Point108,Uses,nextMult,zeroMult] at high p1 ch y1
  have := sa c f.hk (S.via (S.add (S.add ch y1)
    (S.diffMult f.ha.1 (Nat.le_of_lt ur))) (by omega))
  omega

end P20.NS
