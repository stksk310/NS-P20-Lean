module

public import P20.Rectangle.Steps.Rise111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}
theorem replacePart111 (f : S.Rect108 a b x y c k l)
    (q0 : Point108 b x y 1 d t H c)
    (hd : d≤l) (ok : S.Uses (mult x (i+1)+mult c (V+1)) b) (le : i+2≤k) (vh : V<H) :
    ∃ I J s h, Point108 b x y I J s h c ∧ I≤i+2 ∧ I≤k ∧ J≤d ∧
      H≤h+V+1 ∧ h<H := by
  have nd := f.nd
  simp at nd
  obtain ⟨A,B,X,Y,C,eq⟩ := S.factor5 f.toFrame ok
  unfold word5 at eq
  have lim : C<V+1 := by
    apply Nat.lt_of_not_ge
    intro ge
    have := S.shortSingle f.xcrit (show i+1<k+1 by omega) b f.hx
      (S.via (S.add (S.add (S.add (S.add (S.mult_mem f.ha.1 A)
      (S.mult_mem f.hx.1 B)) (S.mult_mem f.hi.1 X)) (S.mult_mem f.hj.1 Y))
      (S.diffMult f.hk.1 ge)) (by omega))
    omega
  have wd : S.F+a=word5 b a x y c (t+B+1) A (X+(k-(i+2))) (Y+(l-d)) (C+(H-(V+1))) := by
    have ey := mult_split y (l-d) d
    rw [Nat.sub_add_cancel hd] at ey
    have e0 := f.eq
    have e1 := mult_split x (k-(i+2)) (i+2)
    rw [Nat.sub_add_cancel le,nextMult x (i+1)] at e1
    have e2 := mult_split c (H-(V+1)) (V+1)
    rw [Nat.sub_add_cancel vh] at e2
    unfold Point108 at q0
    rw [nextMult b,nextMult x,zeroMult] at q0
    unfold word5
    rw [nextMult b,mult_split b,mult_split x,mult_split y,mult_split c]
    omega
  obtain ⟨_,u,w,t0⟩ := (S.gateWords108 (S.flipRow108 f)).mp wd
  exact ⟨_,_,_,_,t0,by omega,by omega,by omega,by omega,by omega⟩


theorem gapY111 (t : S.Rise111 a b x y c k l d e i j R V T W v)
    (ne : e≤n) (wz : W<z) : ¬ S.mem (S.F+a-mult y n-mult c z) := by
  intro ok
  have f := t.f
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have ix := t.ix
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
    (S.mini111 t).1 (by omega)
  have p2 := (S.peel110 fr (pointRev108 g.low) p1 le hj (by omega)
    (S.belowSingle (S.diffMult f.hk.1 (by omega)) (S.mini111 t).2.2)).2
  have := S.touch110 fr p2 (by omega) (by omega)
  omega

theorem noY111 (t : S.Rise111 a b x y c k l d e i j R V T W v)
    (ne : e≤n) (nl : n<l) (lt : n+1<e+e) (zp : 0<z) (vz : V+z<v) :
    ¬ S.Uses (mult y n+mult c z) a := by
  intro ok
  have f := t.f
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have ix := t.ix
  have := f.tall
  have := f.wide
  have ne0 : n-1+1=n := by omega
  obtain ⟨J,I,u,h,p0,lim,le,ik,lo,hv⟩ := S.replacePart111 t.g.toRect108
    (pointRev108 t.high) hd (i:=n-1) (V:=z-1) (by
      rwa [ne0,show z-1+1=z by omega]) (by omega) (by omega)
  have p1 := pointRev108 p0
  obtain ⟨hi,hj,use⟩ := S.touch110 f.toRect108 p1 (by omega) le
  have cap := (S.flatIff108 f t.flat hi hj).mp use
  have pure := (S.mini111 t).2.2
  by_cases q0 : e≤J
  · have p2 := (S.peel110 f.toRect108 f.low p1 hi q0 (by omega)
      (S.belowSingle (S.diffMult f.hk.1 (by omega)) pure)).2
    obtain ⟨h0,h1,q1⟩ := S.touch110 f.toRect108 p2 (by omega) (by omega)
    have := (S.flatIff108 f t.flat h0 h1).mp q1
    omega
  have ik0 : I=d := by omega
  subst I
  have ur := (S.stairOrder108 f p1 hd f.wide (by omega)).1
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
