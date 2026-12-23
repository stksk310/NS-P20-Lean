module

public import P20.Rectangle.Steps.Force111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem isA111 (t : S.Tip111 a b x y c p q k l d i j R V T W v) :
    p+b=mult x k := by
  have f := t.f
  obtain ⟨m,n,w⟩ := S.forceXY111 t
  obtain ⟨pc,qa,pa,px⟩ := S.tipEq111 t
  have := t.sum
  have := f.eq
  have nd := f.nd
  simp at nd
  rcases S.xyLow111 t.toRise111 t.hp t.hq t.sum w with eq|eq|eq
  · exact eq
  · have := S.usesDiff f.hk (show 0<v by have := t.cap;omega)
    simp only [Uses,zeroMult] at this
    have high := t.high
    simp only [Point108,nextMult,zeroMult] at high
    have hd := (S.endRange108 f.toRect108 f.dx).2
    exact (S.rev111 t.sum (a:=c) (b:=y)
      (S.via (S.add (S.mult_mem f.hi.1 (d-1)) (S.mult_mem f.ha.1 (R-1))) (by omega))
      (S.via (S.add this (S.diffMult f.hi.1 hd)) (by omega))).elim
  have top := t.top
  have high := t.high
  have ex := mult_split x i d
  rw [t.ix,nextMult] at ex
  simp only [Point108,nextMult,zeroMult] at top high
  have := S.shortSingle f.xcrit (show k<k+1 by omega) c f.hk (S.via pa (by omega))
  omega

theorem pivot111 (t : S.Tip111 a b x y c p q k l d i j R V T W v) :
    R=1 ∧ mult x i+c=y+b := by
  have f := t.f
  have pb := S.isA111 t
  have pc := (S.tipEq111 t).1
  have := (S.mini111 t.toRise111).1
  have := f.wide
  have := t.ix
  have := t.jy
  have := t.cap
  have ex := mult_split x i (d-1)
  rw [show i+(d-1)=k by omega] at ex
  have r0 : R-1=0 := by
    by_cases h : 0<R-1
    · have use := S.usesDiff f.ha h
      simp only [Uses,zeroMult] at use
      have top := t.top
      rw [show j+1=l by omega] at top
      simp only [Point108,nextMult,zeroMult] at top
      have := f.eq
      have x0 := S.diffMult f.hi.1 (show i+1≤k by omega)
      have c0 := S.diffMult f.hk.1 (show 1≤v by omega)
      simp only [nextMult,zeroMult] at x0 c0
      exact (S.gap (S.via (S.add (S.add x0 c0)
        (S.add use (S.add f.hj.1 f.hx.1))) (by omega))).elim
    omega
  rw [r0,zeroMult] at pc
  exact ⟨by omega,by omega⟩

theorem rigid111 (t : S.Tip111 a b x y c p q k l d i j R V T W v) :
    R=1 ∧ V=0 ∧ mult x i+c=y+b ∧ mult x k-a+c=mult y l ∧ x+y+y=a+a := by
  obtain ⟨r0,eq⟩ := S.pivot111 t
  have f := t.f
  have := f.wide
  have := t.ix
  have := t.jy
  have := t.cap
  have top := t.top
  have w : Point108 b x y (i+1) j 1 (v-1) c := by
    have := predMult c (show 0<v by omega)
    simp only [Point108,nextMult,zeroMult] at top ⊢
    omega
  have lim := S.pointPressure108 f.toRect108 t.high f.low w (by omega) f.wide
    (by omega) (by omega)
  have v0 : V=0 := by omega
  have qa := (S.tipEq111 t).2.1
  have := S.isA111 t
  have := t.sum
  have := f.eq
  have low := f.low
  simp only [r0,v0,Point108,nextMult,zeroMult,Nat.sub_self] at qa low
  exact ⟨r0,v0,eq,by omega,by omega⟩

end P20.NS
