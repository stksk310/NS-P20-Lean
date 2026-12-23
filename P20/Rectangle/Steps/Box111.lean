module

public import P20.Rectangle.Steps.Rigid111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

structure Box111 (a b x y c : Int) (k i v : Nat) : Prop
    extends S.Rect108 a b x y c k 3 where
  width : k=i+i+1
  xc : mult x i+c=y+b
  ac : mult x k-a+c=y+y+y
  aa : x+y+y=a+a
  cy : mult c (v+1)=a+x+b
  base : S.F+b=mult x (i-1)+y+y+mult c v

theorem box111 (t : S.Tip111 a b x y c p q k l d i j R V T W v)
    (hk : i+1<k) (hj : 1<j) :
    l=3 ∧ T=2 ∧ S.Box111 a b x y c k i v := by
  have f := t.f
  have := t.ix
  have := t.jy
  have := t.cap
  have := f.wide
  have nd := f.nd
  simp at nd
  obtain ⟨s,h,w,_,_,s0⟩ := S.mid111 t.toRise111 hk hj
  have st := (S.stairOrder108 t.g (pointRev108 w) (by omega) hj hk).1
  obtain ⟨_,v0,xc,ac,aa⟩ := S.rigid111 t
  have high := t.high
  have low := t.g.low
  have ex := mult_split x (i-1) d
  rw [show i-1+d=k by have := (S.endRange108 f.toRect108 f.dx).2;omega] at ex
  have ex' := predMult x (show 0<i by have := (S.endRange108 f.toRect108 f.dx).2;omega)
  rw [show v=W+1+1 by omega] at high
  simp only [Point108,nextMult,zeroMult] at low high
  have bt := S.diffMult f.hx.1 (show 1≤T by omega)
  simp only [nextMult,zeroMult] at bt
  have l0 : l=3 := by
    by_cases le : 4≤l
    · have yy := S.diffMult f.hj.1 le
      simp only [nextMult,zeroMult] at yy
      have := S.shortSingle f.ycrit (show l<l+1 by omega) a f.ha
        (S.via (S.add yy (S.add bt (S.mult_mem f.hi.1 i))) (by omega))
      omega
    omega
  subst l
  simp only [nextMult,zeroMult] at ac
  have tw := mult_split x i i
  have w0 : T=2 := by
    by_cases gt : 2<T
    · have use := S.usesDiff f.hx gt
      simp only [Uses,nextMult,zeroMult] at use
      have := S.shortSingle f.xcrit (show k<k+1 by omega) b f.hx
        (S.via (S.add use (S.add (S.mult_mem f.hi.1 (i+i)) f.hi.1)) (by omega))
      omega
    omega
  rw [w0] at low
  simp only [nextMult,zeroMult] at low
  have width : k=i+i+1 := by
    have eq : mult x k=mult x (i+i+1) := by rw [nextMult];omega
    by_cases lt : k<i+i+1
    · have := strictMult f.hi.2.1 lt;omega
    by_cases gt : i+i+1<k
    · have := strictMult f.hi.2.1 gt;omega
    omega
  have eq := f.eq
  simp only [nextMult,zeroMult] at eq
  have cv := show mult c v=mult c W+c+c by rw [show v=W+1+1 by omega,nextMult,nextMult]
  refine ⟨rfl,w0,f.toRect108,width,xc,by omega,aa,?_,by omega⟩
  rw [nextMult];omega

end P20.NS
