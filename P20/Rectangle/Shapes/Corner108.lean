module

public import P20.Rectangle.Shapes.Force108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q : Int} {k l d m n R V T W i j I J t B : Nat}

structure Corner108 (a b x y c p q : Int) (k l R V T W i j I J t B : Nat) : Prop
    extends S.Rect108 a b x y c k l where
  low : Point108 a x y 1 l R V c
  right : Point108 b x y (I+1) 1 T W c
  last : Point108 b x y 1 l t B c
  t0 : 0<t
  tT : t<T
  VB : V<B
  i0 : 1<i
  I0 : 1<I
  j0 : 1<j
  J0 : 1<J
  ix : i+I=k
  jy : j+J=l+2
  pa : p=mult x i+mult y (j-1)-a
  qb : q=mult x I+mult y (J-1)-b
  hp : S.P p
  hq : S.P q
  sum : p+q=S.F
  px : S.Uses (p+x) c
  py : S.Uses (p+y) c

theorem makeCorner108 (asym : S.AS)
    (f : S.Interior108 a b x y c k l d m n R V T W i j I J) :
    ∃ p q t B, S.Corner108 a b x y c p q k l R V T W i j I J t B := by
  obtain ⟨eq,eq',_,ix,jy,hp,hq,t,B,b0,p0,p1,p2⟩ := S.forced108 asym f
  subst d
  subst m
  have A := f.left
  have hd := (S.endRange108 A.toRect108 A.dx).2
  have he := f.A.down
  have i0 := f.i0
  have j0 := f.j0
  have J0 := f.J0
  obtain ⟨r,v,w⟩ := S.tipWord108 A.toRect108 f.A.tip (by omega) (by omega)
  obtain ⟨s,u,z⟩ := S.endWord108 A.toRect108 A.dx
  have v0 := (S.stairOrder108 A w (by omega) i0 he).2
  have u0 := (S.stairOrder108 A z hd (by omega) A.tall).2
  refine ⟨_,_,t,B,A.toRect108,A.low,pointRev108 f.right.low,b0,p0,p1,p2,i0,f.I0,
    j0,J0,ix,jy,rfl,rfl,hp,hq,?_,?_,?_⟩
  · have sum := A.eq
    rw [← ix,← show j-1+(J-1)=l by omega,mult_split,mult_split] at sum
    omega
  · simp only [Point108,nextMult,zeroMult] at z
    have c1 := S.usesDiff A.hk (show 0<u by omega)
    have y1 := S.diffMult A.hj.1 (show 1≤j-1 by omega)
    simp only [Uses,zeroMult,nextMult] at c1 y1
    unfold Uses
    exact S.via (S.add (S.add (S.mult_mem A.ha.1 s) c1) y1) (by omega)
  · simp only [Point108,nextMult] at w
    have c1 := S.usesDiff A.hk (show 0<v by omega)
    simp only [Uses,zeroMult] at c1
    have := predMult y (show 0<j by omega)
    unfold Uses
    exact S.via (S.add (S.mult_mem A.ha.1 r) c1) (by omega)

theorem cornerPower108 (f : S.Corner108 a b x y c p q k l R V T W i j I J t B) :
    S.Uses (mult a (R+1)) b := by
  have h := f.low
  have u := f.last
  unfold Point108 at h u
  rw [nextMult b] at u
  unfold Uses
  exact S.via (S.add (S.mult_mem f.hx.1 t) (S.diffMult f.hk.1 (Nat.le_of_lt f.VB))) (by omega)

theorem cornerX108 (f : S.Corner108 a b x y c p q k l R V T W i j I J t B) :
    S.Uses (q+x) b := by
  have w := f.right
  simp only [Point108,nextMult,zeroMult] at w
  have := f.qb
  have y1 := S.diffMult f.hj.1 (show 1≤J-1 by have := f.J0;omega)
  have b1 := S.usesDiff f.hx (show 0<T by have := f.tT;omega)
  simp only [Uses,nextMult,zeroMult] at y1 b1
  unfold Uses
  exact S.via (S.add (S.add b1 y1) (S.mult_mem f.hk.1 W)) (by omega)

theorem cornerC108 (f : S.Corner108 a b x y c p q k l R V T W i j I J t B) :
    S.Uses (q+c) b := by
  apply Classical.byContradiction
  intro no
  have one : S.Single (q+c) a := by
    intro z hz h
    rcases f.gen _ hz with rfl|rfl|rfl|rfl|rfl
    · exact (S.opposite f.sum f.px h).elim
    · rfl
    · exact (no h).elim
    · exact (S.opposite f.sum f.py h).elim
    · exact (S.noLoop f.hq.1 _ h).elim
  obtain ⟨Q,eq⟩ := S.onlyMult (f.hq.1.2 _ f.hk.1 f.hk.2.1) one
  have le := S.untilCrit f.ha (S.cornerPower108 f) no (m:=Q)
    (by rw [eq,Int.sub_self];exact S.zero)
  have low := f.low
  have r := f.right
  have v := f.eq
  have ix := f.ix
  have qb := f.qb
  have X := S.diffMult f.hi.1 (show I+1≤k by have := f.i0;omega)
  have X' := S.diffMult f.hi.1 (show 1≤I by have := f.I0;omega)
  have Y := S.diffMult f.hj.1 (show 1≤J-1 by have := f.J0;omega)
  have bt := S.usesDiff f.hx (show 0<T by have := f.tT;omega)
  have A := S.diffMult f.ha.1 le
  simp only [Point108,Uses,nextMult,zeroMult] at low r X X' Y bt
  have rest := S.add (S.add X X') (S.add Y (S.add bt (S.add A
    (S.add (S.mult_mem f.hk.1 W) (S.add (S.mult_mem f.hk.1 V) f.hk.1)))))
  exact S.gap (S.via rest (by omega))
end P20.NS
