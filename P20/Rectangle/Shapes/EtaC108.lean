module

public import P20.Rectangle.Shapes.EtaX108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q : Int} {k l d e m n R V T W i j h g : Nat}

theorem etaMixed108 (f : S.Stair108 a b x y c k l d e R V)
    (z : S.Stair108 b a y x c l k n m T W)
    (ix : i+d=k+1) (jy : j+e=l+1)
    (eq : mult x i+mult y j-b+c=mult y h+mult a g) : j≤h ∧ g=0 := by
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have hm := (S.endRange108 (S.flipAxis108 z.toRect108) z.ey).2
  have hn := (S.endRange108 z.toRect108 z.dx).2
  have := f.wide
  have := f.tall
  obtain ⟨r,v,A,_,v0,_⟩ := S.stairHigh108 f
  obtain ⟨t,U,B,tt,U0,_⟩ := S.stairHigh108 z
  have D := f.eq
  have low := f.low
  have right := z.low
  have X := mult_split x i d
  rw [ix] at X
  simp only [Point108,nextMult,zeroMult] at A B low right X
  have x1 := S.diffMult f.hi.1 (show 1≤i by omega)
  simp only [nextMult,zeroMult] at x1
  by_cases p : h<j
  · by_cases y0 : g≤R
    · have bt := S.usesDiff f.hx (show 0<T by omega)
      simp only [Uses,zeroMult] at bt
      have yh := S.diffMult f.hj.1 (show h+e+1≤l+j by omega)
      simp only [mult_split,nextMult,zeroMult] at yh
      have rest := S.add (S.add (S.diffMult f.hi.1 hm) x1)
        (S.add yh (S.add bt (S.add (S.diffMult f.ha.1 y0)
          (S.add (S.mult_mem f.hk.1 W) (S.add (S.mult_mem f.hk.1 V) f.hk.1)))))
      exact (S.gap (S.via rest (by omega))).elim
    have yh := S.diffMult f.hj.1 (show j+1≤l+h+e by omega)
    have ag := S.diffMult f.ha.1 (show R+1≤g by omega)
    have cv := S.diffMult f.hk.1 (show V+1≤v by omega)
    simp only [mult_split,nextMult,zeroMult] at yh ag cv
    have rest := S.add yh (S.add (S.mult_mem f.ha.1 r) (S.add ag cv))
    exact (S.gap (S.via rest (by omega))).elim
  refine ⟨by omega,?_⟩
  by_cases a0 : g=0
  · exact a0
  have x0 := S.diffMult f.hi.1 (show i+1≤k by omega)
  have cc := S.usesDiff f.hk (show 0<U by omega)
  have ag := S.usesDiff f.ha (show 0<g by omega)
  simp only [Uses,nextMult,zeroMult] at x0 cc ag
  have rest := S.add (S.add x0 (S.diffMult f.hj.1 hn))
    (S.add (S.diffMult f.hj.1 (Nat.le_of_not_lt p))
      (S.add (S.mult_mem f.hx.1 (t+1)) (S.add cc ag)))
  rw [nextMult] at rest
  exact (S.gap (S.via rest (by omega))).elim

theorem etaC108 (f : S.Stair108 a b x y c k l d e R V)
    (z : S.Stair108 b a y x c l k n m T W)
    (ix : i+d=k+1) (jy : j+e=l+1)
    (pa : p=mult x (d-1)+mult y (e-1)-a) (qb : q=mult x i+mult y j-b)
    (hq : S.P q) (sum : p+q=S.F) : ¬ S.Uses (p+b) c := by
  intro use
  have no := S.opposite sum use
  obtain ⟨r,v,h,_,v0,_⟩ := S.stairHigh108 f
  have px : S.Uses (p+x) c := by
    have y0 := S.diffMult f.hj.1 (show 1≤e-1 by have := f.tall;omega)
    have c0 := S.usesDiff f.hk (show 0<v by omega)
    have := predMult x (show 0<d by have := f.wide;omega)
    simp only [Point108,Uses,nextMult,zeroMult] at y0 c0 h
    unfold Uses
    exact S.via (S.add y0 (S.add c0 (S.mult_mem f.ha.1 r))) (by omega)
  obtain ⟨g,u,w⟩ := S.extractaj_ f.toFrame (hq.1.2 _ f.hk.1 f.hk.2.1)
    no (S.opposite sum px) (S.noLoop hq.1 _)
  simp only [word5,zeroMult] at w
  have Q := (S.etaMixed108 f z ix jy (h:=u) (g:=g) (by omega)).2
  rw [Q,zeroMult] at w
  have le : u≤l := S.untilCrit f.hj (n:=l)
    (by unfold Uses;rw [nextMult];exact S.via (f.yb.1.2 _ f.hj.1 f.hj.2.1) (by omega))
    no (S.via S.zero (by omega))
  by_cases d0 : u<l
  · have := S.shortSingle f.ycrit (show u+1<l+1 by omega) _ f.hk
      (by unfold Uses;rw [nextMult];exact S.via (hq.1.2 _ f.hj.1 f.hj.2.1) (by omega))
    have nd := f.nd
    simp at nd;omega
  rw [show u=l by omega] at w
  have := f.eq
  unfold Uses at use
  exact f.xa.1.1 (S.via use (by omega))
end P20.NS
