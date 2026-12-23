module

public import P20.Rectangle.Shapes.EtaY108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d e m n R V T W i j : Nat}

theorem eta108 (asym : S.AS)
    (f : S.Stair108 a b x y c k l d e R V)
    (z : S.Stair108 b a y x c l k n m T W)
    (hp : S.P (mult x (d-1)+mult y (e-1)-a)) :
    mult x (d-1)+mult y (e-1)-a=mult y l-b ∧
    mult x (k+1-d)+mult y (l+1-e)-b=mult x k-a ∧
    n=l+2-e ∧ (d=k ∨ e=2) ∧
    ∃ v, Point108 a x y d 1 0 v c ∧ Point108 b y x n 1 0 v c := by
  let i := k+1-d
  let j := l+1-e
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have := f.wide
  have := f.tall
  have ix : i+d=k+1 := by unfold i;omega
  have jy : j+e=l+1 := by unfold j;omega
  have sum : mult x (d-1)+mult y (e-1)-a+(mult x i+mult y j-b)=S.F := by
    have eq := f.eq
    rw [← show d-1+i=k by omega,← show e-1+j=l by omega,mult_split,mult_split] at eq
    omega
  have hq : S.P (mult x i+mult y j-b) := by
    rw [show mult x i+mult y j-b=S.F-(mult x (d-1)+mult y (e-1)-a) by omega]
    exact S.reflect asym hp
  obtain ⟨n0,edge⟩ := S.etaY108 asym f z ix jy hp hq
  obtain ⟨u,g,w⟩ := S.etaRep108 f z ix jy hp hq
  obtain ⟨r,v,A,_,v0,_⟩ := S.stairHigh108 f
  obtain ⟨t,U,B,_,_,one⟩ := S.stairHigh108 z
  have vv : V<U := by
    have := S.orient108 f.toRect108 A f.low (pointRev108 z.low) (pointRev108 B)
      hd he f.wide f.tall (S.endRange108 (S.flipAxis108 z.toRect108) z.ey).2
      (S.endRange108 z.toRect108 z.dx).2 z.tall z.wide
    omega
  have t0 := S.noTop108 f z w B vv
  subst t
  have rel : mult x (d-1)+mult y (e-1)-a+b+mult c U =
      mult y l+mult a r+mult c v := by
    have xx := predMult x (show 0<d by omega)
    have yy := mult_split y (e-1) n
    rw [show e-1+n=l+1 by omega,nextMult] at yy
    simp only [Point108,nextMult,zeroMult] at A B
    omega
  have le := S.untilCrit f.hj (n:=l) (m:=u)
    (by show S.Uses _ b;unfold Uses;rw [nextMult]
        exact S.via (f.yb.1.2 _ f.hj.1 f.hj.2.1) (by omega))
    (S.noLoop hp.1 b) (S.via (S.mult_mem f.ha.1 g) (by omega))
  have nd := f.nd
  simp at nd
  have uv : U≤v := by
    apply Nat.le_of_not_gt
    intro h
    by_cases h0 : r≤g
    · have uc := S.usesDiff f.hk h
      unfold Uses at uc
      have eq := S.shortSingle f.ycrit (show l<l+1 by omega) _ f.hk
        (S.via (S.add (S.add (S.mult_mem f.hj.1 u) (S.diffMult f.ha.1 (show r≤g by omega))) uc)
          (by omega))
      omega
    have ar := S.usesDiff f.ha (show g<r by omega)
    unfold Uses at ar
    have eq := one _ f.ha (S.via (S.add (S.add (S.diffMult f.hj.1 le) ar)
      (S.mult_mem f.hk.1 v)) (by omega))
    omega
  have eq : mult x (d-1)+mult y (e-1)-a=mult y l-b := by
    apply Classical.byContradiction
    intro h
    exact S.excludes f.yb.1 hp.1 (Ne.symm h) (S.via
      (S.add (S.mult_mem f.ha.1 r) (S.diffMult f.hk.1 uv)) (by omega))
  have ua := S.pos (S.mult_mem f.ha.1 r)
  have uc := S.pos (S.diffMult f.hk.1 uv)
  have r0 : r=0 := by
    by_cases h : r=0
    · exact h
    have := posMult f.ha.2.1 (show 0<r by omega)
    omega
  have e0 : U=v := by
    by_cases h : U=v
    · exact h
    have := strictMult f.hk.2.1 (show U<v by omega)
    omega
  have := f.eq
  subst r
  subst U
  exact ⟨eq,by change mult x i+mult y j-b=_;omega,by omega,edge,v,A,B⟩
end P20.NS
