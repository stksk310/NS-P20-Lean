module

public import P20.Rectangle.Shapes.EtaPart108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d e m n R V T W i j : Nat}

theorem etaY108 (asym : S.AS)
    (f : S.Stair108 a b x y c k l d e R V)
    (z : S.Stair108 b a y x c l k n m T W)
    (ix : i+d=k+1) (jy : j+e=l+1)
    (hp : S.P (mult x (d-1)+mult y (e-1)-a)) (hq : S.P (mult x i+mult y j-b)) :
    n=j+1 ∧ (d=k ∨ e=2) := by
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have hm := (S.endRange108 (S.flipAxis108 z.toRect108) z.ey).2
  have hn := (S.endRange108 z.toRect108 z.dx).2
  have dd := f.wide
  have ee := f.tall
  have nj : j<n := by
    by_cases h : n≤j
    · have p : S.Touch108 b x y 1 n := by simpa [Touch108,Int.add_comm] using z.dx.1
      exact (hq.1.1 (S.touchUp108 f.hi f.hj p (by omega : 1≤i) h)).elim
    omega
  have mi : i<m := by
    by_cases h : m≤i
    · have p : S.Touch108 b x y m 1 := by simpa [Touch108] using z.ey.1
      exact (hq.1.1 (S.touchUp108 f.hi f.hj p h (by omega : 1≤j))).elim
    omega
  have diag := S.diagonal108 f.toRect108 f.dx z.dx
  suffices n=j+1 by omega
  by_cases h : n=j+1
  · exact h
  have touch : S.Touch108 b x y i (j+1) := by
    unfold Touch108
    rw [nextMult]
    exact S.via (hq.1.2 _ f.hj.1 f.hj.2.1) (by omega)
  have i0 := S.touchBound108 z.toRect108 (S.swapTouch108 touch)
    (by omega) z.dx (by omega)
  have mx : m=i+1 := by
    have edge := S.flatEdge108 asym f z (fun w => hp.1.1 w) hp
    by_cases u : e=l
    · have q := hq.1.2 _ f.hi.1 f.hi.2.1
      rw [show j=1 by omega,nextMult,zeroMult] at q
      have r : ¬i+1<m := fun p => z.ey.2 (i+1) p (by
        dsimp only;rw [nextMult];exact S.via q (by omega))
      omega
    omega
  have tip : S.Tip108 b x y i (j+1) := by
    apply S.forcedTip108 f.hi f.hj touch
    · intro w
      have u : S.Touch108 a x y d 1 := by simpa [Touch108] using f.dx.1
      exact S.rectAvoid108 f.toRect108 u w (by omega) (by omega)
    exact hq.1.1
  obtain ⟨r,v,p,_,v0,_⟩ := S.stairHigh108 f
  obtain ⟨t,U,P,_,_,_⟩ := S.stairHigh108 z
  have vv : V<U := by
    have := S.orient108 f.toRect108 p f.low (pointRev108 z.low) (pointRev108 P)
      hd he dd ee hm hn z.tall z.wide
    omega
  obtain ⟨u,g,w⟩ := S.etaRep108 f z ix jy hp hq
  have t0 := S.noTop108 f z w P vv
  obtain ⟨s,B,q⟩ := S.tipWord108 (S.flipRow108 f.toRect108) tip (by omega) (by omega)
  have tag := (S.stairCompare108 f z p q hd dd ee (by omega) (by omega) mi).2.1 (by omega)
  have o := S.pointOrder108 z.toRect108 P (pointRev108 q) hn (by omega) (by omega) i0
  have bt := S.usesDiff f.hx (show 0<s by omega)
  have cc := S.diffMult f.hk.1 (show V≤B by omega)
  have xx := mult_split x (d-1) i
  rw [show d-1+i=k by omega] at xx
  have eq := f.eq
  simp only [Point108,Uses,nextMult,zeroMult] at q bt
  exact (S.etaPart108 f w (S.via (S.add (S.diffMult f.hj.1 (show j+1≤l by omega))
    (S.add bt cc)) (by rw [nextMult];omega))).elim
end P20.NS
