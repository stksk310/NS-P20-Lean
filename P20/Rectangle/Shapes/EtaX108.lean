module

public import P20.Rectangle.Shapes.Tip108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d e m n R V T W i j : Nat}

theorem endTip108 (f : S.Rect108 a b x y c k l) (h : S.End108 a x y d) :
    S.Tip108 a x y d 1 := by
  have hd := S.endRange108 f h
  apply S.forcedTip108 f.hi f.hj
  · simpa [Touch108] using h.1
  · intro z
    exact h.2 (d-1) (by omega) (by simpa [Touch108] using z)
  intro w
  simp only [Touch108, Nat.sub_self,zeroMult,Int.add_zero] at w
  have := S.shortSingle f.xcrit (show d<k+1 by omega) _ f.ha w
  have nd := f.nd
  simp at nd
  omega

theorem stairHigh108 (f : S.Stair108 a b x y c k l d e R V) :
    ∃ r v, Point108 a x y d 1 r v c ∧ r<R ∧ V<v ∧ S.Single (mult c v) c := by
  obtain ⟨r,v,p⟩ := S.endWord108 f.toRect108 f.dx
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have u := S.stairOrder108 f p hd f.wide f.tall
  exact ⟨r,v,p,u.1,u.2,(S.tipAxes108 f (S.endTip108 f.toRect108 f.dx) hd
    (by have := f.ll;omega) p).2⟩

theorem etaX108 (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (ix : i+d=k+1) (jy : j+e=l+1)
    (hq : S.P (mult x i+mult y j-b)) :
    S.Uses (mult x i+mult y j-b+x) b := by
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have hm := (S.endRange108 (S.flipAxis108 g.toRect108) g.ey).2
  have dd := f.wide
  have ee := f.tall
  obtain ⟨r,v,p,_,_,one⟩ := S.stairHigh108 f
  obtain ⟨_,_,_,ht,_,_⟩ := S.stairHigh108 g
  have z := pointRev108 g.low
  by_cases b0 : m≤i+1
  · have a0 := S.diffMult f.hi.1 b0
    have b1 := S.diffMult f.hj.1 (show 1≤j by omega)
    have t0 := S.usesDiff f.hx (show 0<T by omega)
    simp only [Point108,Uses,nextMult,zeroMult] at z a0 b1 t0
    unfold Uses
    exact S.via (S.add (S.add a0 b1) (S.add t0 (S.mult_mem f.hk.1 W))) (by omega)
  have lo : 1<j := by
    by_cases t : j=1
    · have h := hq.1.2 _ f.hi.1 f.hi.2.1
      simp only [t,nextMult,zeroMult] at h
      exact (g.ey.2 (i+1) (by omega) (by dsimp only;rw [nextMult];exact S.via h (by omega))).elim
    omega
  have tip : S.Tip108 b x y (i+1) j := by
    apply S.forcedTip108 f.hi f.hj
    · unfold Touch108
      rw [nextMult]
      exact S.via (hq.1.2 _ f.hi.1 f.hi.2.1) (by omega)
    · exact hq.1.1
    intro u
    have h : S.Touch108 a x y 1 e := by simpa [Touch108,Int.add_comm] using f.ey.1
    exact S.rectAvoid108 f.toRect108 h u (by omega) (by omega)
  obtain ⟨s,w,q⟩ := S.tipWord108 (S.flipRow108 f.toRect108) tip (by omega) (by omega)
  have bound := (S.stairCompare108 f g p q hd dd ee (by omega) lo (by omega)).1 (by omega)
  simp only [Point108,nextMult] at q
  by_cases h : s=0
  · rw [h,zeroMult] at q
    have use : S.Uses (mult c (w+1)) x := by
      unfold Uses
      rw [nextMult]
      exact S.via (hq.1.2 _ f.hk.1 f.hk.2.1) (by omega)
    have := (S.belowSingle (S.diffMult f.hk.1 (show w+1≤v by omega)) one) _ f.hi use
    have nd := f.nd
    simp at nd;omega
  have t0 := S.usesDiff f.hx (show 0<s by omega)
  simp only [Uses,zeroMult] at t0
  unfold Uses
  exact S.via (S.add t0 (S.mult_mem f.hk.1 w)) (by omega)
end P20.NS
