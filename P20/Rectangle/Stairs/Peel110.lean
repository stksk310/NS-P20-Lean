module

public import P20.Rectangle.Stairs.Close110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}
variable {R V T W r s H t B D Z U : Nat}

theorem peel110 (f : S.Rect108 a b x y c k l)
    (p0 : Point108 a x y i j r v c) (p1 : Point108 a x y I J s h c)
    (ix : i≤I) (jy : j≤J) (vh : v<h) (pure : S.Single (mult c h) c) :
    r<s ∧ Point108 a x y (I-i) (J-j) (s-r-1) (h-v) c := by
  have nd := f.nd
  simp at nd
  unfold Point108 at p0 p1 ⊢
  have ax := S.diffMult f.hi.1 ix
  have ay := S.diffMult f.hj.1 jy
  have lt : r<s := by
    by_cases g : s≤r
    · have z := S.belowSingle (S.via (S.mult_mem f.hk.1 v)
        (show mult c v=mult c h-(mult c h-mult c v) by omega)) pure
      have eq := S.add (S.add ax ay) (S.diffMult f.ha.1 (show s+1≤r+1 by omega))
      have pos := strictMult f.hk.2.1 vh
      by_cases a0 : i<I
      · have u := S.usesDiff f.hi a0
        unfold Uses at u
        have := z x f.hi (S.via (S.add (S.add u ay)
          (S.diffMult f.ha.1 (show s+1≤r+1 by omega))) (by omega))
        omega
      by_cases b0 : j<J
      · have u := S.usesDiff f.hj b0
        unfold Uses at u
        have := z y f.hj (S.via (S.add (S.add ax u)
          (S.diffMult f.ha.1 (show s+1≤r+1 by omega))) (by omega))
        omega
      have := show i=I by omega
      have := show j=J by omega
      subst I J
      by_cases c0 : s<r
      · have u := S.usesDiff f.ha (show s+1<r+1 by omega)
        have := z a f.ha (by unfold Uses at *;exact S.via u (by omega))
        omega
      have := show s=r by omega
      subst s
      omega
    omega
  refine ⟨lt,?_⟩
  have diff (w : Int) {m n : Nat} (h0 : n≤m) : mult w (m-n)+mult w n=mult w m := by
    rw [←mult_split,Nat.sub_add_cancel h0]
  rw [show s-r-1+1=s-r by omega]
  rw [nextMult] at p0 p1
  have := diff x ix
  have := diff y jy
  have := diff a (Nat.le_of_lt lt)
  have := diff c (Nat.le_of_lt vh)
  omega

theorem touch110 (f : S.Rect108 a b x y c k l)
    (p0 : Point108 a x y i j r v c) (ix : i≤k) (jy : j≤l) :
    1≤i ∧ 1≤j ∧ S.Touch108 a x y i j := by
  have nd := f.nd
  simp at nd
  unfold Point108 at p0
  rw [nextMult] at p0
  have u : S.Touch108 a x y i j := S.via (S.add (S.mult_mem f.ha.1 r)
    (S.mult_mem f.hk.1 v)) (by omega)
  refine ⟨?_,?_,u⟩
  · by_cases h0 : i=0
    · simp only [Touch108,h0,zeroMult,Int.zero_add] at u
      have := S.shortSingle f.ycrit (show j<l+1 by omega) _ f.ha u
      omega
    omega
  by_cases h0 : j=0
  · simp only [Touch108,h0,zeroMult,Int.add_zero] at u
    have := S.shortSingle f.xcrit (show i<k+1 by omega) _ f.ha u
    omega
  omega

end P20.NS
