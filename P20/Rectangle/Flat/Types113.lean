module

public import P20.Rectangle.Flat.Top113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem kind113 (B : S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s) :
    (J=l ∧ v<h ∧ j=0 ∧ h=w+1 ∧ I=1 ∧ S.Uses (q+c) x) ∨
    (J<l ∧ h=v ∧ m≤I ∧ (I=m ∧ J=1 ∧ s=T ∧ v=W+1 ∨ 2*m≤I)) := by
  have f := B.f
  have := B.dm
  have := B.lim
  have := B.vh
  have := B.color
  have := B.step
  have pt := B.pt
  have fr := S.flipRow108 f.toRect108
  obtain ⟨hi,hj,ok⟩ := S.touch110 fr pt (by omega) (by omega)
  by_cases eq : J=l
  · obtain ⟨j0,h0,i0,im,cx⟩ := S.highOnly113 B eq
    by_cases hv : h=v
    · have qb := S.first113 B hv
      have ux := S.usesDiff f.hi (show 0<k-i-d by omega)
      simp only [Uses,zeroMult] at ux
      exact (S.separate113 B.toLevel113 (S.via (S.add (S.add ux
        (S.mult_mem f.hj.1 (l-j-1))) (S.mult_mem f.ha.1 (r+1))) (by omega)) cx).elim
    exact .inl ⟨eq,by omega,j0,h0,i0,cx⟩
  have := (S.flatIff108 B.g B.gl hj hi).mp (S.swapTouch108 ok)
  have mi : m≤I := by omega
  right
  have two : I=m ∧ J=1 ∧ s=T ∧ h=W+1 ∨ 2*m≤I := by
    by_cases gt : W<h-1
    · have sub := (S.peel110 fr (pointRev108 B.g.low) pt mi hj gt
        (S.belowSingle (S.diffMult f.hk.1 (by omega)) B.pure)).2
      obtain ⟨h1,h2,h3⟩ := S.touch110 fr sub (by omega) (by omega)
      have := (S.flatIff108 B.g B.gl h2 h1).mp (S.swapTouch108 h3)
      omega
    rw [show h-1=W by omega] at pt
    have low := B.g.low
    simp only [Point108,nextMult,zeroMult] at pt low
    by_cases ts : T<s
    · have ub := S.usesDiff f.hx ts
      unfold Uses at ub
      have diff (z : Int) {u v : Nat} (le : v≤u) : mult z (u-v)+mult z v=mult z u := by
        rw [←mult_split,Nat.sub_add_cancel le]
      have dx := diff x mi
      have dy := diff y hj
      simp only [nextMult,zeroMult] at dy
      have sub : S.Touch108 b x y (I-m) (J-1) := S.via ub (by omega)
      have pos := S.touch110 fr (show Point108 b x y (I-m) (J-1) (s-T-1) 0 c by
        have := predMult b (show 0<s-T by omega)
        have := diff b (Nat.le_of_lt ts)
        simp only [Point108,nextMult,zeroMult];omega) (by omega) (by omega)
      have := (S.flatIff108 B.g B.gl pos.2.1 pos.1).mp (S.swapTouch108 sub)
      omega
    have dx := S.pos (S.diffMult f.hi.1 mi)
    have dy := S.pos (S.diffMult f.hj.1 hj)
    simp only [nextMult,zeroMult] at dy
    have db := S.pos (S.diffMult f.hx.1 (show s≤T by omega))
    have ii : I=m := by
      by_cases lt : m<I
      · have := strictMult f.hi.2.1 lt;omega
      omega
    have jj : J=1 := by
      by_cases lt : 1<J
      · have := strictMult f.hj.2.1 lt
        simp only [nextMult,zeroMult] at this
        omega
      omega
    have ss : s=T := by
      by_cases lt : s<T
      · have := strictMult f.hx.2.1 lt;omega
      omega
    omega
  omega

end P20.NS
