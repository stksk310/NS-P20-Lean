module

public import P20.Rectangle.Flat.Block113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem highOnly113 (B : S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s) (eq : J=l) :
    j=0 ∧ h=w+1 ∧ I=1 ∧ i+1<m ∧ S.Uses (q+c) x := by
  have f := B.f
  have := B.lim
  have := B.ik
  have := B.dm
  have := f.wide
  have := B.tw
  have := f.eq
  have top := B.top
  have pa := B.pa
  have pt := B.pt
  subst J
  have hi := (S.touch110 (S.flipRow108 f.toRect108) pt (by omega) (by omega)).1
  rw [show j=0 by omega,zeroMult] at pa
  have wh : w<h := by
    apply Nat.lt_of_not_ge
    intro le
    have dx := S.diffMult f.hi.1 (show i+1≤k by omega)
    simp only [Point108,nextMult,zeroMult] at top dx
    exact B.sp.2.2.2.2 (S.via (S.add (S.add dx (S.mult_mem f.hx.1 t))
      (S.diffMult f.hk.1 le)) (by omega))
  have hv : h-1=w := by
    by_cases gt : w<h-1
    · have fr := S.flipRow108 f.toRect108
      have sub := (S.peel110 fr (pointRev108 top) pt hi (by omega) gt
        (S.belowSingle (S.diffMult f.hk.1 (by omega)) B.pure)).2
      have := S.touch110 fr sub (by omega) (by omega)
      omega
    omega
  rw [hv] at pt
  have low := B.g.low
  have nd := f.nd
  simp at nd
  simp only [Point108,nextMult,zeroMult] at top pt low
  have ix : I=1 := by
    by_cases le : s≤t
    · by_cases gt : 1<I
      · have := strictMult f.hi.2.1 gt
        simp only [nextMult,zeroMult] at this
        have := S.pos (S.diffMult f.hx.1 le)
        omega
      omega
    have ub := S.usesDiff f.hx (show t<s by omega)
    unfold Uses at ub
    have := S.shortSingle f.xcrit (show I<k+1 by omega) b f.hx
      (S.via (S.add f.hi.1 ub) (by omega))
    omega
  have im : i+1<m := by
    by_cases sm : i+1=m
    · rw [←sm,nextMult] at low
      have ub := S.usesDiff f.hx B.tw
      unfold Uses at ub
      have dy := S.diffMult f.hj.1 (show 1≤l by have := B.ll;omega)
      simp only [nextMult,zeroMult] at dy
      exact (B.sp.1.1 (S.via (S.add (S.add ub dy) (S.add (S.mult_mem f.hk.1 W)
        (S.diffMult f.hk.1 (Nat.le_of_lt wh)))) (by omega))).elim
    omega
  have qc := B.word
  have ux := S.usesDiff f.hi (show 0<k-i-I by omega)
  simp only [Uses,zeroMult] at ux
  exact ⟨by omega,by omega,ix,im,S.via (S.add (S.add (S.mult_mem f.hx.1 s) ux)
    (S.mult_mem f.hj.1 (l-j-l))) (by omega)⟩

end P20.NS
