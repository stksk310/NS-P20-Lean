module

public import P20.Rectangle.Complement.Pair112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem pairX112 (E : S.Pair112 a b x y c p k d m R V T W r v t w i) :
    S.Uses (p+c) x := by
  apply Classical.byContradiction
  intro nx
  have f := E.f
  have := E.dm
  have := E.sum
  have := E.pa
  have := f.wide
  have := S.pairRange112 E
  have := S.colors112 E.toDouble112 E.high E.top
  obtain ⟨s,J,eq⟩ := S.extractxj_ f.toFrame (E.hp.1.1.2 _ f.hk.1 f.hk.2.1)
    E.sp.1.2.2.2 nx (S.noLoop E.hp.1.1 _)
  simp [word5] at eq
  have wd : S.F+a=word5 b a x y c s 0 i J (v-1) := by
    have := predMult c (show 0<v by omega)
    simp only [word5,zeroMult];omega
  have fr := S.flipRow108 f.toRect108
  obtain ⟨_,ik,jl,pt⟩ := (S.gateWords108 fr).mp wd
  obtain ⟨hi,hj,ok⟩ := S.touch110 fr pt (by omega) (by omega)
  have pure := S.belowSingle (S.diffMult f.hk.1 (show v-1≤v by omega)) E.pure
  have pos := (S.flatIff108 E.g E.gl hj hi).mp (S.swapTouch108 ok)
  have jj : 2-J=2 := by
    by_cases le : m≤k-i
    · have sub := (S.peel110 fr (pointRev108 E.g.low) pt le hj (by omega) pure).2
      have := S.touch110 fr sub (by omega) (by omega)
      omega
    omega
  rw [jj] at pt
  by_cases lt : w<v-1
  · have sub' := (S.peel110 fr (pointRev108 E.top) pt hi (by omega) lt pure).2
    have := S.touch110 fr sub' (by omega) (by omega)
    omega
  rw [show v-1=w by omega] at pt
  have top := E.top
  have nd := f.nd
  simp at nd
  have ux := S.usesDiff f.hi (show 1<k-i by omega)
  simp only [Uses,Point108,nextMult,zeroMult] at top pt ux
  by_cases le : s≤t
  · have := S.pos ux
    have := f.hi.2.1
    have := S.pos (S.diffMult f.hx.1 le)
    omega
  have ub := S.usesDiff f.hx (show t<s by omega)
  unfold Uses at ub
  have := S.shortSingle f.xcrit (show k-i<k+1 by omega) b f.hx
    (S.via (S.add f.hi.1 ub) (by omega))
  omega

end P20.NS
