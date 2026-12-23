module

public import P20.Rectangle.Complement.PairY112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem noPair112 (E : S.Pair112 a b x y c p k d m R V T W r v t w i) : False := by
  have f := E.f
  have nd := f.nd
  simp at nd
  obtain ⟨s,eq,lt⟩ := S.pairSingle112 E
  have := E.pa
  have da := S.diffMult f.ha.1 (show s+1≤R by omega)
  rw [nextMult] at da
  have := S.pureLow112 f x f.hi (S.via (S.add da
    (S.add (S.mult_mem f.hi.1 i) (S.mult_mem f.hk.1 v))) (by omega))
  omega

theorem smallClosed112 (D : S.Duo112 a b x y c p q k 2 d 2 2 m R V T W)
    (dm : d+m=k+1) (pc : S.Uses (p+c) b) (qc : S.Uses (q+c) b) : False := by
  obtain ⟨r,v,high,rv,_,_⟩ := S.stairHigh108 D.f
  obtain ⟨t,w,top,tw,_,_⟩ := S.stairHigh108 D.g
  obtain ⟨i,pa,lim,pure⟩ := S.pairMid112 D high top pc
  obtain ⟨j,qa,_⟩ := S.pairMid112 (S.mirror112 D) high top qc
  have same : p=q := by
    by_cases le : i≤j
    · exact (S.cap111 D.hq.1.1 D.hp.1.1 (S.via (S.diffMult D.f.hi.1 le) (by omega))).symm
    exact S.cap111 D.hp.1.1 D.hq.1.1 (S.via (S.diffMult D.f.hi.1 (show j≤i by omega)) (by omega))
  subst q
  exact S.noPair112 (show S.Pair112 a b x y c p k d m R V T W r v t w i from
    ⟨D,dm,high,top,rv,tw,pure,pa,lim⟩)

end P20.NS
