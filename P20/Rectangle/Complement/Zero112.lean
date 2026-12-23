module

public import P20.Rectangle.Complement.Bond112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem specialZero112 (D : S.Duo112 a b x y c p q k l 2 2 l k R V T W)
    (high : Point108 a x y 2 1 0 v c) (top : Point108 b y x l 1 0 v c)
    (pc : S.Uses (p+c) b) (qc : S.Uses (q+c) b) :
    p+a=mult c v ∧ q+b=mult x (k-2)+mult y (l-1)+a := by
  obtain ⟨j,jl,pa,qb⟩ := S.bond112 D high top pc qc
  have f := D.f
  have := D.g.tall
  by_cases pos : 0<j
  · have dx := mult_split x (k-2) 2
    rw [Nat.sub_add_cancel (by omega)] at dx
    have dy := mult_split y (l-1-j) j
    rw [Nat.sub_add_cancel (by omega)] at dy
    have := predMult y (show 0<l by omega)
    have uy := S.usesDiff f.hj pos
    simp only [Point108,Uses,nextMult,zeroMult] at high top dx uy
    have := S.shortSingle f.xcrit (show k<k+1 by omega) y f.hj
      (S.via (S.add uy (D.hq.1.1.2 _ f.hi.1 f.hi.2.1)) (by omega))
    have nd := f.nd
    simp at nd
    omega
  simp [show j=0 by omega] at pa qb
  exact ⟨pa,qb⟩

theorem noSpecial112 (D : S.Duo112 a b x y c p q k l d e l k R V T W)
    (dk : d<k) (pc : S.Uses (p+c) b) (qc : S.Uses (q+c) b) : False := by
  obtain ⟨hd,he,v,high,top⟩ := S.special112 D.toDouble112
  subst d e
  obtain ⟨pa,qb⟩ := S.specialZero112 D high top pc qc
  have qa := (S.specialZero112 (S.mirror112 D) high top qc pc).1
  have f := D.f
  have := D.g.wide
  have := predMult y (show 0<l by omega)
  have dx := S.diffMult f.hi.1 (show 1≤k-2 by omega)
  simp only [Point108,nextMult,zeroMult] at top dx
  have := S.atomOnly f.hj a f.ha (S.via (S.add dx f.ha.1) (by omega))
  have nd := f.nd
  simp at nd
  omega

end P20.NS
