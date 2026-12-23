module

public import P20.Rectangle.Complement.Exception112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem bond112 (D : S.Duo112 a b x y c p q k l 2 2 l k R V T W)
    (high : Point108 a x y 2 1 0 v c) (top : Point108 b y x l 1 0 v c)
    (pc : S.Uses (p+c) b) (qc : S.Uses (q+c) b) :
    ∃ j, j<l ∧ p+a=mult y j+mult c v ∧
      q+b=mult x (k-2)+mult y (l-1-j)+a := by
  have f := D.f
  have := D.g.tall
  have := S.colors112 D.toDouble112 high top
  have := D.sum
  have := f.eq
  obtain ⟨i,j,h,eq,hh,pure⟩ := S.cleanBlock112 f.toFrame D.hp.1.1 D.sp.1.1
    D.sp.1.2.1 D.sp.2.1
  obtain ⟨s,I,J,qc0,hs⟩ := S.extractxij_x f.toFrame qc D.sq.1.2.2.2 (S.noLoop D.hq.1.1 _)
  simp [word5] at qc0
  have wd : S.F+a=word5 b a x y c s 0 (I+i) (J+j) (h-1) := by
    have := predMult c hh
    simp only [word5,zeroMult,mult_split];omega
  obtain ⟨_,ik,jl,pt⟩ := (S.gateWords108 (S.flipRow108 f.toRect108)).mp wd
  have lim := S.touch110 (S.flipRow108 f.toRect108) pt (by omega) (by omega)
  have := S.specialPoint112 D.toDouble112 high top pt (by omega) (by omega) hs
    (S.belowSingle (S.diffMult f.hk.1 (by omega)) pure)
  rw [show i=0 by omega,zeroMult,Int.zero_add] at eq
  have dx := mult_split x (k-2) 2
  rw [Nat.sub_add_cancel (by omega)] at dx
  have dy := mult_split y (l-1-j) j
  rw [Nat.sub_add_cancel (by omega)] at dy
  have := predMult y (show 0<l by omega)
  simp only [Point108,nextMult,zeroMult] at high dx
  by_cases lt : h<v
  · have dc := S.usesDiff f.hk lt
    unfold Uses at dc
    exact (S.rev111 D.sum pc (S.via (S.add (S.add (S.mult_mem f.hi.1 (k-2))
      (S.mult_mem f.hj.1 (l-1-j))) (S.add f.ha.1 dc)) (by omega))).elim
  rw [show h=v by omega] at eq
  exact ⟨j,by omega,eq,by omega⟩

end P20.NS
