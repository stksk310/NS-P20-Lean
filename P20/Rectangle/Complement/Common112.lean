module

public import P20.Rectangle.Complement.Zero112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem commonHeight112 (D : S.Duo112 a b x y c p q k l d l l m R V T W)
    (high : Point108 a x y d 1 r v c) (top : Point108 b y x l 1 t w c)
    (pc : S.Uses (p+c) b)
    (pa : p+a=mult x i+mult y j+mult c h) (pure : S.Single (mult c h) c) :
    v≤h ∧ i+d≤k ∧ j+2≤l ∧ (v<h → 2*d+i≤k ∧ 2+j≤l ∧ 2<l) := by
  have f := D.f
  have := f.wide
  have := f.tall
  have := S.colors112 D.toDouble112 high top
  have := f.eq
  obtain ⟨I,J,s,pt,ik,jl⟩ := S.exact112 D pc pa
  have cap := S.cut112 f top (by omega) (by omega) pt (by omega) (by omega)
  obtain ⟨hi,hj,u⟩ := S.touch110 f.toRect108 pt (by omega) (by omega)
  have pos := (S.flatIff108 f D.fl hi hj).mp u
  have lt : J<l := by
    by_cases le : l≤J
    · have := S.bound112 f pt pure f.low (by omega) (by omega) cap hi le
      have dx := S.diffMult f.hi.1 (show i+1≤k by omega)
      have dc := S.diffMult f.hk.1 (show h≤w by omega)
      rw [show j=0 by omega,zeroMult] at pa
      simp only [Point108,nextMult,zeroMult] at dx top
      exact (D.sp.2.2.2.2 (S.via (S.add (S.add dx dc) (S.mult_mem f.hx.1 t)) (by omega))).elim
    omega
  have ge := S.bound112 f pt pure high (by omega) (by omega) cap (by omega) hj
  have rr := (S.stairOrder108 f high (by omega) f.wide f.tall).1
  have aux (z : Nat) (vz : v≤z) (lj : l≤j+1) : S.Uses (mult y j+mult c z) a := by
    have dx := S.diffMult f.hi.1 (show 1≤d by omega)
    have dy := S.diffMult f.hj.1 lj
    have da := S.usesDiff f.ha rr
    have low := f.low
    simp only [Uses,Point108,nextMult,zeroMult] at dx dy da low high
    exact S.via (S.add (S.add dx dy) (S.add (S.add da
      (S.mult_mem f.hk.1 V)) (S.diffMult f.hk.1 vz))) (by omega)
  have j0 : j+2≤l := by
    by_cases le : l≤j+1
    · exact (D.hp.1.1.1 (S.via (S.add (S.mult_mem f.hi.1 i)
        (aux h ge.1 le)) (by omega))).elim
    omega
  refine ⟨ge.1,by omega,j0,?_⟩
  intro gt
  have sub := (S.peel110 f.toRect108 high pt (by omega) hj gt pure).2
  obtain ⟨u1,u2,u3⟩ := S.touch110 f.toRect108 sub (by omega) (by omega)
  have := (S.flatIff108 f D.fl u1 u2).mp u3
  omega

end P20.NS
