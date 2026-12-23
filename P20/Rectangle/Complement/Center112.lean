module

public import P20.Rectangle.Complement.Fix112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem pos112 (D : S.Double112 a b x y c k l k e n m R V T W) :
    l+1≤e+n ∧ e+n≤l+2 := by
  have f := D.f
  have g := D.g
  have := f.wide
  have := f.tall
  have := g.wide
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have hn := (S.endRange108 g.toRect108 g.dx).2
  have use : S.Touch108 b x y 1 n := by simpa [Touch108,Int.add_comm] using g.dx.1
  rw [S.threshold108 D.asym f D.fl (by omega) (by omega) (by omega) hn] at use
  have no : ¬ S.Touch108 b x y 1 (n-1) := fun p0 =>
    g.dx.2 (n-1) (by omega) (by simpa [Touch108,Int.add_comm] using p0)
  rw [S.threshold108 D.asym f D.fl (by omega) (by omega) (by omega) (by omega)] at no
  constructor
  · omega
  by_cases lt : l+2<e+n
  · exact (no (.inr (.inr ⟨by omega,by omega,.inr (.inl (by omega))⟩))).elim
  omega

theorem centerPos112 (E : S.Center112 a b x y c p k l e n m R V T W r v t w j) :
    e+n=l+1 ∧ m=k := by
  have f := E.f
  have g := E.g
  have := f.wide
  have := g.wide
  have := S.pos112 E.toDouble112
  have jy := S.fixJ112 E
  have d0 := S.diagonal108 (S.flipAxis108 f.toRect108) f.ey g.ey
  by_cases s0 : e+n=l+1
  · omega
  have hn := (S.endRange108 g.toRect108 g.dx).2
  have no : ¬ S.Touch108 b x y 1 (n-1) := fun p0 =>
    g.dx.2 (n-1) (by omega) (by simpa [Touch108,Int.add_comm] using p0)
  have hp : S.P (mult x (k-1)+mult y (e-1)-a) := by
    apply Classical.byContradiction
    intro u0
    exact no ((S.threshold108 E.asym f E.fl (by omega) (by omega) (by omega)
      (by omega)).mpr (.inr (.inr ⟨by omega,by omega,.inr (.inr u0)⟩)))
  obtain ⟨eq,_,_,_,h,high,_⟩ := S.eta108 E.asym f g hp
  have := S.stairUnique108 f E.high high (by omega) f.wide f.tall
  have pb := E.pb
  rw [show r=0 by omega,nextMult a,zeroMult] at pb
  have dy := mult_split y (l-1-j) (e-1)
  rw [show l-1-j+(e-1)=l by omega] at dy
  exact (E.hp.1.1.1 (S.via (S.mult_mem f.hi.1 (k-1)) (by omega))).elim

theorem noCenter112 (E : S.Center112 a b x y c p k l e n k R V T W r v t w j) :
    False := by
  have f := E.f
  have := S.fixJ112 E
  have := S.centerPos112 E
  have := E.cap
  have := f.wide
  have := E.pa
  have := E.sum
  have := f.eq
  have pb := E.pb
  rw [show l-1-j=n by omega] at pb
  have nx : ¬ S.Uses (p+c) x := by
    have top := E.top
    have cc := S.usesDiff f.hk (show 0<w by omega)
    simp only [Point108,Uses,nextMult,zeroMult] at top cc pb
    apply S.rev111 E.sum
    exact S.via (S.add (S.add (S.mult_mem f.ha.1 r) f.ha.1)
      (S.add (S.mult_mem f.hx.1 t) cc)) (by omega)
  obtain ⟨s,J,qc⟩ := S.extractxj_ f.toFrame (E.hp.1.1.2 _ f.hk.1 f.hk.2.1)
    E.sp.1.2.2.2 nx (S.noLoop E.hp.1.1 _)
  simp [word5] at qc
  have wd : S.F+a=word5 b a x y c s 0 0 (j+J) (v-1) := by
    have := predMult c (show 0<v by omega)
    simp only [word5,zeroMult,mult_split];omega
  obtain ⟨_,_,jl,pt⟩ := (S.gateWords108 (S.flipRow108 f.toRect108)).mp wd
  rw [Nat.sub_zero] at pt
  have pt' := pointRev108 pt
  have cap := S.cut112 E.g E.high (by omega) (by omega) pt' (by omega) (by omega)
  have h0 := S.bound112 E.g pt' (S.belowSingle (S.diffMult f.hk.1
    (show v-1≤v by omega)) E.pure) E.g.low (by omega) (by omega) cap (by omega) (by omega)
  have top := E.top
  have dy := S.diffMult f.hj.1 (show j+n≤l by omega)
  have dx := S.diffMult f.hi.1 (show 1≤k by omega)
  have dc := S.diffMult f.hk.1 (show v≤w by omega)
  simp only [Point108,nextMult,mult_split,zeroMult] at top dx dy
  exact E.sp.2.2.2.2 (S.via (S.add (S.add dx dy)
    (S.add dc (S.mult_mem f.hx.1 t))) (by omega))

end P20.NS
