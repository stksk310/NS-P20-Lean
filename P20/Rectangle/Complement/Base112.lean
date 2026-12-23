module

public import P20.Rectangle.Complement.Stack112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem base112 (E : S.Two112 a b x y c p q k l e R T W r w) :
    ∃ i j s h, i<k ∧ j<l ∧ 0<h ∧ 0<s ∧ S.Single (mult c h) c ∧
    p+a=mult x i+mult c h ∧ q+c=mult b s+mult y j ∧
    Point108 b x y (k-i) (l-j) s (h-1) c := by
  have f := E.f
  have sum := E.sum
  obtain ⟨_,_,_,ny,nx⟩ := S.effect112 E
  obtain ⟨i,J,h,eq,hh,pure⟩ := S.cleanBlock112 f.toFrame E.hp.1.1 E.sp.1.1
    E.sp.1.2.1 E.sp.2.1
  have j0 : J=0 := by
    by_cases h0 : 0<J
    · have use := S.usesDiff f.hj h0
      simp only [Uses,zeroMult] at use
      exact (ny (S.via (S.add (S.add use (S.mult_mem f.hi.1 i))
        (S.mult_mem f.hk.1 h)) (by omega))).elim
    omega
  rw [j0,zeroMult,Int.add_zero] at eq
  obtain ⟨s,j,qc⟩ := S.extractxj_ f.toFrame (E.hq.1.1.2 _ f.hk.1 f.hk.2.1)
    E.sq.1.2.2.2 nx (S.noLoop E.hq.1.1 _)
  simp [word5] at qc
  have wd : S.F+a=word5 b a x y c s 0 i j (h-1) := by
    have := predMult c hh
    simp only [word5,zeroMult];omega
  obtain ⟨_,ik,jl,pt⟩ := (S.gateWords108 (S.flipRow108 f.toRect108)).mp wd
  have sp : 0<s := by
    by_cases z0 : s=0
    · rw [z0,zeroMult,Int.zero_add] at qc
      have nd := f.nd
      simp at nd
      have := S.shortSingle f.ycrit (show j<l+1 by omega) b f.hx (S.via E.qc (by omega))
      omega
    omega
  exact ⟨i,j,s,h,ik,jl,hh,sp,pure,eq,qc,pt⟩

theorem slope112 (E : S.Two112 a b x y c p q k l e R T W r w)
    (ik : i<k) (hh : 0<h) (pure : S.Single (mult c h) c)
    (eq : p+a=mult x i+mult c h)
    (pt : Point108 b x y (k-i) (l-j) s (h-1) c) :
    0<i ∧ l-j=k-i+(k-i) ∧ s+1=k-i ∧ h-1=(k-i)*w := by
  have f := E.f
  have := E.ww
  have := f.wide
  have := f.tall
  have pc := E.pc
  rw [show min e 2-1=1 by omega,nextMult,zeroMult,Int.zero_add] at pc
  rcases S.stack112 E pt (by omega) (by omega)
    (S.belowSingle (S.diffMult f.hk.1 (by omega)) pure) with u0|u0
  · have pure0 := (S.tipAxes108 f (S.endTip108 f.toRect108 f.dx) (by omega)
      (by have := f.ll;omega) E.high).2
    have nd := f.nd
    simp at nd
    have hi := S.diffMult f.hi.1 (show i≤k-1 by omega)
    have hc := S.diffMult f.hk.1 (show h+1≤w+1 by omega)
    rw [nextMult c h] at hc
    have := pure0 a f.ha (S.via (S.add (S.add hi f.hj.1) hc) (by omega))
    omega
  exact ⟨by omega,u0.2⟩

end P20.NS
