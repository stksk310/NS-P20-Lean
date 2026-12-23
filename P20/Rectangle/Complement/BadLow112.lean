module

public import P20.Rectangle.Complement.Fork112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem badLow112 (E : S.Fork112 a b x y c p q k l e n R V T W r v t w)
    (pa : p+a=mult y j+mult c h) (hh : h=W+1)
    (pure : S.Single (mult c h) c) (jl : j<l) : False := by
  have f := E.f
  have g := E.g
  have := E.colors
  have := E.tr
  have := E.en
  have := f.wide
  have := f.tall
  have hn := (S.endRange108 g.toRect108 g.dx).2
  have := S.pos112 E.toDouble112
  have := E.sum
  have := f.eq
  have j0 : l<j+n := by
    by_cases le : j+n≤l
    · have dx := S.diffMult f.hi.1 (show 1≤k by omega)
      have dy := S.diffMult f.hj.1 le
      have top := E.top
      simp only [Point108,nextMult,zeroMult,mult_split] at top dx dy
      exact (E.sp.2.2.2.2 (S.via (S.add (S.add dx dy)
        (S.add (S.diffMult f.hk.1 (show h≤w by omega)) (S.mult_mem f.hx.1 t))) (by omega))).elim
    omega
  have high := E.high
  have dy := S.diffMult f.hj.1 (show j+1≤l by omega)
  simp only [Point108,nextMult,zeroMult] at high dy
  have no : ¬ S.Uses (p+c) b := by
    intro u0
    by_cases lt : h<v
    · have dc := S.usesDiff f.hk lt
      unfold Uses at dc
      exact S.rev111 E.sum u0 (S.via (S.add (S.add dc dy)
        (S.add (S.mult_mem f.ha.1 r) f.ha.1)) (by omega))
    have low := f.low
    have dx := S.diffMult f.hi.1 (show 1≤k by omega)
    have ds := S.diffMult f.hj.1 (show e≤j+1 by omega)
    have da := S.diffMult f.ha.1 (show r+1≤R by omega)
    rw [show h=v by omega] at pa
    simp only [Point108,nextMult,zeroMult] at low dx ds da
    exact E.hp.1.1.1 (S.via (S.add (S.add dx ds) (S.add da (S.mult_mem f.hk.1 V))) (by omega))
  have pos := (S.align112 E.toDuo112 no).2.2
  obtain ⟨r',v',w',ed⟩ := S.makeEdge112 E.toDuo112 pos no
  have pc := ed.pc
  have uy := S.usesDiff f.hj (show 0<min e n-1 by omega)
  have jy := S.usesDiff f.hj (show 0<j by omega)
  simp only [Uses,zeroMult] at uy jy
  obtain ⟨s,I,qy⟩ := S.extractxi_ f.toFrame (E.hq.1.1.2 _ f.hj.1 f.hj.2.1)
    (S.rev111 E.sum (S.via (S.add jy (S.mult_mem f.hk.1 h)) (by omega)))
    (S.noLoop E.hq.1.1 _) (S.rev111 E.sum (S.via
      (S.add (S.mult_mem f.hi.1 (k-1)) uy) (by omega)))
  simp [word5] at qy
  have wd : S.F+a=word5 b a x y c s 0 I (j-1) h := by
    have := predMult y (show 0<j by omega)
    simp only [word5,zeroMult];omega
  obtain ⟨_,ik,jy',pt⟩ := (S.gateWords108 (S.flipRow108 f.toRect108)).mp wd
  have h0 := S.splitPoint112 E pt (by omega) (by omega) pure
  rw [show k-I=1 by omega, show l-(j-1)=n by omega] at pt
  have := S.stairUnique108 g ed.top (pointRev108 pt) hn g.wide g.tall
  rw [show s=0 by omega,zeroMult,show I=k-1 by omega] at qy
  have := predMult x (show 0<k by omega)
  have := S.shortSingle f.xcrit (show k<k+1 by omega) y f.hj
    (S.via (E.hq.1.1.2 _ f.hi.1 f.hi.2.1) (by omega))
  have nd := f.nd
  simp at nd
  omega

end P20.NS
