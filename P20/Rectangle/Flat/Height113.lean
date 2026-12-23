module

public import P20.Rectangle.Flat.Side113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem leftPure113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w) (dm : d≤m) : p+a=mult c (w+1) := by
  obtain ⟨i,pa,pure,cx,_,lim⟩ := S.left113 E dm
  have f := E.f
  have := E.dm
  have := E.color
  have := E.sum
  have := S.leftMid113 E dm
  subst q
  by_cases lt : 0<i
  · have ux := S.usesDiff f.hi lt
    simp only [Uses,zeroMult] at ux
    have ax : S.Uses (p+a) x := S.via (S.add ux (S.mult_mem f.hk.1 (w+1))) (by omega)
    obtain ⟨s,J,px⟩ := S.extractxj_ f.toFrame (E.hp.1.1.2 _ f.hi.1 f.hi.2.1)
      (S.rev111 E.sum ax) (S.noLoop E.hp.1.1 _) (S.rev111 E.sum cx)
    simp [word5] at px
    have wd : S.F+a=word5 b a x y c s 0 (i-1) J (w+1) := by
      have := predMult x lt
      simp only [word5,zeroMult];omega
    have fr := S.flipRow108 f.toRect108
    obtain ⟨_,ik,jl,pt⟩ := (S.gateWords108 fr).mp wd
    obtain ⟨hi,hj,ok⟩ := S.touch110 fr pt (by omega) (by omega)
    rcases (S.flatIff108 E.g E.gl hj hi).mp (S.swapTouch108 ok) with hl|hm
    · have sub := (S.peel110 fr (pointRev108 E.top) pt hi hl (by omega) pure).2
      have := S.touch110 fr sub (by omega) (by omega)
      omega
    have sub := (S.peel110 fr (pointRev108 E.g.low) pt hm hj (by omega) pure).2
    obtain ⟨h1,h2,h3⟩ := S.touch110 fr sub (by omega) (by omega)
    have := (S.flatIff108 E.g E.gl h2 h1).mp (S.swapTouch108 h3)
    omega
  simpa [show i=0 by omega] using pa

theorem leftB113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w) (dm : d≤m) :
    ∃ s j, q+b=mult a (s+1)+mult y j ∧ 0<j ∧ j<l := by
  obtain ⟨_,_,_,cx,_⟩ := S.left113 E dm
  have f := E.f
  have := E.sum
  have := E.color
  have pa := S.leftPure113 E dm
  obtain ⟨s,j,eq⟩ := S.extractaj_ f.toFrame E.sq.1.2.2.1
    (fun u0 => E.hq.1.1.1 (S.via (S.add u0 f.ha.1) (by omega)))
    (fun u0 => S.separate113 E (S.via (S.add u0 f.ha.1) (by omega)) cx)
    (fun u0 => S.rev111 E.sum E.pc (S.via (S.add u0 f.ha.1) (by omega)))
  simp [word5] at eq
  have wd : S.F+b=word5 a b x y c s 0 0 j (w+1) := by
    simp only [word5,zeroMult];omega
  obtain ⟨_,_,jl,pt⟩ := (S.gateWords108 f.toRect108).mp wd
  have cap := S.cut112 f E.top (by omega) (by omega) pt (by omega) (by omega)
  obtain ⟨hi,hj,_⟩ := S.touch110 f.toRect108 pt (by omega) (by omega)
  obtain ⟨_,_,pure,_⟩ := S.left113 E dm
  refine ⟨s,j,by rw [nextMult];omega,?_,by omega⟩
  by_cases z0 : j=0
  · have := S.bound112 f pt pure f.low (by omega) (by omega) cap hi (by omega)
    omega
  omega

end P20.NS
