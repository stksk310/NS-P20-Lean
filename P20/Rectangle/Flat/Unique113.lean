module

public import P20.Rectangle.Flat.Low113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem lowNoY113 (B : S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s) (ii : I=m) (jj : J=1) :
    ¬ S.Uses (q+a) y := by
  intro ay
  have f := B.f
  obtain ⟨j0,i0,hv,_,_,_,qc⟩ := S.low113 B ii jj
  have := B.sum
  have := B.dm
  have := f.eq
  have qb := S.first113 B hv
  rw [show l-j-1=1 by omega,nextMult y,zeroMult] at qb
  have by0 : S.Uses (q+b) y := S.via (S.add (S.mult_mem f.hi.1 (k-i-d))
    (S.mult_mem f.ha.1 (r+1))) (by omega)
  have cy : S.Uses (q+c) y := S.via (S.add (S.mult_mem f.hx.1 T)
    (S.mult_mem f.hi.1 (d-1-i))) (by omega)
  have pure : S.Single (p+y) x := by
    intro z0 hz uz
    rcases f.gen _ hz with h0|h0|h0|h0|h0 <;> subst z0
    · rfl
    · exact (S.rev111 (S.flip113 B.toLevel113).sum ay uz).elim
    · exact (S.rev111 (S.flip113 B.toLevel113).sum by0 uz).elim
    · exact (S.noLoop B.hp.1.1 _ uz).elim
    exact (S.rev111 (S.flip113 B.toLevel113).sum cy uz).elim
  obtain ⟨u,eq⟩ := S.onlyMult (B.hp.1.1.2 _ f.hj.1 f.hj.2.1) pure
  by_cases le : k≤u
  · exact f.yb.1.1 (S.via (S.add (S.diffMult f.hi.1 le) ay) (by omega))
  have nd := f.nd
  simp at nd
  have := S.shortSingle f.xcrit (show u+1<k+1 by omega) y f.hj
    (by unfold Uses;rw [nextMult];exact S.via (B.hp.1.1.2 _ f.hi.1 f.hi.2.1) (by omega))
  omega

theorem lowNoX113 (B : S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s) (ii : I=m) (jj : J=1) (dm : d≤m) :
    ¬ S.Uses (p+c) x := by
  intro cx
  have f := B.f
  obtain ⟨j0,i0,hv,_,_,py,qc⟩ := S.low113 B ii jj
  have := f.wide
  have := B.ll
  have := B.pa
  have := B.sum
  have ux := S.usesDiff f.hi (show 0<i by omega)
  simp only [Uses,zeroMult] at ux
  have ax : S.Uses (p+a) x := S.via (S.add (S.add ux (S.mult_mem f.hj.1 j))
    (S.mult_mem f.hk.1 h)) (by omega)
  have pure : S.Single (q+x) b := by
    intro z0 hz uz
    rcases f.gen _ hz with h0|h0|h0|h0|h0 <;> subst z0
    · exact (S.noLoop B.hq.1.1 _ uz).elim
    · exact (S.rev111 B.sum ax uz).elim
    · rfl
    · exact (S.rev111 B.sum py uz).elim
    exact (S.rev111 B.sum cx uz).elim
  obtain ⟨u,eq⟩ := S.onlyMult (B.hq.1.1.2 _ f.hi.1 f.hi.2.1) pure
  rw [show d-1-i=0 by omega,zeroMult] at qc
  by_cases le : T≤u
  · apply S.clean112 B.toDouble112 (i:=1) (j:=1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    simp only [Uses,nextMult,zeroMult]
    exact S.via (S.diffMult f.hx.1 le) (by omega)
  have nd := f.nd
  simp at nd
  have db := S.diffMult f.hx.1 (show u+1≤T by omega)
  rw [nextMult] at db
  have := S.pureLow112 B.g x f.hi (S.via (S.add db
    (B.hq.1.1.2 _ f.hx.1 f.hx.2.1)) (by omega))
  omega

end P20.NS
