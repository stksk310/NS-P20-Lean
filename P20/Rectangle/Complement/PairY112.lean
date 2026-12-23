module

public import P20.Rectangle.Complement.PairX112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem pairY112 (E : S.Pair112 a b x y c p k d m R V T W r v t w i) :
    S.Uses (p+y) x ∧ p+b=mult x (k-(d+i))+y+mult a (r+1) ∧ d+i<k := by
  have f := E.f
  have := E.rv
  have := E.pa
  have := E.dm
  have := E.sum
  have := S.pairRange112 E
  have := f.wide
  have eq := f.eq
  have low := f.low
  have high := E.high
  have dx := mult_split x (k-(d+i)) (d+i)
  rw [Nat.sub_add_cancel (by omega),mult_split x d] at dx
  have ux := S.usesDiff f.hi (show 1<d by omega)
  have da := S.diffMult f.ha.1 (show r+1≤R by omega)
  simp only [Point108,Uses,nextMult,zeroMult] at eq low high ux da ⊢
  exact ⟨S.via (S.add (S.add ux (S.mult_mem f.hi.1 i))
    (S.add da (S.mult_mem f.hk.1 V))) (by omega),by omega,by omega⟩

theorem pairSingle112 (E : S.Pair112 a b x y c p k d m R V T W r v t w i) :
    ∃ s, p+x=mult a s ∧ s<R := by
  have f := E.f
  obtain ⟨py,pb,lim⟩ := S.pairY112 E
  have ux := S.usesDiff f.hi (show 0<k-(d+i) by omega)
  simp only [Uses,zeroMult] at ux
  have pbx : S.Uses (p+b) x := S.via (S.add (S.add ux f.hj.1)
    (S.mult_mem f.ha.1 (r+1))) (by omega)
  have pure : S.Single (p+x) a := by
    intro z0 hz uz
    rcases f.gen _ hz with h|h|h|h|h <;> subst z0
    · exact (S.noLoop E.hp.1.1 _ uz).elim
    · rfl
    · exact (S.rev111 E.sum pbx uz).elim
    · exact (S.rev111 E.sum py uz).elim
    exact (S.rev111 E.sum (S.pairX112 E) uz).elim
  obtain ⟨s,eq⟩ := S.onlyMult (E.hp.1.1.2 _ f.hi.1 f.hi.2.1) pure
  have := E.sum
  have wd : S.F+b=word5 a b x y c (s+(r+1)) 0 (k-(d+i)-1) 1 0 := by
    have := predMult x (show 0<k-(d+i) by omega)
    simp only [word5,mult_split a s,nextMult,zeroMult] at pb ⊢
    omega
  obtain ⟨_,ik,jl,pt⟩ := (S.gateWords108 f.toRect108).mp wd
  have := S.colors112 E.toDouble112 E.high E.top
  have := S.cut112 f E.top (by omega) (by omega) pt (by omega) (by omega)
  exact ⟨s,eq,by omega⟩

end P20.NS
