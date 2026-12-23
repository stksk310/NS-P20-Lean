module

public import P20.Rectangle.Complement.Match112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem shortEnd112 (E : S.Edge112 a b x y c p q k l e n R V T W r v w)
    (ne : n≤e) (qc : S.Uses (q+c) b) : n=2 := by
  have f := E.f
  have := E.g.wide
  have := E.rv
  have nd := f.nd
  simp at nd
  by_cases gt : 2<n
  · obtain ⟨vw,pb⟩ := S.match112 E ne qc
    have diag := S.diagonal112 E ne qc
    have qb := S.back112 E (by omega)
    rw [show l-(min e n-1+e)=0 by omega,zeroMult,Int.zero_add] at qb
    have px := S.left112 E
    have pc := E.pc
    have use {t} (h0 : 0<t) := S.usesDiff f.hj h0
    have u0 := use (show 0<min e n-2 by omega)
    have u1 := use (show 0<n+n-2 by omega)
    have u2 := use (show 0<min e n-1 by omega)
    simp only [Uses,zeroMult] at u0 u1 u2
    have nx := S.rev111 E.sum (a:=x) (b:=y) (S.via
      (S.add (S.add u0 (S.mult_mem f.ha.1 (r+1))) (S.mult_mem f.hk.1 (v-1))) (by omega))
    have nb := S.rev111 E.sum (a:=b) (b:=y) (S.via
      (S.add u1 (S.mult_mem f.ha.1 (r+1))) (by omega))
    have nc := S.rev111 E.sum (a:=c) (b:=y) (S.via
      (S.add (S.mult_mem f.hi.1 (k-1)) u2) (by omega))
    have qy := E.hq.1.1.2 _ f.hj.1 f.hj.2.1
    have pure : S.Single (q+y) a := by
      intro z0 hz uz
      rcases f.gen _ hz with h|h|h|h|h <;> subst z0
      · exact (nx uz).elim
      · rfl
      · exact (nb uz).elim
      · exact (S.noLoop E.hq.1.1 _ uz).elim
      exact (nc uz).elim
    obtain ⟨u,eq⟩ := S.onlyMult qy pure
    have lim : u≤R := by
      apply Nat.le_of_not_gt
      intro lt
      have ra := S.diffMult f.ha.1 (show R+1≤u by omega)
      have low := f.low
      have top := E.top
      have cc := S.diffMult f.hk.1 (show V≤w by omega)
      simp only [Point108,nextMult,zeroMult] at low top ra
      exact nb (S.via (S.add (S.add ra cc) (S.diffMult f.hj.1 ne)) (by omega))
    have := S.atomOnly f.hx y f.hj (S.via (S.add (S.diffMult f.ha.1 lim)
      (S.mult_mem f.hk.1 (V+1))) (by omega))
    omega
  omega

end P20.NS
