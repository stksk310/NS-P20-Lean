module

public import P20.Rectangle.Stairs.Bound110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem noPure110 (f : S.Frame z b x y w) (cy : S.Critical y (l+1))
    (hp : S.P q) (eq : q+z=mult w n) (pure : S.Single (mult w n) w)
    (nx : ¬S.Uses (q+y) x) (nz : ¬S.Uses (q+y) z)
    (qw : q+w=mult y j+mult b d) (lt : j<l) : False := by
  have nd := f.nd
  simp at nd
  obtain ⟨G,B,r⟩ := S.extractax_ (S.turn109 f) (hp.1.2 _ f.hj.1 f.hj.2.1)
    nx (S.noLoop hp.1 y) nz
  simp only [word5,zeroMult] at r
  have g0 : G<n := by
    apply Nat.lt_of_not_ge
    intro ge
    have use : S.Uses y z := S.via (S.add (S.diffMult f.hk.1 ge) (S.mult_mem f.hx.1 B)) (by omega)
    have := S.atomOnly f.hj _ f.ha use
    omega
  by_cases ge : d≤B
  · have use : S.Uses (mult y (j+1)) w := by
      unfold Uses
      rw [nextMult]
      exact S.via (S.add (S.mult_mem f.hk.1 G) (S.diffMult f.hx.1 ge)) (by omega)
    have := S.shortSingle cy (show j+1<l+1 by omega) _ f.hk use
    omega
  have dw := S.diffMult f.hk.1 (show G+1≤n by omega)
  rw [nextMult] at dw
  have use : S.Uses (mult w n) y := S.via
    (S.add (S.add dw (S.mult_mem f.hj.1 j)) (S.diffMult f.hx.1 (show B≤d by omega))) (by omega)
  have := pure _ f.hj use
  omega

theorem twoAxisLimit110 (f : S.Frame z b x y w) (cy : S.Critical y (l+1))
    (swap : x+y=mult z (u+1)+mult w (v+1))
    (sum : p+q=S.F) (hq : S.P q)
    (s : S.Strip109 x y w (p+z) k l 0 j n) (gt : 2≤j)
    (t : S.Strip109 x y w (q+z) k l I 0 N)
    (g : S.Lane109 x y b (q+w) k l) : I=1 ∧ u=0 := by
  by_cases h0 : 0<I
  · have := S.opp109 f.hi f.hj f.ha f.hk swap sum s t (by omega) (by omega)
    omega
  rw [show I=0 by omega] at t
  have eq : q+z=mult w N := by simpa [xyz109] using t.eq
  have m0 := s.eq
  simp only [xyz109,zeroMult,Int.zero_add] at m0
  have dy := S.diffMult f.hj.1 (show 1+1≤j by omega)
  simp only [nextMult,zeroMult] at dy
  have mz := S.mult_mem f.hk.1 n
  have uses : S.Uses (x+y) z ∧ S.Uses (x+y) w := by
    rw [nextMult z,nextMult w] at swap
    have both := S.add (S.mult_mem f.ha.1 u) (S.mult_mem f.hk.1 v)
    exact ⟨S.via (S.add both f.hk.1) (by omega),S.via (S.add both f.ha.1) (by omega)⟩
  have nz : ¬ S.Uses (q+y) z := S.opposite sum (S.via (S.add (S.add dy mz) f.hj.1) (by omega))
  have nx : ¬ S.Uses (q+y) x := S.opposite sum
    (S.via (S.add (S.add dy mz) (show S.mem (x+y-z) from uses.1)) (by omega))
  obtain ⟨D,E,H,d0⟩ := g
  have e0 := d0.eq
  have dz : D=0 := by
    by_cases z0 : D=0
    · exact z0
    have m := (S.stripTail109 d0 f.hi f.hj f.hx).2.1 (by omega)
    have r := (S.stripTail109 s f.hi f.hj f.hk).2.2 (by omega)
    have use := uses.1
    unfold Uses at use
    exact (S.gap (S.via (S.add (S.add (S.add m r) f.hx.1) use) (by omega))).elim
  simp only [dz,xyz109,zeroMult,Int.zero_add] at e0
  exact (S.noPure110 f cy hq eq t.pure nx nz e0 d0.ny).elim
end P20.NS
