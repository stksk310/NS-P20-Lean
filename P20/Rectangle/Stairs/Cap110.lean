module

public import P20.Rectangle.Stairs.Route110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem noHigh110 (hz : S.Atom z) (hz0 : S.Single (mult z n) z)
    (high : S.Uses (mult z (n+1)) b)
    (rest : S.mem (S.F+b-mult z h)) : S.Single (mult z h) z := by
  by_cases le : h≤n
  · exact S.belowSingle (S.diffMult hz.1 le) hz0
  unfold Uses at high
  exact (S.gap (S.via (S.add (S.add rest high) (S.diffMult hz.1
    (show n+1≤h by omega))) (by omega))).elim

theorem capZ110 (f : S.Frame z b x y w) (t : S.Pair110 x y z w b p q l M d)
    (rest : S.mem (S.F+b-mult z h)) : S.Single (mult z h) z := by
  have r := t.pb.eq
  have s := t.pz.eq
  simp only [xyz109,zeroMult,Int.zero_add] at r s
  have := t.lower
  have := t.tall
  apply S.noHigh110 f.ha t.pb.pure _ rest
  unfold Uses
  rw [nextMult]
  exact S.via (S.add (S.diffMult f.hj.1 (show l-M≤l-2 by omega))
    (S.mult_mem f.hk.1 (2-d))) (by omega)

theorem capW110 (f : S.Frame z b x y w) (t : S.Pair110 x y z w b p q l M d)
    (swap : x+y=z+w) (sum : p+q=S.F) (hq : S.P q)
    (rest : S.mem (S.F+b-mult w h)) : S.Single (mult w h) w := by
  have s := t.qz.eq
  simp [xyz109] at s
  have eq : q+y=mult w (M-d+1) := by rw [nextMult];omega
  have high : S.Uses (mult w (M-d+1+1)) b := by
    have r := S.laneUse109 t.qw f.hi f.hj f.hx
    unfold Uses at r ⊢
    rw [nextMult]
    exact S.via (S.add r f.hj.1) (by omega)
  by_cases le : h≤M-d
  · exact S.belowSingle (S.diffMult f.hk.1 le) t.qz.pure
  by_cases gt : M-d+1<h
  · unfold Uses at high
    exact (S.gap (S.via (S.add (S.add rest high) (S.diffMult f.hk.1
      (show M-d+1+1≤h by omega))) (by omega))).elim
  rw [show h=M-d+1 by omega,←eq] at rest ⊢
  have m0 := t.pz.eq
  simp only [xyz109,zeroMult,Int.zero_add] at m0
  have := t.lower
  have := t.tall
  have dy := S.diffMult f.hj.1 (show 1+1≤l-2 by omega)
  simp only [nextMult,zeroMult] at dy
  have rr := S.add dy (S.mult_mem f.hk.1 (2-d))
  intro g hg u0
  rcases f.gen g hg with h1|h1|h1|h1|h1 <;> subst g
  · exact (S.opposite sum (show S.Uses (p+x) y from S.via (S.add rr f.hk.1) (by omega)) u0).elim
  · exact (S.opposite sum (show S.Uses (p+z) y from S.via (S.add rr f.hj.1) (by omega)) u0).elim
  · unfold Uses at u0
    exact (S.gap (S.via (S.add rest u0) (by omega))).elim
  · exact (S.noLoop hq.1 _ u0).elim
  exact rfl
end P20.NS
