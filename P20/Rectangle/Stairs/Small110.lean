module

public import P20.Rectangle.Stairs.Inner110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem noSmall110 (f : S.Frame z b x y w) (cy : S.Critical y (l+1))
    (hp : S.P p) (sum : p+q=S.F) (use : S.Uses (x+y) w)
    (pw : p+w=mult b h) (qw : q+w=mult y j+mult b d) (gt : 2≤j)
    (pb : p+b=mult y i+mult z n) (lt : i<l) (qz : S.Uses (q+z) w) : False := by
  have nd := f.nd
  simp at nd
  have dy := S.diffMult f.hj.1 (show 1+1≤j by omega)
  simp only [nextMult,zeroMult] at dy
  have m0 := S.add dy (S.mult_mem f.hx.1 d)
  unfold Uses at use
  have nw : ¬S.Uses (p+y) w := S.opposite (show q+p=S.F by omega)
    (S.via (S.add m0 f.hj.1) (by omega))
  have nx : ¬S.Uses (p+y) x := S.opposite (show q+p=S.F by omega)
    (S.via (S.add m0 use) (by omega))
  obtain ⟨G,B,r⟩ := S.extractax_ f (hp.1.2 _ f.hj.1 f.hj.2.1) nx (S.noLoop hp.1 _) nw
  simp only [word5,zeroMult] at r
  have g0 : G<n := by
    apply Nat.lt_of_not_ge
    intro ge
    have m : S.Uses (mult y (i+1)) b := by
      unfold Uses
      rw [nextMult]
      exact S.via (S.add (S.diffMult f.ha.1 ge) (S.mult_mem f.hx.1 B)) (by omega)
    have := S.shortSingle cy (show i+1<l+1 by omega) _ f.hx m
    omega
  have dz := S.usesDiff f.ha g0
  unfold Uses at dz qz
  exact S.noPack109 f.hj f.hx f.hk (by omega) cy (d:=0) (by omega)
    (by simpa using pw) (N:=B) (q:=mult z G) (by omega) (S.mult_mem f.ha.1 G)
    (S.via (S.add (S.add (S.mult_mem f.hj.1 i) dz) qz) (by omega))
end P20.NS
