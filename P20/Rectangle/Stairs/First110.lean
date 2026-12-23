module

public import P20.Rectangle.Stairs.Small110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem oneProfile110 (f : S.Frame z b x y w) (cy : S.Critical y (l+1))
    (hp : S.P p) (sum : p+q=S.F) (use : S.Uses (x+y) w)
    (r : S.Profile110 x a b c w p k 1 v d)
    (t : S.Profile110 y a b c w q l M v d) (gt : 3≤M)
    (pb : S.Strip109 x y z (p+b) k l 0 i n)
    (qz : S.Strip109 x y w (q+z) k l I J N) : False := by
  obtain ⟨H,_,_,pw,_⟩ := r
  obtain ⟨D,_,_,qw,_⟩ := t
  simp only [Nat.sub_self,zeroMult,Int.zero_add] at pw
  have e0 := pb.eq
  simp only [xyz109,zeroMult,Int.zero_add] at e0
  exact S.noSmall110 f cy hp sum use pw qw (by omega) e0 pb.ny
    (S.stripTail109 qz f.hi f.hj f.hk).1

theorem firstA110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Link109 x y a c b p q k l u v 0 1)
    (t : S.Link109 x y a c b q p k l u v 0 M)
    (_lt : 1<min k l) (lt' : M<min k l) (gt : 3≤M) : False := by
  obtain ⟨i,j,I,J,hm,h1,h2,r,g,l1⟩ := s
  obtain ⟨i',j',I',J',hM,h3,h4,R,G,l2⟩ := t
  have pair := S.mixPair109 f
  have side := S.sided110 f.toFrame hp hq sum neq pair.1 pair.2 r g l1 R G l2
  have sr := r.sep
  have sg := g.sep
  have sR := R.sep
  have sG := G.sep
  have rev : q+p=S.F := by omega
  have ax := S.mixAxis109 f
  rcases sg with h|h
  · subst I
    have g0 : J'=0 := by omega
    subst J'
    have p0 := S.profileA110 ax sum (S.flipLane110 l1) (S.stripFlip109 g) (by omega) (m:=1) (by omega)
    have p1 := S.profileA110 f rev l2 G (by omega) (m:=M) (by omega)
    have j0 : j=0 := by omega
    subst j
    exact S.oneProfile110 ax.toFrame ax.ycrit hp sum (S.mixPair109 ax).2 p0 p1 gt
      (S.stripFlip109 r) (S.stripFlip109 g)
  subst J
  have g0 : I'=0 := by omega
  subst I'
  have p0 := S.profileA110 f sum l1 g (by omega) (m:=1) (by omega)
  have p1 := S.profileA110 ax rev (S.flipLane110 l2) (S.stripFlip109 G) (by omega) (m:=M) (by omega)
  have j0 : i=0 := by omega
  subst i
  exact S.oneProfile110 f.toFrame f.ycrit hp sum pair.2 p0 p1 gt r g

theorem firstC110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Link109 x y c a b p q k l v u 1 1)
    (t : S.Link109 x y c a b q p k l v u 1 M)
    (_lt : 1<min k l) (lt' : M<min k l) (gt : 3≤M) : False := by
  obtain ⟨i,j,I,J,hm,h1,h2,r,g,l1⟩ := s
  obtain ⟨i',j',I',J',hM,h3,h4,R,G,l2⟩ := t
  have pair := S.mixPair109 f
  have side := S.sided110 (S.turn109 f.toFrame) hp hq sum neq pair.2 pair.1 r g l1 R G l2
  have sr := r.sep
  have sg := g.sep
  have sR := R.sep
  have sG := G.sep
  have rev : q+p=S.F := by omega
  have ax := S.mixAxis109 f
  rcases sr with h|h
  · subst i
    have g0 : j'=0 := by omega
    subst j'
    have p0 := S.profileC110 ax rev (S.flipLane110 l2) (S.stripFlip109 r) (by omega) (m:=1) (by omega)
    have p1 := S.profileC110 f sum l1 R (by omega) (m:=M) (by omega)
    exact S.oneProfile110 (S.turn109 ax.toFrame) ax.ycrit hq rev (S.mixPair109 ax).1 p0 p1 gt
      (S.stripFlip109 R) (S.stripFlip109 G)
  subst j
  have g0 : i'=0 := by omega
  subst i'
  have p0 := S.profileC110 f rev l2 r (by omega) (m:=1) (by omega)
  have p1 := S.profileC110 ax sum (S.flipLane110 l1) (S.stripFlip109 R) (by omega) (m:=M) (by omega)
  exact S.oneProfile110 (S.turn109 f.toFrame) f.ycrit hq rev pair.1 p0 p1 gt R G

end P20.NS
