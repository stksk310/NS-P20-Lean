module

public import P20.Rectangle.Stairs.Compare110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem innerA110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Link109 x y a c b p q k l u v 0 m)
    (t : S.Link109 x y a c b q p k l u v 0 M)
    (lt : m<min k l) (lt' : M<min k l) : Narrow110 m M (v+1) := by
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
  have both := (S.both110 f).2
  rcases sg with h|h
  · subst I
    have g0 : J'=0 := by omega
    subst J'
    have p0 := S.profileA110 ax sum (S.flipLane110 l1) (S.stripFlip109 g) (by omega) (m:=m) (by omega)
    have p1 := S.profileA110 f rev l2 G (by omega) (m:=M) (by omega)
    exact reverse110 (S.compare110 f rev p1 p0 pair.2 both hM hm (by omega))
  subst J
  have g0 : I'=0 := by omega
  subst I'
  have p0 := S.profileA110 f sum l1 g (by omega) (m:=m) (by omega)
  have p1 := S.profileA110 ax rev (S.flipLane110 l2) (S.stripFlip109 G) (by omega) (m:=M) (by omega)
  exact S.compare110 f sum p0 p1 pair.2 both hm hM (by omega)

theorem innerC110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Link109 x y c a b p q k l v u 1 m)
    (t : S.Link109 x y c a b q p k l v u 1 M)
    (lt : m<min k l) (lt' : M<min k l) : Narrow110 m M (u+1) := by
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
  have both := (S.both110 f).1
  rcases sr with h|h
  · subst i
    have g0 : j'=0 := by omega
    subst j'
    have p0 := S.profileC110 ax rev (S.flipLane110 l2) (S.stripFlip109 r) (by omega) (m:=m) (by omega)
    have p1 := S.profileC110 f sum l1 R (by omega) (m:=M) (by omega)
    exact reverse110 (S.compare110 f sum p1 p0 pair.1 both hM hm (by omega))
  subst j
  have g0 : i'=0 := by omega
  subst i'
  have p0 := S.profileC110 f rev l2 r (by omega) (m:=m) (by omega)
  have p1 := S.profileC110 ax sum (S.flipLane110 l1) (S.stripFlip109 R) (by omega) (m:=M) (by omega)
  exact S.compare110 f rev p0 p1 pair.1 both hm hM (by omega)

end P20.NS
