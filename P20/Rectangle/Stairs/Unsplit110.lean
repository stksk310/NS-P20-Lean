module

public import P20.Rectangle.Stairs.Excess110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem unsplitA110 (f : S.Mix109 a b x y c k l u v) (sum : p+q=S.F)
    (hq : S.P q) (le : l≤k)
    (s : S.Link109 x y a c b p q k l u v 0 l)
    (t : S.Link109 x y a c b q p k l u v 0 m)
    (lt : m<l) :
    S.Strip109 x y a (p+b) k l 0 0 (l*(u+1)) ∧
    S.Strip109 x y c (q+a) k l (k-l) 0 (l*(v+1)) := by
  obtain ⟨i,j,I,J,_,h1,h2,r,g,l1⟩ := s
  obtain ⟨i',j',I',J',hM,h3,h4,R,G,l2⟩ := t
  have y0 : j=0 := by omega
  have y1 : J=0 := by omega
  subst j J
  by_cases pos : 0<i
  · have zero := S.overAxis110 f.toRect108 f.toFrame f.swap sum hq r g pos h1 G
    have := R.sep
    have jj : j'=0 := by omega
    subst j'
    obtain ⟨hm,mem⟩ := S.overRow110 f.toRect108 f.toFrame f.swap sum hq r g pos h1 R (by omega) hM
    obtain ⟨D,E,H,w⟩ := l2
    have pair := S.mixPair109 f
    have rev : q+p=S.F := by omega
    have u0 := S.third109 f.hi f.hj f.hx f.ha f.hk pair.1 pair.2 rev w r G
    have u1 := S.tipA109 f rev w G
    unfold TipAxis109 at u1
    have := f.kl
    omega
  rw [show i=0 by omega] at r
  rw [show I=k-l by omega] at g
  exact ⟨r,g⟩

theorem unsplitC110 (f : S.Mix109 a b x y c k l u v) (sum : p+q=S.F)
    (hq : S.P q) (le : l≤k)
    (s : S.Link109 x y c a b p q k l v u 1 l)
    (t : S.Link109 x y c a b q p k l v u 1 m)
    (lt : m<l) :
    S.Strip109 x y c (p+b) k l 0 0 (l*(v+1)+1) ∧
    S.Strip109 x y a (q+c) k l (k-l) 0 (l*(u+1)-1) := by
  obtain ⟨i,j,I,J,_,h1,h2,r,g,l1⟩ := s
  obtain ⟨i',j',I',J',hM,h3,h4,R,G,l2⟩ := t
  have y0 : j=0 := by omega
  have y1 : J=0 := by omega
  subst j J
  by_cases pos : 0<i
  · have zero := S.overAxis110 f.toRect108 (S.turn109 f.toFrame) (f.swap.trans (Int.add_comm _ _)) sum hq r g pos h1 G
    have := R.sep
    have jj : j'=0 := by omega
    subst j'
    obtain ⟨hm,mem⟩ := S.overRow110 f.toRect108 (S.turn109 f.toFrame) (f.swap.trans (Int.add_comm _ _)) sum hq r g pos h1 R (by omega) hM
    exact (S.lineGap110 f (by omega) hm (by omega) mem).elim
  rw [show i=0 by omega] at r
  rw [show I=k-l by omega] at g
  exact ⟨r,g⟩
end P20.NS
