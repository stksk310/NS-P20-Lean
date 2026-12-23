module

public import P20.Rectangle.Stairs.Normal110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem orientA110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Link109 x y a c b p q k l u v 0 M)
    (t : S.Link109 x y a c b q p k l u v 0 m)
    (lt : m<M)
    (R : S.Strip109 x y a (q+b) k l i 0 (m*(u+1)+0))
    (G : S.Strip109 x y c (p+a) k l 0 j (m*(v+1)-0))
    (ei : i+m=k) (ej : j+m=l) :
    u=0 ∧ v=0 ∧ S.Canon110 x y a c b p q k l 0 := by
  have ml := (S.linkRange109 s).2
  have sm := (S.linkRange109 t).1
  obtain ⟨_,_,_,_,_,_,_,_,_,l2⟩ := t
  have t0 : S.Link109 x y a c b q p k l u v 0 m :=
    ⟨i,0,0,j,sm,by omega,by omega,R,G,l2⟩
  by_cases inner : M<min k l
  · have cut := S.interiorA110 f hp hq sum neq s t0 inner (by omega)
    unfold Index110 at cut
    obtain ⟨i',j',I,J,_,h1,h2,r,g,l1⟩ := s
    have pair := S.mixPair109 f
    have side := S.sided110 f.toFrame hp hq sum neq pair.1 pair.2 r g l1 R G l2
    have := r.sep
    have := g.sep
    have ax : i'=0 := by omega
    have ay : J=0 := by omega
    have mm : m=2 := by omega
    subst i' J m
    have res := S.normal110 f.toFrame f.ycrit f.swap sum hq r g R G l1 l2
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨by omega,by omega,res.2⟩
  have top : S.Strip109 x y a (p+b) k l 0 0 (M*(u+1)+0) ∧
      S.Strip109 x y c (q+a) k l (k-M) (l-M) (M*(v+1)-0) := by
    rcases Nat.le_total l k with le|le
    · have e0 : M=l := by omega
      subst M
      rw [Nat.sub_self]
      exact S.unsplitA110 f sum hq le s t0 lt
    have e0 : M=k := by omega
    subst M
    rw [Nat.sub_self]
    have h := S.unsplitA110 (S.mixAxis109 f) sum hq le (S.linkFlip110 s) (S.linkFlip110 t0) lt
    exact ⟨S.stripFlip109 h.1,S.stripFlip109 h.2⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,l1⟩ := s
  obtain ⟨mm,op,low,lm⟩ := S.boundA110 f sum hq sm lt (by omega) (by omega)
    top.1 top.2 (by omega) (by omega) R G ei ej l1 l2
  have g := top.2
  rw [show l-M=0 by omega] at g
  subst m
  have res := S.normal110 f.toFrame f.ycrit f.swap sum hq top.1 g R G l1 l2 low op
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨by omega,by omega,res.2⟩


theorem orientC110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Link109 x y c a b p q k l v u 1 M)
    (t : S.Link109 x y c a b q p k l v u 1 m)
    (lt : m<M)
    (R : S.Strip109 x y c (q+b) k l i 0 (m*(v+1)+1))
    (G : S.Strip109 x y a (p+c) k l 0 j (m*(u+1)-1))
    (ei : i+m=k) (ej : j+m=l) :
    u=0 ∧ v=0 ∧ S.Canon110 x y c a b p q k l 1 := by
  have ml := (S.linkRange109 s).2
  have sm := (S.linkRange109 t).1
  obtain ⟨_,_,_,_,_,_,_,_,_,l2⟩ := t
  have t0 : S.Link109 x y c a b q p k l v u 1 m :=
    ⟨i,0,0,j,sm,by omega,by omega,R,G,l2⟩
  by_cases inner : M<min k l
  · have cut := S.interiorC110 f hp hq sum neq s t0 inner (by omega)
    unfold Index110 at cut
    obtain ⟨i',j',I,J,_,h1,h2,r,g,l1⟩ := s
    have pair := S.mixPair109 f
    have side := S.sided110 (S.turn109 f.toFrame) hp hq sum neq pair.2 pair.1 r g l1 R G l2
    have := r.sep
    have := g.sep
    have ax : i'=0 := by omega
    have ay : J=0 := by omega
    have mm : m=2 := by omega
    subst i' J m
    have res := S.normal110 (S.turn109 f.toFrame) f.ycrit (f.swap.trans (Int.add_comm _ _)) sum hq r g R G l1 l2
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨by omega,by omega,res.2⟩
  have top : S.Strip109 x y c (p+b) k l 0 0 (M*(v+1)+1) ∧
      S.Strip109 x y a (q+c) k l (k-M) (l-M) (M*(u+1)-1) := by
    rcases Nat.le_total l k with le|le
    · have e0 : M=l := by omega
      subst M
      rw [Nat.sub_self]
      exact S.unsplitC110 f sum hq le s t0 lt
    have e0 : M=k := by omega
    subst M
    rw [Nat.sub_self]
    have h := S.unsplitC110 (S.mixAxis109 f) sum hq le (S.linkFlip110 s) (S.linkFlip110 t0) lt
    exact ⟨S.stripFlip109 h.1,S.stripFlip109 h.2⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,l1⟩ := s
  obtain ⟨mm,op,low,lm⟩ := S.boundC110 f sum hp sm lt (by omega) (by omega)
    top.1 top.2 (by omega) (by omega) R G ei ej l1 l2
  have g := top.2
  rw [show l-M=0 by omega] at g
  subst m
  have res := S.normal110 (S.turn109 f.toFrame) f.ycrit (f.swap.trans (Int.add_comm _ _)) sum hq top.1 g R G l1 l2 low op
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨by omega,by omega,res.2⟩

end P20.NS
