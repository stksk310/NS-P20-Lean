module

public import P20.Rectangle.Stairs.Orient110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def Order110 (x y z w b p q : Int) (k l d : Nat) :=
  S.Canon110 x y z w b p q k l d ∨ S.Canon110 y x z w b p q l k d

theorem sortA110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Link109 x y a c b p q k l u v 0 M)
    (t : S.Link109 x y a c b q p k l u v 0 m)
    (lt : m<M) : u=0 ∧ v=0 ∧ S.Order110 x y a c b p q k l 0 := by
  have ml := (S.linkRange109 s).2
  have tf := S.linkFlip110 t
  have t0 := t
  obtain ⟨i,j,I,J,_,h1,h2,r,g,_⟩ := t
  have := g.sep
  rcases r.sep with h|h
  · have j0 : J=0 := by omega
    subst i J
    obtain ⟨u0,v0,z0⟩ := S.orientA110 (S.mixAxis109 f) hp hq sum neq
      (S.linkFlip110 s) tf lt (S.stripFlip109 r) (S.stripFlip109 g) (by omega) (by omega)
    exact ⟨u0,v0,.inr z0⟩
  have i0 : I=0 := by omega
  subst j I
  obtain ⟨u0,v0,z0⟩ := S.orientA110 f hp hq sum neq s t0 lt r g (by omega) (by omega)
  exact ⟨u0,v0,.inl z0⟩

theorem pairA110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Band109 x y a c b p q k l u v 0) :
    u=0 ∧ v=0 ∧ (S.Order110 x y a c b p q k l 0 ∨
      S.Order110 x y a c b q p k l 0) := by
  obtain ⟨m,M,r,t,_,hm,_,hM,_⟩ := s
  rcases Nat.lt_trichotomy M m with gt|eq|lt
  · obtain ⟨u0,v0,z0⟩ := S.sortA110 f hp hq sum neq r t gt
    exact ⟨u0,v0,.inl z0⟩
  · subst M
    by_cases g : m<min k l
    · have := S.innerA110 f hp hq sum neq r t g g
      unfold Narrow110 at this
      omega
    exact (neq (S.linkTop109 hp hq f.hi f.hj r t (by omega) (by omega))).elim
  obtain ⟨u0,v0,z0⟩ := S.sortA110 f hq hp (by omega) (Ne.symm neq) t r lt
  exact ⟨u0,v0,.inr z0⟩

theorem sortC110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Link109 x y c a b p q k l v u 1 M)
    (t : S.Link109 x y c a b q p k l v u 1 m)
    (lt : m<M) : u=0 ∧ v=0 ∧ S.Order110 x y c a b p q k l 1 := by
  have ml := (S.linkRange109 s).2
  have tf := S.linkFlip110 t
  have t0 := t
  obtain ⟨i,j,I,J,_,h1,h2,r,g,_⟩ := t
  have := g.sep
  rcases r.sep with h|h
  · have j0 : J=0 := by omega
    subst i J
    obtain ⟨u0,v0,z0⟩ := S.orientC110 (S.mixAxis109 f) hp hq sum neq
      (S.linkFlip110 s) tf lt (S.stripFlip109 r) (S.stripFlip109 g) (by omega) (by omega)
    exact ⟨u0,v0,.inr z0⟩
  have i0 : I=0 := by omega
  subst j I
  obtain ⟨u0,v0,z0⟩ := S.orientC110 f hp hq sum neq s t0 lt r g (by omega) (by omega)
  exact ⟨u0,v0,.inl z0⟩

theorem pairC110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Band109 x y c a b p q k l v u 1) :
    u=0 ∧ v=0 ∧ (S.Order110 x y c a b p q k l 1 ∨
      S.Order110 x y c a b q p k l 1) := by
  obtain ⟨m,M,r,t,_,hm,_,hM,_⟩ := s
  rcases Nat.lt_trichotomy M m with gt|eq|lt
  · obtain ⟨u0,v0,z0⟩ := S.sortC110 f hp hq sum neq r t gt
    exact ⟨u0,v0,.inl z0⟩
  · subst M
    by_cases g : m<min k l
    · have := S.innerC110 f hp hq sum neq r t g g
      unfold Narrow110 at this
      omega
    exact (neq (S.linkTop109 hp hq f.hi f.hj r t (by omega) (by omega))).elim
  obtain ⟨u0,v0,z0⟩ := S.sortC110 f hq hp (by omega) (Ne.symm neq) t r lt
  exact ⟨u0,v0,.inr z0⟩
end P20.NS
