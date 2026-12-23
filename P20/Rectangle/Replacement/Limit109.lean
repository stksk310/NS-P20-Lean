module

public import P20.Rectangle.Replacement.TwoC109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem topA109 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (sum : p+p=S.F)
    (s : S.Link109 x y a c b p p k l u v 0 (min k l)) : k=2 ∧ l=2 := by
  obtain ⟨i,j,I,J,_,e0,e1,r,t,d0,d1,H,g⟩ := s
  have h := S.mixPair109 f
  have b0 := S.third109 f.hi f.hj f.hx f.ha f.hk h.1 h.2 sum g r t
  have := g.sep
  by_cases a0 : l≤k ∧ d1=0
  · have w : j=0 := by omega
    have z0 : J=0 := by omega
    obtain ⟨_,rfl⟩ := a0
    subst j J
    exact S.twoA109 f hp sum r t g (by omega)
  have w : i=0 := by omega
  have z0 : I=0 := by omega
  have z1 : d0=0 := by omega
  subst i I d0
  exact (S.twoA109 (S.mixAxis109 f) hp sum (S.stripFlip109 r) (S.stripFlip109 t)
    (S.stripFlip109 g) (by omega)).symm

theorem topC109 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (sum : p+p=S.F)
    (no : ¬S.P (a-c))
    (s : S.Link109 x y c a b p p k l v u 1 (min k l)) : k=2 ∧ l=2 := by
  obtain ⟨i,j,I,J,_,e0,e1,r,t,d0,d1,H,g⟩ := s
  have h := S.mixPair109 f
  have b0 := S.third109 f.hi f.hj f.hx f.hk f.ha h.2 h.1 sum g r t
  have := g.sep
  by_cases a0 : l≤k ∧ d1=0
  · have w : j=0 := by omega
    have z0 : J=0 := by omega
    obtain ⟨le,rfl⟩ := a0
    subst j J
    rw [show min k l=l by omega] at r t
    exact S.twoC109 f hp sum no r t g (by omega)
  have w : i=0 := by omega
  have z0 : I=0 := by omega
  have z1 : d0=0 := by omega
  subst i I d0
  rw [show min k l=k by omega] at r t
  exact (S.twoC109 (S.mixAxis109 f) hp sum no (S.stripFlip109 r) (S.stripFlip109 t)
    (S.stripFlip109 g) (by omega)).symm

theorem midLimit109 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (sum : p+p=S.F)
    (no : ¬S.P (a-c))
    (s : S.Band109 x y a c b p p k l u v 0 ∨ S.Band109 x y c a b p p k l v u 1) :
    (k=2 ∧ l=2) ∨ S.Edge109 x y a b c p k l u v ∨ S.Edge109 y x a b c p l k u v := by
  rcases s with ⟨m,M,r,_,_,le,_⟩|⟨m,M,r,_,_,le,_⟩
  · rcases Nat.eq_or_lt_of_le le with eq|lt
    · subst m
      exact .inl (S.topA109 f hp sum r)
    exact (S.innerA109 f hp sum r lt).elim
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · subst m
    exact .inl (S.topC109 f hp sum no r)
  exact .inr (S.innerC109 f hp sum r lt).2
end P20.NS
