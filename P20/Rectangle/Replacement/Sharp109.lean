module

public import P20.Rectangle.Replacement.Inside109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem innerA109 {m} (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (sum : p+p=S.F)
    (s : S.Link109 x y a c b p p k l u v 0 m) (lt : m<min k l) : False := by
  have m0 := S.midTip109 f sum (.inl s) lt
  subst m
  obtain ⟨i,j,I,J,_,e0,e1,r,t,g⟩ := s
  have h := S.mixPair109 f
  have b0 := S.thirdPure109 f.hi f.hj f.hx f.ha f.hk h.1 h.2 sum g r t (by omega) (by omega)
  have := r.sep
  simp only [Nat.one_mul,Nat.sub_zero] at t
  rcases t.sep with a0|a0
  · subst I
    exact S.insideA109 f hp sum (by omega) (by omega) t b0
  subst J
  exact S.insideA109 (S.mixAxis109 f) hp sum (by omega) (by omega) (S.stripFlip109 t) b0

theorem innerC109 {m} (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (sum : p+p=S.F)
    (s : S.Link109 x y c a b p p k l v u 1 m) (lt : m<min k l) :
    m=1 ∧ (S.Edge109 x y a b c p k l u v ∨ S.Edge109 y x a b c p l k u v) := by
  have m0 := S.midTip109 f sum (.inr s) lt
  subst m
  obtain ⟨i,j,I,J,_,e0,e1,r,t,g⟩ := s
  have h := S.mixPair109 f
  have b0 := S.thirdPure109 f.hi f.hj f.hx f.hk f.ha h.2 h.1 sum g r t (by omega) (by omega)
  have := r.sep
  simp only [Nat.one_mul,Nat.add_sub_cancel] at t r
  refine ⟨rfl,?_⟩
  rcases t.sep with a0|a0
  · subst I
    have j0 : j=0 := by omega
    subst j
    exact .inl (S.insideC109 f hp sum (by omega) (by omega) (by omega) t r b0)
  subst J
  have i0 : i=0 := by omega
  subst i
  exact .inr (S.insideC109 (S.mixAxis109 f) hp sum (by omega) (by omega) (by omega)
    (S.stripFlip109 t) (S.stripFlip109 r) b0)
end P20.NS
