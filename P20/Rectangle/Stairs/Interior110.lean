module

public import P20.Rectangle.Stairs.First110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def Index110 (k l u v m M : Nat) :=
  u=0 ∧ v=0 ∧ 5≤min k l ∧
    ((m=2 ∧ M+1=min k l) ∨ (M=2 ∧ m+1=min k l))

theorem interiorA110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Link109 x y a c b p q k l u v 0 m)
    (t : S.Link109 x y a c b q p k l u v 0 M)
    (lt : m<min k l) (lt' : M<min k l) : Index110 k l u v m M := by
  have h := S.innerA110 f hp hq sum neq s t lt lt'
  unfold Narrow110 at h
  have e0 := (S.linkRange109 s).1
  have e1 := (S.linkRange109 t).1
  have g := S.innerBound109 f.toFrame f.swap hp hq sum neq s t lt lt'
  by_cases h0 : m=1
  · subst m
    exact (S.firstA110 f hp hq sum neq s t lt lt' (by omega)).elim
  by_cases h1 : M=1
  · subst M
    exact (S.firstA110 f hq hp (by omega) (Ne.symm neq) t s lt' lt (by omega)).elim
  unfold Index110
  omega

theorem interiorC110 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q)
    (s : S.Link109 x y c a b p q k l v u 1 m)
    (t : S.Link109 x y c a b q p k l v u 1 M)
    (lt : m<min k l) (lt' : M<min k l) : Index110 k l u v m M := by
  have h := S.innerC110 f hp hq sum neq s t lt lt'
  unfold Narrow110 at h
  have e0 := (S.linkRange109 s).1
  have e1 := (S.linkRange109 t).1
  have g := S.innerBound109 (S.turn109 f.toFrame) (f.swap.trans (Int.add_comm _ _)) hp hq sum neq s t lt lt'
  by_cases h0 : m=1
  · subst m
    exact (S.firstC110 f hp hq sum neq s t lt lt' (by omega)).elim
  by_cases h1 : M=1
  · subst M
    exact (S.firstC110 f hq hp (by omega) (Ne.symm neq) t s lt' lt (by omega)).elim
  unfold Index110
  omega
end P20.NS
