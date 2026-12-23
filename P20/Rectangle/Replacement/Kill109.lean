module

public import P20.Rectangle.Replacement.LastA109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem sqA109 {m} (f : S.Mix109 a b x y c 2 2 u v) (hp : S.P p) (sum : p+p=S.F)
    (s : S.Link109 x y a c b p p 2 2 u v 0 m) : False := by
  have le := S.linkRange109 s
  by_cases lt : m<min 2 2
  · exact S.innerA109 f hp sum s lt
  have m0 : m=2 := by omega
  subst m
  obtain ⟨i,j,I,J,_,e0,e1,r,t,d0,d1,H,g⟩ := s
  have h := S.tipA109 f sum g t
  unfold TipAxis109 at h
  have z0 : i=0 := by omega
  have z1 : j=0 := by omega
  have z2 : I=0 := by omega
  have z3 : J=0 := by omega
  subst i j I J
  simp only [Nat.two_mul,Nat.add_zero,Nat.sub_zero] at r t
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [show d0=1 by omega,show d1=0 by omega] at g
    exact S.lastA109 f hp sum r t g
  rw [show d0=0 by omega,show d1=1 by omega] at g
  exact S.lastA109 (S.mixAxis109 f) hp sum (S.stripFlip109 r) (S.stripFlip109 t) (S.stripFlip109 g)

theorem sqC109 {m L G} (f : S.Mix109 a b x y c 2 2 u v) (hp : S.P p) (sum : p+p=S.F)
    (big : S.LargeAS L G)
    (s : S.Link109 x y c a b p p 2 2 v u 1 m) : False := by
  have le := S.linkRange109 s
  by_cases lt : m<min 2 2
  · obtain ⟨rfl,ed⟩ := S.innerC109 f hp sum s lt
    obtain ⟨_,_,_,_,_,_,_,t,_⟩ := s
    have pure := t.pure
    rw [Nat.one_mul] at pure
    rcases ed with w|w
    · exact S.edgeGap109 f hp sum (big.no y c f.hj f.hk) w pure
    exact S.edgeGap109 (S.mixAxis109 f) hp sum (big.no x c f.hi f.hk) w pure
  have m0 : m=2 := by omega
  subst m
  obtain ⟨i,j,I,J,_,e0,e1,r,t,d0,d1,H,g⟩ := s
  have h := S.tipC109 f sum g r
  unfold TipAxis109 at h
  have z0 : i=0 := by omega
  have z1 : j=0 := by omega
  have z2 : I=0 := by omega
  have z3 : J=0 := by omega
  subst i j I J
  simp only [Nat.two_mul] at r t
  have no := big.no a c f.ha f.hk
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [show d0=1 by omega,show d1=0 by omega] at g
    exact S.lastC109 f hp sum no r t g
  rw [show d0=0 by omega,show d1=1 by omega] at g
  exact S.lastC109 (S.mixAxis109 f) hp sum no (S.stripFlip109 r) (S.stripFlip109 t) (S.stripFlip109 g)

theorem outsideNe109 {L G} (t : S.LargeAS L G) (r : S.Short108 a b x y c k l)
    (hp : S.Outer108 a b x y k l p) : p+p≠S.F := by
  intro sum
  obtain ⟨rfl,rfl⟩ := S.square109 t r hp sum
  obtain ⟨_,_,f,h⟩ := S.tighten109 t r hp hp sum
  rcases h with ⟨_,_,s,_⟩|⟨_,_,s,_⟩
  · exact S.sqA109 f hp.1 sum s
  exact S.sqC109 f hp.1 sum t s

theorem closedSquare109 : SquareCase109 := by
  intro T L G t _ a b x y c p r hp sum _
  exact T.outsideNe109 t r hp sum

theorem reduce109 : PatternsCase108 ↔ PairCase109 ∧ StairCase109 := by
  rw [split109,squareSplit109]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,closedSquare109⟩,h.2⟩⟩

theorem conclude109 (p : PairCase109) (s : StairCase109) (y : After108)
    (a : AlignedVisible107) (e : ExchangeCase) : P20.Goal :=
  sufficient109 p closedSquare109 s y a e
end P20.NS
