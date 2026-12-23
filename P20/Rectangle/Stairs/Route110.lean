module

public import P20.Rectangle.Stairs.Sort110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def UnitCase110 := ∀ T : NS, ∀ L G, T.LargeAS L G → T.Visible107 L G →
  ∀ a b x y c l M p q, T.Mix109 a b x y c (M+1) l 0 0 →
    T.Outer108 a b x y (M+1) l p → T.Outer108 a b x y (M+1) l q → p+q=T.F → p≠q →
    (T.Pair110 x y a c b p q l M 0 ∨ T.Pair110 x y c a b p q l M 1) → False

theorem outerFlip110 (r : S.Outer108 a b x y k l p) : S.Outer108 a b y x l k p :=
  ⟨r.1,r.2.2.2.1,r.2.2.2.2,r.2.1,r.2.2.1⟩

theorem route110 {L G} (unit : UnitCase110) (big : S.LargeAS L G) (vis : S.Visible107 L G)
    (f : S.Mix109 a b x y c k l 0 0)
    (hp : S.Outer108 a b x y k l p) (hq : S.Outer108 a b x y k l q)
    (sum : p+q=S.F) (neq : p≠q)
    (r : S.Order110 x y a c b p q k l 0 ∨ S.Order110 x y c a b p q k l 1) : False := by
  rcases r with (⟨m,rfl,g⟩|⟨m,rfl,g⟩)|(⟨m,rfl,g⟩|⟨m,rfl,g⟩)
  · exact unit S L G big vis a b x y c l m p q f hp hq sum neq (.inl g)
  · exact unit S L G big vis a b y x c k m p q (S.mixAxis109 f)
      (S.outerFlip110 hp) (S.outerFlip110 hq) sum neq (.inl g)
  · exact unit S L G big vis a b x y c l m p q f hp hq sum neq (.inr g)
  exact unit S L G big vis a b y x c k m p q (S.mixAxis109 f)
    (S.outerFlip110 hp) (S.outerFlip110 hq) sum neq (.inr g)

theorem unitEquiv110 : UnitCase110 ↔ PairCase109 := by
  constructor
  · rintro unit T L G big vis a b x y c k l p q _ hp hq sum ⟨u,v,f,r⟩ neq
    have rev : q+p=T.F := by omega
    rcases r with s|s
    · obtain ⟨rfl,rfl,t|t⟩ := T.pairA110 f hp.1 hq.1 sum neq s
      · exact T.route110 unit big vis f hp hq sum neq (.inl t)
      exact T.route110 unit big vis f hq hp rev (Ne.symm neq) (.inl t)
    obtain ⟨rfl,rfl,t|t⟩ := T.pairC110 f hp.1 hq.1 sum neq s
    · exact T.route110 unit big vis f hp hq sum neq (.inr t)
    exact T.route110 unit big vis f hq hp rev (Ne.symm neq) (.inr t)
  intro r T L G big vis a b x y c l M p q f hp hq sum neq _
  have s := T.shortOfUse108 f.toRect108 (T.mixPair109 f).1
  exact r T L G big vis a b x y c (M+1) l p q s hp hq sum
    (T.tighten109 big s hp hq sum) neq

theorem final110 (u0 : UnitCase110) (s : StairCase109) (y0 : After108)
    (a0 : AlignedVisible107) (e0 : ExchangeCase) : P20.Goal :=
  conclude109 (unitEquiv110.mp u0) s y0 a0 e0
end P20.NS
