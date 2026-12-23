module

public import P20.Rectangle.Stairs.Last110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem unitClosed110 : UnitCase110 := by
  intro S L G big _ a b x y c l M p q f _ hq sum _ pair
  have full := S.full110 f sum hq.1 pair
  have sw : x+y=a+c := by simpa using f.swap
  rcases pair with t|t
  · obtain ⟨H,D,rows⟩ := S.rowsA110 f sum t
    have div := S.divSize110 f.toFrame sw (.inl rows)
    obtain ⟨rfl,eq,_⟩ := S.fix110 big f t.tall t.lower full div
    exact S.lastA110 f eq t.tall rows full big.asym
  obtain ⟨H,D,rows⟩ := S.rowsC110 f sum t
  have div := S.divSize110 f.toFrame sw (.inr rows)
  obtain ⟨rfl,eq,_⟩ := S.fix110 big f t.tall t.lower full div
  exact S.lastC110 f eq t.tall rows full big.asym

theorem pairClosed110 : PairCase109 := unitEquiv110.mp unitClosed110

theorem shortClosed110 {L G} (big : S.LargeAS L G) (vis : S.Visible107 L G)
    (f : S.Short108 a b x y c k l) : False := by
  obtain ⟨p,hp,hq⟩ := S.outer108 big f.1
  have ne := S.outsideNe109 big f hp
  exact pairClosed110 S L G big vis a b x y c k l p (S.F-p) f hp hq (by omega)
    (S.tighten109 big f hp hq (by omega)) (by omega)

theorem patterns110 : PatternsCase108 ↔ StairCase109 :=
  ⟨fun t => (reduce109.mp t).2,fun t => reduce109.mpr ⟨pairClosed110,t⟩⟩

theorem conclude110 (s : StairCase109) (y0 : After108)
    (a0 : AlignedVisible107) (e0 : ExchangeCase) : P20.Goal :=
  final110 unitClosed110 s y0 a0 e0
end P20.NS
