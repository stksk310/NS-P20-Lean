module

public import P20.Rectangle.Complement.Small112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

def Balanced112 := ∀ S : NS, ∀ L G, S.LargeAS L G → S.Visible107 L G →
  ∀ a b x y c k l d m R V T W p q,
    S.Duo112 a b x y c p q k l d l l m R V T W →
    d+m=k+1 → 2<l → S.Uses (p+c) b → S.Uses (q+c) b → False

theorem balancedEquiv112 : Balanced112 ↔ Narrow112 := by
  constructor
  · intro u S L G big vis a b x y c k l d e m R V T W p q D dk pc qc
    have f := D.f
    have g := D.g
    have := g.wide
    have hm := (S.endRange108 (S.flipAxis108 g.toRect108) g.ey).2
    have diag := S.diagonal108 (S.flipAxis108 f.toRect108) f.ey g.ey
    by_cases eq : m=k
    · subst m
      exact S.noSpecial112 D dk pc qc
    have : e=l := by omega
    subst e
    have dm := S.balance112 D dk (by omega) pc
    by_cases sm : l=2
    · subst l
      exact S.smallClosed112 D dm pc qc
    exact u S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D dm (by omega) pc qc
  intro u S L G big vis a b x y c k l d m R V T W p q D dm _ pc qc
  have := D.g.tall
  exact u S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D (by omega) pc qc

theorem final112 (h : Balanced112) (y0 : After108)
    (a0 : AlignedVisible107) (e0 : ExchangeCase) : P20.Goal :=
  complete112 (balancedEquiv112.mp h) y0 a0 e0

end P20.NS
