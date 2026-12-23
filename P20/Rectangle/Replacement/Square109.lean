module

public import P20.Rectangle.Replacement.TightEdge109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem square109 {L G} (t : S.LargeAS L G) (r : S.Short108 a b x y c k l)
    (hp : S.Outer108 a b x y k l p) (sum : p+p=S.F) : k=2 ∧ l=2 := by
  obtain ⟨_,_,f,s⟩ := S.tighten109 t r hp hp sum
  rcases S.midLimit109 f hp.1 sum (t.no a c f.ha f.hk) s with w|w|w
  · exact w
  · exact S.edgeSmall109 f hp.1 sum w
  exact (S.edgeSmall109 (S.mixAxis109 f) hp.1 sum w).symm

def PairCase109 := ∀ T : NS, ∀ L G, T.LargeAS L G → T.Visible107 L G →
  ∀ a b x y c k l p q, T.Short108 a b x y c k l →
    T.Outer108 a b x y k l p → T.Outer108 a b x y k l q → p+q=T.F →
    T.Tight109 a b x y c p q k l → p≠q → False

def SquareCase109 := ∀ T : NS, ∀ L G, T.LargeAS L G → T.Visible107 L G →
  ∀ a b x y c p, T.Short108 a b x y c 2 2 →
    T.Outer108 a b x y 2 2 p → p+p=T.F →
    T.Tight109 a b x y c p p 2 2 → False

theorem squareSplit109 : TightCase109 ↔ PairCase109 ∧ SquareCase109 := by
  constructor
  · intro h
    constructor
    · intro T L G t v a b x y c k l p q r hp hq sum w _
      rw [show q=T.F-p by omega] at hq w
      exact h T L G t v a b x y c k l p r hp hq w
    intro T L G t v a b x y c p r hp sum w
    apply h T L G t v a b x y c 2 2 p r hp
    · rw [show T.F-p=p by omega];exact hp
    rw [show T.F-p=p by omega];exact w
  rintro ⟨pair,square⟩ T L G t v a b x y c k l p r hp hq w
  by_cases mid : p+p=T.F
  · obtain ⟨rfl,rfl⟩ := T.square109 t r hp mid
    rw [show T.F-p=p by omega] at w
    exact square T L G t v a b x y c p r hp mid w
  exact pair T L G t v a b x y c k l p (T.F-p) r hp hq (by omega) w (by omega)

theorem sufficient109 (p : PairCase109) (m : SquareCase109) (s : StairCase109)
    (y : After108) (a : AlignedVisible107) (e : ExchangeCase) : P20.Goal :=
  final109 (squareSplit109.mpr ⟨p,m⟩) s y a e
end P20.NS
