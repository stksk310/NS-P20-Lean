module

public import P20.Rectangle.Flat.RowCut113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v A a b c x d : Int}

structure Last113 (g : List Int) (a b c x d A : Int) : Prop
    extends S.Stage113 g a b c x d A where
  cut : ¬ S.mem (S.F-A+d-A)
  col : S.Single (S.F-A+d) x →
    ∃ m k, 0<m ∧ m<k ∧ S.F-A+d=mult x m ∧ A=mult x k ∧ S.Critical x (k+1)
  row : ∀ i, S.Atom i → (i=a ∨ i=b ∨ i=c) → S.Single (S.F-A+d) i →
    ∃ m, S.F-A+d=mult i m ∧ 0<m ∧
      (S.Critical i (m+1) ∨ (S.Critical i (m+2) ∧ S.Entry (S.F-(A-i)) d i))

def LastCase113 := ∀ S : NS, ∀ l g, S.LargeAS l g →
  ∀ a b c x d A, S.Last113 g a b c x d A → False

theorem lastEquiv113 : LastCase113 ↔ StageCase113 := by
  constructor
  · intro h S l g t vis nc a b c x d A f
    exact h S l g t a b c x d A ⟨f,S.cut113 t vis nc f.toTriad113 f.count,
      S.cutX113 t vis nc f.toTriad113 f.count,fun _ => S.rowCut113 t f.toTriad113⟩
  intro h S l g t a b c x d A f
  exact h S l g t (S.visibleAll113 t) (S.crossFree113 t) a b c x d A f.toStage113

theorem reduce113 (u : LastCase113) (w : AfterTwo113)
    (a : AlignedVisible107) (e : ExchangeCase) : P20.Goal :=
  conclude113 (lastEquiv113.mp u) w a e
end
end P20.NS
