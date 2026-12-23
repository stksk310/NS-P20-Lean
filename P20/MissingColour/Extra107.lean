module

public import P20.MissingColour.Mono107

@[expose] public section

namespace P20.NS
noncomputable section
variable (S : NS) {l g : List Int} {p : Int}

def Visible107 (l g : List Int) :=
  (∀ p∈l, S.Low p → 1≤S.seen g p) ∧
  (∀ p∈l, S.Mid p → ∃ z∈g, S.CenterAt z)

structure Remaining107 (l g : List Int) : Prop where
  cross : S.NoCross
  two : S.TwoInputs g
  twice : ∀ p∈l, S.Low p → 2≤S.seen g p
  unpack : ∀ p∈l, p+p≤S.F → S.Packed g p → S.Packed g (S.F-p) → False
  nn : ∀ p∈l, ∀ q∈l, S.NNEnd l g p → S.NNEnd l g q → p=q
  mn : l.length=5 → num g (S.mark l)=1 → num g S.CenterAt=2 → S.edge l →
    ∀ p∈l, S.Low p → ¬S.Thin l g p

theorem mono107 (t : S.LargeAS l g) (h : S.Remaining107 l g) (mp : p∈l)
    (le : p+p≤S.F) (a : S.Alien p) (b : S.Alien (S.F-p)) : False := by
  have hp := (t.complete.2 _).mp mp
  exact h.unpack p mp le (S.packedOfAlien t h.cross hp a b)
    (S.packedOfAlien t h.cross (S.reflect t.asym hp) b (by
      rw [show S.F-(S.F-p)=p by omega]; exact a))

theorem config107 (t : S.LargeAS l g) (h : S.Remaining107 l g) : S.Config l g := by
  refine ⟨h.two,?_,S.centerCap107 ⟨g,t.nd,t.len,t.atoms⟩ t.asym h.cross t.nd t.atoms,
    h.twice,?_,h.nn,h.mn⟩
  · intro p mp m
    apply Classical.byContradiction
    intro no
    have a := S.alienMid t ((t.complete.2 _).mp mp) m no
    unfold Mid at m
    exact S.mono107 t h mp (by omega) a (by rw [show S.F-p=p by omega];exact a)
  intro p mp low
  apply Classical.byContradiction
  intro no
  exact S.mono107 t h mp (Int.le_of_lt low)
    (S.alienLow t mp low no (.inl rfl)) (S.alienLow t mp low no (.inr rfl))

def TablesCase107 := ∀ T : NS, ∀ l g, T.LargeAS l g → T.Visible107 l g → T.Remaining107 l g

theorem visible107 (v : TablesCase107) : VisibleCase :=
  fun T l g t a b => T.config107 t (v T l g t ⟨a,b⟩)

theorem sufficientTables107 (v : TablesCase107) (a : AlignedCase) (e : ExchangeCase) :
    P20.Goal := sufficientVisible (visible107 v) a e
end
end P20.NS
