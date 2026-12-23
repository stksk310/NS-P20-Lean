module

public import P20.Owned.Class120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS)
variable {S}

/-- E119R (R and M together): no colour of a large AS configuration without crossings is a
complementary Packed pair. -/
theorem unpack120 {l g : List Int} (t : S.LargeAS l g) (nc : S.NoCross) :
    ∀ p∈l, p+p≤S.F → S.Packed g p → S.Packed g (S.F-p) → False := by
  intro p mp _ a b
  have hp := (t.complete.2 _).mp mp
  by_cases mid : p + p = S.F
  · have own : ∀ p', S.P p' → p' ≠ p → ∃ z, S.exclusive113 p' z := by
      intro p' hp' ne
      have nm : p' + p' ≠ S.F := by omega
      have pos : 0 < num g (S.exclusive113 p') := by
        apply Classical.byContradiction; intro c
        have z : num g (S.exclusive113 p') = 0 := by
          have := numBounds g (S.exclusive113 p'); omega
        obtain ⟨a', b'⟩ := (S.rigid117 t nc hp').mpr z
        exact S.rigidPair t nc hp' nm a' b'
      obtain ⟨z, _, hz⟩ := (numPos (w := S.exclusive113 p') t.nd).mp pos
      exact ⟨z, hz⟩
    have pos := S.midOwn t nc hp mid own
    have := (S.rigid117 t nc hp).mp ⟨a, b⟩
    omega
  · exact S.rigidPair t nc hp mid a b

/-- **`Owned117` holds**: every colour at or below `F/2` owns an exclusive column. -/
theorem owned120 {l g : List Int} (t : S.LargeAS l g) (nc : S.NoCross) : S.Owned117 l g :=
  (S.unpackIff117 t nc).mp (S.unpack120 t nc)

variable (S)
/-- What remains of `Remaining117` once `own` is proved. -/
structure Rest120 (l g : List Int) : Prop where
  twice : ∀ p∈l, S.Low p → 2≤S.seen g p
  nn : ∀ p∈l, ∀ q∈l, S.NNEnd l g p → S.NNEnd l g q → p=q
  mn : l.length=5 → num g (S.mark l)=1 → num g S.CenterAt=2 → S.edge l →
    ∀ p∈l, S.Low p → ¬S.Thin l g p
variable {S}

def AfterTwo120 := ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g →
  S.NoCross → S.TwoInputs g → S.Rest120 l g

theorem afterTwo120 (w : AfterTwo120) : AfterTwo117 := fun S l g t v nc two =>
  have r := w S l g t v nc two
  ⟨nc, two, r.twice, S.owned120 t nc, r.nn, r.mn⟩

/-- Final connection after E120A: `own` is no longer an obligation. -/
theorem reduce120 (u : LastCase114) (w : AfterTwo120) (a : AlignedVisible107)
    (e : ExchangeCase) : P20.Goal :=
  reduce117 u (afterTwo120 w) a e

end
end P20.NS
