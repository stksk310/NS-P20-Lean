module

public import P20.SingleCell.MidCell123
public import P20.Owned.Own120

@[expose] public section

/-!
# E123A MidBridge123: entry to the midpoint single cell

A midpoint colour `f = F/2` of a crossing-free large AS configuration that appears in exactly one
column is a `MidCell` (`owned120` gives an exclusive column; one column then forces one input and
`K_x = {a}`). Combined with `e88mid` this puts it in one of the six single tables with one of the
121 selections. Note: `seen` counts only low colours, so the column count of a midpoint is
`num g (S.MidCol f)`.
-/
namespace P20.Chk
open P20 P20.NS

/-- Columns in which the colour `f` has an entry. -/
def _root_.P20.NS.MidCol (S : NS) (f z : Int) : Prop := ∃ h, S.Entry f h z

theorem midCell123 {S : NS} {l g : List Int} {f : Int}
    (t : S.LargeAS l g) (nc : S.NoCross) (mf : f ∈ l) (md : S.Mid f)
    (one : num g (S.MidCol f) = 1) :
    ∃ a x i j k, MidCell S a x i j k f ∧ x ∈ g := by
  have o := S.owned120 t nc f mf (by unfold Mid at md; omega)
  obtain ⟨x, mx, ex⟩ := (numPos t.nd).mp o
  have hx := (t.atoms x).mp mx
  obtain ⟨_, ⟨r, a, orEq, era⟩, exOnly⟩ := ex
  have rf : r = f := by unfold Mid at md; rcases orEq with h | h <;> omega
  subst rf
  have hr := era.1
  have ha := era.2.1
  have axNe : a ≠ x := fun h => by
    subst a; exact S.noLoop hr.1 x (S.atSingle hr.1 hx era.2.2)
  have five : S.Five := ⟨g, t.nd, t.len, t.atoms⟩
  obtain ⟨i, j, k, fr⟩ := S.frameExists five ha hx axNe
  have onlyP : ∀ s y, S.Entry r s y → s = a := by
    intro s y es
    have hy : S.Atom y := by
      obtain ⟨z, hz, uz⟩ := S.anyUse (es.1.1.2 s es.2.1.1 es.2.1.2.1) (by
        have := S.pfPositive es.1.1; have := es.2.1.2.1; omega)
      exact (es.2.2 z hz uz) ▸ hz
    have yx : y = x := numUnique (q := S.MidCol r) t.nd (by omega)
      ((t.atoms y).mpr hy) mx ⟨s, es⟩ ⟨a, era⟩
    subst y
    have eq := S.sameColumn hx es era
    omega
  have kx : ∀ h, S.Atom h → S.P (r + a - h) → h = a := by
    intro h hh hp'
    have eh : S.Entry (r + a - h) h x :=
      ⟨hp', hh, by rw [show r + a - h + h = r + a by omega]; exact era.2.2⟩
    unfold Mid at md
    rcases exOnly _ _ eh with h1 | h1 <;> omega
  exact ⟨a, x, i, j, k, ⟨t.asym, fr, hr, md, era, onlyP, kx, t.no⟩, mx⟩

/-- **Midpoint single six tables, configuration form**: a midpoint colour in exactly one column has
    (after naming the atoms) one of the six tables `midTabs` and a realised selection in `M121`. -/
theorem e88midOf {S : NS} {l g : List Int} {f : Int}
    (t : S.LargeAS l g) (nc : S.NoCross) (mf : f ∈ l) (md : S.Mid f)
    (one : num g (S.MidCol f) = 1) :
    ∃ a x i j k tb sel, MidCell S a x i j k f ∧ x ∈ g ∧ tb < 6 ∧
      tab5 S a x i j k f = midTabs.getD tb [] ∧ (tb, sel) ∈ M121 ∧
      ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i j k) f f r sw cs ∧
        (r = 0 → ∀ c ∈ cs, 2 ≤ c) := by
  obtain ⟨a, x, i, j, k, C, mx⟩ := midCell123 t nc mf md one
  obtain ⟨i', j', k', tb, sel, C', h1, h2, h3, h4⟩ := e88mid C
  exact ⟨a, x, i', j', k', tb, sel, C', mx, h1, h2, h3, h4⟩

end P20.Chk
