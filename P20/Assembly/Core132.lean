module

public import P20.SingleCell.Base125
public import P20.Assembly.Rest129

@[expose] public section

/-!
# E132C Core132: the E102-B entry follows from `nn` and `mn`

E120-T §4 (paper) notes that the last configuration of `twice` (single cell in column `x`,
an empty column `z`, two other colours with exclusive columns `y1, y2` and one common column `w`)
is excluded by NN when both colours are non-midpoints and by MN when one is the midpoint.
Here this is checked in Lean: `coreOf132` has literally the statement of E123A's `Core123`
(with `S.Has` unfolded), so `Core123` is not an independent obligation.
`Core123` does not carry `TwoInputs`; it is recovered from `LastCase114` (closed by `lastCase115`).
-/
namespace P20.NS
noncomputable section
open Classical
variable {S : NS} {l g : List Int}

/-- Two inputs per column for every large AS configuration, once the three-input case is closed. -/
theorem twoInputs132 (u : LastCase114) (t : S.LargeAS l g) (nc : S.NoCross) : S.TwoInputs g := by
  apply (S.twoIff113 t nc).mpr
  rintro ⟨z, e⟩
  obtain ⟨a, b, c, d, A, f⟩ := S.stage113 t (S.visibleAll113 t) nc e
  exact lastEquiv113.mp (lastStep114 u) S l g t (S.visibleAll113 t) nc a b c z d A f

/-- Colour `{c, F-c}` has an entry in column `y` (E123A's `Has`). -/
def Has132 (S : NS) (c y : Int) : Prop := (∃ h, S.Entry c h y) ∨ ∃ h, S.Entry (S.F - c) h y

theorem same132 {c d y : Int} (e : S.exclusive113 c y) (hd : S.Has132 d y)
    (cl : c + c ≤ S.F) (dl : d + d ≤ S.F) : d = c := by
  obtain ⟨_, _, only⟩ := e
  rcases hd with ⟨h, eh⟩ | ⟨h, eh⟩ <;> rcases only _ _ eh with e | e <;> omega

theorem own132 {c y : Int} (e : S.exclusive113 c y) : S.Has132 c y := by
  obtain ⟨_, ⟨r, h, orEq, er⟩, _⟩ := e
  rcases orEq with rfl | rfl
  · exact .inl ⟨h, er⟩
  · exact .inr ⟨h, er⟩

/-- Colour `c` lives exactly in its exclusive column `y` and the common column `w`; the other
    colour `c'` also lives in `w`. -/
structure End132 (S : NS) (l g : List Int) (c c' y w : Int) : Prop where
  t : S.LargeAS l g
  mc : c ∈ l
  mc' : c' ∈ l
  le : c + c ≤ S.F
  le' : c' + c' ≤ S.F
  ne : c ≠ c'
  my : y ∈ g
  mw : w ∈ g
  yw : y ≠ w
  ex : S.exclusive113 c y
  hw : S.Has132 c w
  hw' : S.Has132 c' w
  cols : ∀ v ∈ g, S.Has132 c v → v = y ∨ v = w

namespace End132
variable {c c' y w : Int} (E : S.End132 l g c c' y w)
include E

theorem has {v : Int} (mv : v ∈ g) : S.Has132 c v ↔ v = y ∨ v = w := by
  refine ⟨E.cols v mv, ?_⟩
  rintro (rfl | rfl)
  · exact own132 E.ex
  · exact E.hw

theorem lowCount (lo : S.Low c) (lo' : S.Low c') : S.degree l w ≠ 1 := by
  intro one
  exact E.ne (numUnique (q := fun v => S.Counted v w) E.t.complete.1 (by unfold degree at one; omega)
    E.mc E.mc' ⟨lo, E.hw⟩ ⟨lo', E.hw'⟩)

theorem degY (lo : S.Low c) : S.degree l y = 1 := by
  have := numExact (q := fun v => S.Counted v y) (d := [c]) E.t.complete.1 (by
    intro v
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro rfl; exact ⟨E.mc, lo, own132 E.ex⟩
    · rintro ⟨_, lv, hv⟩
      exact same132 E.ex hv E.le (by unfold Low at lv; omega)) (by simp)
  simpa [degree] using this

theorem noMidY (lo : S.Low c) : ¬ S.CenterAt y := by
  rintro ⟨f, h, mf, ef⟩
  have := same132 E.ex (.inl ⟨h, ef⟩) E.le (by unfold Mid at mf; omega)
  unfold Low at lo; unfold Mid at mf; omega

/-- `c` is thin as soon as the common column is not one of its stamps. -/
theorem thin (lo : S.Low c) (no : ¬ (S.degree l w = 1 ∧ ¬ S.CenterAt w)) : S.Thin l g c := by
  constructor
  · have := numExact (q := S.Counted c) (d := [y, w]) E.t.nd (by
      intro v
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · intro h
        have mv : v ∈ g := h.elim (fun e => e ▸ E.my) (fun e => e ▸ E.mw)
        exact ⟨mv, lo, (E.has mv).mpr h⟩
      · rintro ⟨mv, _, hv⟩; exact (E.has mv).mp hv) (by simp [E.yw])
    simpa [seen] using this
  · have := numExact (q := fun v => S.Counted c v ∧ S.degree l v = 1 ∧ ¬ S.CenterAt v)
      (d := [y]) E.t.nd (by
      intro v
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · rintro rfl; exact ⟨E.my, ⟨lo, own132 E.ex⟩, E.degY lo, E.noMidY lo⟩
      · rintro ⟨mv, ⟨_, hv⟩, rest⟩
        rcases (E.has mv).mp hv with e | e
        · exact e
        · subst e; exact (no rest).elim) (by simp)
    simpa [stamps] using this

theorem nnEnd (lo : S.Low c) (lo' : S.Low c') (nm : ¬ S.CenterAt w) : S.NNEnd l g c :=
  ⟨E.thin lo (fun h => E.lowCount lo lo' h.1),
    w, E.mw, ⟨lo, E.hw⟩, nm, c', E.mc', E.ne.symm, lo', E.hw'⟩

end End132

/-- The midpoint colour `c` with one mark and one edge, `c'` thin: excluded by `mn`. -/
theorem midEnd132 (mn : MN129) (nc : S.NoCross) (two : S.TwoInputs g) {c c' y y' w : Int}
    (E : S.End132 l g c c' y w) (E' : S.End132 l g c' c y' w) (len : l.length = 5)
    (mid : S.Mid c) : False := by
  have lo' : S.Low c' := by
    have := E.ne; have := E.le'; unfold Mid at mid; unfold Low; omega
  have center {v : Int} (h : S.CenterAt v) : S.Has132 c v := by
    obtain ⟨f, h, mf, ef⟩ := h
    have : f = c := by unfold Mid at mf mid; omega
    exact .inl ⟨h, this ▸ ef⟩
  have centerOf {v : Int} (h : S.Has132 c v) : S.CenterAt v := by
    have : S.F - c = c := by unfold Mid at mid; omega
    rcases h with ⟨h, e⟩ | ⟨h, e⟩
    · exact ⟨c, h, mid, e⟩
    · exact ⟨c, h, mid, this ▸ e⟩
  have posW : 0 < S.degree l w := (numPos E.t.complete.1).mpr ⟨c', E.mc', lo', E'.hw⟩
  have zeroY : S.degree l y = 0 := numZero (by
    rintro v _ ⟨lv, hv⟩
    have := same132 E.ex hv E.le (by unfold Low at lv; omega)
    unfold Low at lv; unfold Mid at mid; omega)
  have mark1 : num g (S.mark l) = 1 := by
    have := numExact (q := S.mark l) (d := [y]) E.t.nd (by
      intro v
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · rintro rfl; exact ⟨E.my, centerOf (own132 E.ex), zeroY⟩
      · rintro ⟨mv, cv, dv⟩
        rcases (E.has mv).mp (center cv) with e | e
        · exact e
        · subst e; omega) (by simp)
    simpa using this
  have center2 : num g S.CenterAt = 2 := by
    have := numExact (q := S.CenterAt) (d := [y, w]) E.t.nd (by
      intro v
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · intro h
        have mv : v ∈ g := h.elim (fun e => e ▸ E.my) (fun e => e ▸ E.mw)
        exact ⟨mv, centerOf ((E.has mv).mpr h)⟩
      · rintro ⟨mv, cv⟩; exact (E.has mv).mp (center cv)) (by simp [E.yw])
    simpa using this
  exact mn S l g E.t (S.visibleAll113 E.t) nc two len mark1 center2
    ⟨w, (E.t.atoms w).mp E.mw, centerOf E.hw, posW⟩ c' E.mc' lo'
    (E'.thin lo' (fun h => h.2 (centerOf E.hw)))

/-- **`Core123` from `nn` and `mn`** (statement of E123A `Core123`, `S.Has` = `S.Has132`). -/
theorem coreOf132 (u : LastCase114) (nn : NN129) (mn : MN129) :
    ∀ S : NS, ∀ l g p q a x i j k m, S.SingleCell125 l g p q a x i j k m →
    ∀ z c1 c2 y1 y2 w, z ∈ g → ¬ S.FullAt z →
      c1 ∈ l → c2 ∈ l → c1 + c1 ≤ S.F → c2 + c2 ≤ S.F → c1 ≠ c2 →
      c1 ≠ p → c1 ≠ q → c2 ≠ p → c2 ≠ q →
      y1 ∈ g → y2 ∈ g → w ∈ g →
      S.exclusive113 c1 y1 → S.exclusive113 c2 y2 → S.Has132 c1 w → S.Has132 c2 w →
      [x, z, y1, y2, w].Nodup →
      (∀ c ∈ l, c = p ∨ c = q ∨ c = c1 ∨ c = S.F - c1 ∨ c = c2 ∨ c = S.F - c2) → False := by
  intro S l g p q a x i j k m C z c1 c2 y1 y2 w mz nz mc1 mc2 l1 l2 c12 c1p c1q c2p c2q
    my1 my2 mw x1 x2 h1 h2 dist only
  have two := twoInputs132 u C.t C.nc
  have hpq := C.pq
  have hne := C.pqNe
  have mx : x ∈ g := (C.t.atoms x).mpr C.exX.1
  have cover : ∀ v ∈ g, v = x ∨ v = z ∨ v = y1 ∨ v = y2 ∨ v = w := by
    intro v mv
    apply Classical.byContradiction; intro no
    have := subLength (v :: [x, z, y1, y2, w]) g (List.nodup_cons.mpr ⟨by simpa using no, dist⟩) (by
      intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
    have := C.t.len
    simp only [List.length_cons, List.length_nil] at *; omega
  have notX : ∀ c, c ≠ p → c ≠ q → ¬ S.Has132 c x := by
    intro c cp cq hd
    obtain ⟨_, _, o⟩ := C.exX
    rcases hd with ⟨h, eh⟩ | ⟨h, eh⟩ <;> rcases o _ _ eh with e | e <;> omega
  have notZ : ∀ c, ¬ S.Has132 c z := by
    rintro c (⟨h, e⟩ | ⟨h, e⟩) <;> exact nz ⟨_, _, e⟩
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at dist
  have E1 : S.End132 l g c1 c2 y1 w := by
    refine ⟨C.t, mc1, mc2, l1, l2, c12, my1, mw, dist.2.2.1.2, x1, h1, h2, ?_⟩
    intro v mv hv
    rcases cover v mv with rfl | rfl | e | rfl | e
    · exact (notX _ c1p c1q hv).elim
    · exact (notZ _ hv).elim
    · exact .inl e
    · exact (c12 (same132 x2 hv l2 l1)).elim
    · exact .inr e
  have E2 : S.End132 l g c2 c1 y2 w := by
    refine ⟨C.t, mc2, mc1, l2, l1, c12.symm, my2, mw, dist.2.2.2.1, x2, h2, h1, ?_⟩
    intro v mv hv
    rcases cover v mv with rfl | rfl | rfl | e | e
    · exact (notX _ c2p c2q hv).elim
    · exact (notZ _ hv).elim
    · exact (c12 (same132 x1 hv l1 l2).symm).elim
    · exact .inl e
    · exact .inr e
  by_cases m1 : S.Mid c1
  · have len : l.length = 5 := by
      have := C.t.big
      have := subLength l [p, q, c1, c2, S.F - c2] C.t.complete.1 (by
        intro v hv
        have := only v hv
        unfold Mid at m1
        simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega)
      simp only [List.length_cons, List.length_nil] at this; omega
    exact midEnd132 mn C.nc two E1 E2 len m1
  by_cases m2 : S.Mid c2
  · have len : l.length = 5 := by
      have := C.t.big
      have := subLength l [p, q, c1, c2, S.F - c1] C.t.complete.1 (by
        intro v hv
        have := only v hv
        unfold Mid at m2
        simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega)
      simp only [List.length_cons, List.length_nil] at this; omega
    exact midEnd132 mn C.nc two E2 E1 len m2
  have lo1 : S.Low c1 := by unfold Mid at m1; unfold Low; omega
  have lo2 : S.Low c2 := by unfold Mid at m2; unfold Low; omega
  have nm : ¬ S.CenterAt w := by
    rintro ⟨f, h, mf, ef⟩
    have := only f ((C.t.complete.2 f).mpr ef.1)
    unfold Mid at mf m1 m2; omega
  exact c12 (nn S l g C.t (S.visibleAll113 C.t) C.nc two c1 mc1 c2 mc2
    (E1.nnEnd lo1 lo2 nm) (E2.nnEnd lo2 lo1 nm))

end
end P20.NS
