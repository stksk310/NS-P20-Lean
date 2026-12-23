module

public import P20.SingleCell.Close124

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS)

/-!
# E124P Paired124: Top-level E120-P theorems and E123A single-cell entry bridge

Main theorems (unconditional under `LargeAS` and `NoCross`; standard three axioms only):
1. `noPaired124`: If a low colour `{p, F-p}` appears in only one column (`seen g p = 1`),
   it cannot have complementary entries `Entry p a x` and `Entry (F-p) b x` in that column.
2. `singleCell124`: Under the same hypotheses, the unique column `x` holds a single entry
   `Entry r a x` (with `r ∈ {p, F-p}`), and satisfies every hypothesis of E123A's `Cell88`
   (five-atom frame, non-midpoint, unique entry on `r`, no entry on `F-r`, `K_x = {a}`,
   no atom-difference PF).
-/

/-- Helper: given `LargeAS l g`, `NoCross`, `p ∈ l`, `Low p`, `seen g p = 1`,
    extract the unique column `x` and its exclusivity. -/
theorem uniqueExclusiveCol124 {l g : List Int} {p : Int}
    (t : S.LargeAS l g) (nc : S.NoCross) (mp : p ∈ l) (lo : S.Low p)
    (one : S.seen g p = 1) :
    ∃ x, S.Atom x ∧ S.exclusive113 p x ∧
      ∀ z, S.Atom z → (∃ h, S.Entry p h z) ∨ (∃ h, S.Entry (S.F - p) h z) → z = x := by
  have o := S.owned120 t nc p mp (Int.le_of_lt lo)
  obtain ⟨x, mx, ex⟩ := (numPos t.nd).mp o
  have hx := (t.atoms x).mp mx
  have cx : S.Counted p x := by
    obtain ⟨_, ⟨r, i, orEq, er⟩, _⟩ := ex
    refine ⟨lo, ?_⟩
    rcases orEq with rfl | rfl
    · exact .inl ⟨i, er⟩
    · exact .inr ⟨i, er⟩
  refine ⟨x, hx, ex, ?_⟩
  intro z hz h
  have cz : S.Counted p z := ⟨lo, h⟩
  exact numUnique (q := S.Counted p) t.nd (by unfold seen at one; omega)
    ((t.atoms z).mpr hz) mx cz cx

/-- **E120-P (Paired-cell exclusion)**: in a five-generated almost symmetric numerical
    semigroup of type ≥ 6 without crossings, if a non-midpoint colour `{p, F - p}`
    appears in only one column (`seen g p = 1`), it cannot hold complementary entries
    `Entry p a x` and `Entry (F - p) b x`. -/
theorem noPaired124 {l g : List Int} {p a b x : Int}
    (t : S.LargeAS l g) (nc : S.NoCross) (mp : p ∈ l) (lo : S.Low p)
    (one : S.seen g p = 1) (ea : S.Entry p a x) (eb : S.Entry (S.F - p) b x) : False := by
  obtain ⟨x', hx', ex', onlyCol⟩ := S.uniqueExclusiveCol124 t nc mp lo one
  have hp := ea.1
  have hq := eb.1
  have ha := ea.2.1
  have hb := eb.2.1
  -- x is an atom (from atSingle)
  have hx : S.Atom x := by
    obtain ⟨y, hy, uy⟩ := S.anyUse (hp.1.2 a ha.1 ha.2.1) (by
      have := S.pfPositive hp.1; have := ha.2.1; omega)
    exact (ea.2.2 y hy uy) ▸ hy
  have xx' : x = x' := onlyCol x hx (.inl ⟨a, ea⟩)
  subst xx'
  -- Build a 5-atom frame starting with x, a, b
  have eqAB := S.sameColumn hx ea eb
  have pqNe : p ≠ S.F - p := by unfold Low at lo; omega
  have abNe : a ≠ b := fun h => pqNe (by omega)
  have axNe : a ≠ x := fun h => by
    subst a; exact S.noLoop hp.1 x (S.atSingle hp.1 hx ea.2.2)
  have bxNe : b ≠ x := fun h => by
    subst b; exact S.noLoop hq.1 x (S.atSingle hq.1 hx eb.2.2)
  have five : S.Five := ⟨g, t.nd, t.len, t.atoms⟩
  obtain ⟨i, j, k', fr0⟩ := S.frameExists five hx ha (Ne.symm axNe)
  -- Move b to the 3rd slot of the frame
  have hbIn : b = i ∨ b = j ∨ b = k' := by
    rcases fr0.gen b hb with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact absurd rfl bxNe
    · exact absurd rfl (Ne.symm abNe)
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  obtain ⟨c, d, fr⟩ : ∃ c d, S.Frame x a b c d := by
    rcases hbIn with rfl | rfl | rfl
    · exact ⟨j, k', fr0⟩
    · exact ⟨i, k', S.swapIJ fr0⟩
    · refine ⟨i, j, fr0.ha, fr0.hx, fr0.hk, fr0.hi, fr0.hj, ?_, ?_⟩
      · intro z hz; rcases fr0.gen z hz with h | h | h | h | h <;> simp [h]
      · have p1 : [x, a, i, j, b].Perm [x, a, i, b, j] :=
          (((List.Perm.swap b j []).cons i).cons a).cons x
        have p2 : [x, a, i, b, j].Perm [x, a, b, i, j] :=
          ((List.Perm.swap b i [j]).cons a).cons x
        exact (p1.trans p2).nodup_iff.mp fr0.nd
  obtain ⟨_, _, m, critX, hA⟩ := (S.entryIff hx).mp ea
  have kGe : 2 ≤ m := S.occupiedLong five t.asym t.complete t.big hx ⟨p, a, ea⟩ critX
  have P : S.Paired124 l g p (S.F - p) x a b c d m :=
    ⟨t, nc, fr, hp, hq, by omega, pqNe, onlyCol, ex', ea, eb, critX, hA, kGe⟩
  exact pairedFalse124 P

/-- **Single-cell bridge for E123A (`Cell88`)**: under the exact hypotheses of `noPaired124`,
    there exist an oriented label `r ∈ {p, F - p}` and a five-atom frame `a, x, i, j, k`
    such that `r + a = D_x` is the sole entry of colour `{p, F - p}` (with no entries on
    `F - r`), `K_x = {a}`, and no atom difference is a proper PF. -/
theorem singleCell124 {l g : List Int} {p : Int}
    (t : S.LargeAS l g) (nc : S.NoCross) (mp : p ∈ l) (lo : S.Low p)
    (one : S.seen g p = 1) :
    ∃ r a x i j k,
      (r = p ∨ r = S.F - p) ∧
      S.AS ∧
      S.Frame a x i j k ∧
      S.P r ∧
      r + r ≠ S.F ∧
      S.Entry r a x ∧
      (∀ s y, S.Entry r s y → s = a) ∧
      (∀ s y, ¬ S.Entry (S.F - r) s y) ∧
      (∀ h, S.Atom h → S.P (r + a - h) → h = a) ∧
      (∀ y z, S.Atom y → S.Atom z → ¬ S.P (y - z)) := by
  obtain ⟨x, hx, ex, onlyCol⟩ := S.uniqueExclusiveCol124 t nc mp lo one
  obtain ⟨_, ⟨r, a, orEq, era⟩, exOnly⟩ := ex
  have hr := era.1
  have ha := era.2.1
  have mid : r + r ≠ S.F := by
    unfold Low at lo
    rcases orEq with rfl | rfl <;> omega
  have axNe : a ≠ x := fun h => by
    subst a; exact S.noLoop hr.1 x (S.atSingle hr.1 hx era.2.2)
  have five : S.Five := ⟨g, t.nd, t.len, t.atoms⟩
  obtain ⟨i, j, k, fr⟩ := S.frameExists five ha hx axNe
  have onlyColR : ∀ z, S.Atom z → (∃ h, S.Entry r h z) ∨ (∃ h, S.Entry (S.F - r) h z) → z = x := by
    intro z hz h
    apply onlyCol z hz
    rcases orEq with rfl | rfl
    · exact h
    · rw [show S.F - (S.F - p) = p by omega] at h
      exact h.symm
  have onlyP : ∀ s y, S.Entry r s y → s = a := by
    intro s y es
    have hy : S.Atom y := by
      obtain ⟨z, hz, uz⟩ := S.anyUse (es.1.1.2 s es.2.1.1 es.2.1.2.1) (by
        have := S.pfPositive es.1.1; have := es.2.1.2.1; omega)
      exact (es.2.2 z hz uz) ▸ hz
    have yx := onlyColR y hy (.inl ⟨s, es⟩)
    subst y
    have eq := S.sameColumn hx es era
    omega
  have onlyQ : ∀ s y, ¬ S.Entry (S.F - r) s y := by
    intro s y es
    have hy : S.Atom y := by
      obtain ⟨z, hz, uz⟩ := S.anyUse (es.1.1.2 s es.2.1.1 es.2.1.2.1) (by
        have := S.pfPositive es.1.1; have := es.2.1.2.1; omega)
      exact (es.2.2 z hz uz) ▸ hz
    have yx := onlyColR y hy (.inr ⟨s, es⟩)
    subst y
    rcases orEq with rfl | rfl
    · exact S.noPaired124 t nc mp lo one era es
    · rw [show S.F - (S.F - p) = p by omega] at es
      exact S.noPaired124 t nc mp lo one es era
  have kx : ∀ h, S.Atom h → S.P (r + a - h) → h = a := by
    intro h hh hp'
    have eh : S.Entry (r + a - h) h x :=
      ⟨hp', hh, by rw [show r + a - h + h = r + a by omega]; exact era.2.2⟩
    have mem : r + a - h = r ∨ r + a - h = S.F - r := by
      rcases exOnly _ _ eh with h1 | h1
      · rcases orEq with rfl | rfl
        · exact .inl h1
        · exact .inr (by omega)
      · rcases orEq with rfl | rfl
        · exact .inr h1
        · exact .inl (by omega)
    rcases mem with h1 | h1
    · omega
    · exfalso; rw [h1] at eh; exact onlyQ h x eh
  exact ⟨r, a, x, i, j, k, orEq, t.asym, fr, hr, mid, era, onlyP, onlyQ, kx, t.no⟩

end
end P20.NS
