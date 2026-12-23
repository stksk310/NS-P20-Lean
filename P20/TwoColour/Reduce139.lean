module

public import P20.TwoColour.Common139
public import P20.TwoColour.Mid139
public import P20.SingleCell.Base124
public import P20.SingleCell.Spread123

@[expose] public section

/-! E139 (S13): it suffices to exclude pairs of single-cell colours with a common empty column.

    Let `{p, q}` sit in column `x` with empty column `z1`, and `{p2, q2}` in column `x2` with empty
    column `z2`, `z1 ≠ z2`.  A third colour `r` exists (`thirdColour124`) and owns an exclusive
    column (`owned120`).  The columns `x`, `x2`, `z1`, `z2` are four distinct atoms, and `r` can
    appear in none of them, so `r` appears in the fifth column only.  If `r` is the midpoint this
    contradicts `secondMid139`; otherwise `r` is a single-cell colour whose empty column is `z1` or
    `z2`, and `commonFalse139` applies to `(p, r)` or `(p2, r)`. -/
namespace P20.Chk
open P20 P20.NS

/-- Pigeonhole on the five atom indices. -/
theorem pigN : ∀ c1 ∈ [0, 1, 2, 3, 4], ∀ c2 ∈ [0, 1, 2, 3, 4], ∀ c3 ∈ [0, 1, 2, 3, 4],
    ∀ c4 ∈ [0, 1, 2, 3, 4], ∀ cw ∈ [0, 1, 2, 3, 4], ∀ cz ∈ [0, 1, 2, 3, 4],
    (c1 ≠ c2 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧ c2 ≠ c3 ∧ c2 ≠ c4 ∧ c3 ≠ c4) →
    (cw ≠ c1 ∧ cw ≠ c2 ∧ cw ≠ c3 ∧ cw ≠ c4) → (cz ≠ c1 ∧ cz ≠ c2 ∧ cz ≠ c3 ∧ cz ≠ c4) → cw = cz := by
  decide +kernel

variable {S : NS} {l g : List Int}

theorem atomIdx139 {a x i j k y : Int} (fr : S.Frame a x i j k) (hy : S.Atom y) :
    ∃ c, c < 5 ∧ y = atomF a x i j k c := by
  rcases fr.gen y hy with h | h | h | h | h
  · exact ⟨2, by omega, h⟩
  · exact ⟨0, by omega, h⟩
  · exact ⟨1, by omega, h⟩
  · exact ⟨3, by omega, h⟩
  · exact ⟨4, by omega, h⟩

/-- Among five atoms, two atoms that avoid four distinct atoms are equal. -/
theorem pig139 {a x i j k y1 y2 y3 y4 w z : Int} (fr : S.Frame a x i j k)
    (h1 : S.Atom y1) (h2 : S.Atom y2) (h3 : S.Atom y3) (h4 : S.Atom y4) (hw : S.Atom w) (hz : S.Atom z)
    (dy : y1 ≠ y2 ∧ y1 ≠ y3 ∧ y1 ≠ y4 ∧ y2 ≠ y3 ∧ y2 ≠ y4 ∧ y3 ≠ y4)
    (dw : w ≠ y1 ∧ w ≠ y2 ∧ w ≠ y3 ∧ w ≠ y4) (dz : z ≠ y1 ∧ z ≠ y2 ∧ z ≠ y3 ∧ z ≠ y4) : w = z := by
  obtain ⟨c1, l1, rfl⟩ := atomIdx139 fr h1
  obtain ⟨c2, l2, rfl⟩ := atomIdx139 fr h2
  obtain ⟨c3, l3, rfl⟩ := atomIdx139 fr h3
  obtain ⟨c4, l4, rfl⟩ := atomIdx139 fr h4
  obtain ⟨cw, lw, rfl⟩ := atomIdx139 fr hw
  obtain ⟨cz, lz, rfl⟩ := atomIdx139 fr hz
  have ne : ∀ s t, atomF a x i j k s ≠ atomF a x i j k t → s ≠ t := fun s t h e => h (e ▸ rfl)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dy
  obtain ⟨w1, w2, w3, w4⟩ := dw
  obtain ⟨z1, z2, z3, z4⟩ := dz
  have := pigN c1 (lt5 c1 l1) c2 (lt5 c2 l2) c3 (lt5 c3 l3) c4 (lt5 c4 l4) cw (lt5 cw lw) cz (lt5 cz lz)
    ⟨ne _ _ d1, ne _ _ d2, ne _ _ d3, ne _ _ d4, ne _ _ d5, ne _ _ d6⟩
    ⟨ne _ _ w1, ne _ _ w2, ne _ _ w3, ne _ _ w4⟩ ⟨ne _ _ z1, ne _ _ z2, ne _ _ z3, ne _ _ z4⟩
  rw [this]

/-- The third colour `r` lives in one column `zr`, distinct from `x`, `x2`, `z1`, `z2`. -/
theorem fifth139 {a x i j k x2 z1 z2 r p p2 : Int} (fr : S.Frame a x i j k)
    (ax2 : S.Atom x2) (a1 : S.Atom z1) (a2 : S.Atom z2)
    (d : x ≠ x2 ∧ x ≠ z1 ∧ x ≠ z2 ∧ x2 ≠ z1 ∧ x2 ≠ z2 ∧ z1 ≠ z2)
    (ex1 : ∀ q h, S.Entry q h x → q = p ∨ q = S.F - p)
    (ex2 : ∀ q h, S.Entry q h x2 → q = p2 ∨ q = S.F - p2)
    (n1 : ¬ S.FullAt z1) (n2 : ¬ S.FullAt z2)
    (dr : r ≠ p ∧ r ≠ S.F - p ∧ r ≠ p2 ∧ r ≠ S.F - p2) {zr : Int} (er : S.exclusive113 r zr) :
    (zr ≠ x ∧ zr ≠ x2 ∧ zr ≠ z1 ∧ zr ≠ z2) ∧ S.FullAt zr ∧
      ∀ w, S.Atom w → (∃ h, S.Entry r h w) ∨ (∃ h, S.Entry (S.F - r) h w) → w = zr := by
  have avoid : ∀ w, (∃ h, S.Entry r h w) ∨ (∃ h, S.Entry (S.F - r) h w) →
      w ≠ x ∧ w ≠ x2 ∧ w ≠ z1 ∧ w ≠ z2 := by
    intro w hw
    obtain ⟨s, h, hs, e⟩ : ∃ s h, (s = r ∨ s = S.F - r) ∧ S.Entry s h w := by
      rcases hw with ⟨h, e⟩ | ⟨h, e⟩
      · exact ⟨r, h, .inl rfl, e⟩
      · exact ⟨S.F - r, h, .inr rfl, e⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; rcases ex1 s h e with h' | h' <;> rcases hs with rfl | rfl <;> omega
    · rintro rfl; rcases ex2 s h e with h' | h' <;> rcases hs with rfl | rfl <;> omega
    · rintro rfl; exact n1 ⟨s, h, e⟩
    · rintro rfl; exact n2 ⟨s, h, e⟩
  obtain ⟨azr, ⟨s, h, hs, e⟩, _⟩ := er
  have hzr : (∃ h, S.Entry r h zr) ∨ (∃ h, S.Entry (S.F - r) h zr) := by
    rcases hs with rfl | rfl
    · exact .inl ⟨h, e⟩
    · exact .inr ⟨h, e⟩
  have dz := avoid zr hzr
  refine ⟨dz, ⟨s, h, e⟩, fun w hw ew => ?_⟩
  have dw := avoid w ew
  exact pig139 fr fr.hx ax2 a1 a2 hw azr d dw dz

theorem exclOf139 (t : S.LargeAS l g) (nc : S.NoCross) {r : Int} (hr : S.P r) (hle : r + r ≤ S.F) :
    ∃ zr, zr ∈ g ∧ S.exclusive113 r zr := by
  have pos := owned120 t nc r ((t.complete.2 r).mpr hr) hle
  refine Classical.byContradiction fun hn => ?_
  have := numZero (l := g) (q := S.exclusive113 r) (fun z hz h => hn ⟨z, hz, h⟩)
  omega

/-- The count of a property of columns that holds exactly at `zr`. -/
theorem numAt139 (t : S.LargeAS l g) {zr : Int} (hz : zr ∈ g) (Q : Int → Prop)
    (h : ∀ z, z ∈ g → (Q z ↔ z = zr)) : num g Q = 1 := by
  rw [numExact (d := [zr]) t.nd (by
    intro z; simp only [List.mem_singleton]
    constructor
    · intro e; rw [e]; exact ⟨hz, (h zr hz).mpr rfl⟩
    · rintro ⟨m, q⟩; exact (h z m).mp q) (by simp)]
  rfl

theorem dist139 {p3 r p q F : Int} (orEq : p3 = r ∨ p3 = F - r) (pq : p + q = F) (d1 : r ≠ p)
    (d2 : r ≠ F - p) : p3 ≠ p ∧ p3 ≠ q := by
  rcases orEq with rfl | rfl <;> omega

theorem twoSingle139 {p q a x i j k p2 q2 a2 x2 i2 j2 k2 : Int} {m m2 : Nat}
    (C1 : S.SingleCell125 l g p q a x i j k m) (C2 : S.SingleCell125 l g p2 q2 a2 x2 i2 j2 k2 m2)
    (hd : p2 ≠ p ∧ p2 ≠ q) : False := by
  obtain ⟨i1, j1, k1, u, hu, K1, B1, e1, m1, n1⟩ := colour134 C1
  obtain ⟨i3, j3, k3, v, hv, K2, B2, e2, m2, n2⟩ := colour134 C2
  by_cases hs : atomF a x i1 j1 k1 e1 = atomF a2 x2 i3 j3 k3 e2
  · exact commonFalse139 C1 C2 hd hu K1 B1 hv K2 B2 m1 n1 m2 n2 hs
  have pq := C1.pq
  have pq2 := C2.pq
  have fr := K1.C.fr
  generalize hz1 : atomF a x i1 j1 k1 e1 = z1 at n1 hs
  generalize hz2 : atomF a2 x2 i3 j3 k3 e2 = z2 at n2 hs
  have a1 : S.Atom z1 := hz1 ▸ frameAtom fr e1 (empties_lt u e1 m1)
  have a2' : S.Atom z2 := hz2 ▸ frameAtom K2.C.fr e2 (empties_lt v e2 m2)
  have Fx : S.FullAt x := ⟨p, a, C1.cell⟩
  have Fx2 : S.FullAt x2 := ⟨p2, a2, C2.cell⟩
  have hx : x2 ≠ x := by
    intro e
    rw [e] at C2
    rcases C1.exX.2.2 p2 a2 C2.cell with h | h
    · exact hd.1 h
    · exact hd.2 (by omega)
  have d : x ≠ x2 ∧ x ≠ z1 ∧ x ≠ z2 ∧ x2 ≠ z1 ∧ x2 ≠ z2 ∧ z1 ≠ z2 :=
    ⟨fun h => hx h.symm, fun h => n1 (h ▸ Fx), fun h => n2 (h ▸ Fx), fun h => n1 (h ▸ Fx2),
      fun h => n2 (h ▸ Fx2), hs⟩
  -- the third colour, written with its representative `r ≤ F/2`
  obtain ⟨r, hr, hle, dr⟩ : ∃ r, S.P r ∧ r + r ≤ S.F ∧ (r ≠ p ∧ r ≠ S.F - p ∧ r ≠ p2 ∧ r ≠ S.F - p2) := by
    obtain ⟨r3, hr3, d1, d2, d3, d4⟩ := S.thirdColour124 (r1 := p) (r2 := p2) C1.t
    by_cases h : r3 + r3 ≤ S.F
    · exact ⟨r3, hr3, h, d1, d2, d3, d4⟩
    · exact ⟨S.F - r3, S.reflect C1.t.asym hr3, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨zr, mzr, er⟩ := exclOf139 C1.t C1.nc hr hle
  obtain ⟨dz, Fzr, only⟩ := fifth139 fr C2.fr.hx a1 a2' d C1.exX.2.2 C2.exX.2.2 n1 n2 dr er
  have azr : S.Atom zr := er.1
  by_cases hmid : r + r = S.F
  · -- `r` is the midpoint, seen in the single column `zr`
    have one : num g (S.MidCol r) = 1 := numAt139 C1.t mzr _ (fun z mz => by
      constructor
      · rintro ⟨h, e⟩; exact only z ((C1.t.atoms z).mp mz) (.inl ⟨h, e⟩)
      · rintro rfl
        obtain ⟨_, ⟨s, h, hs, e⟩, _⟩ := er
        rcases hs with rfl | rfl
        · exact ⟨h, e⟩
        · exact ⟨h, by rw [show S.F - r = r by omega] at e; exact e⟩)
    exact secondMid139 S l g p q a x i j k m C1 r ((C1.t.complete.2 r).mpr hr) hmid one
  · -- `r` is low and single-cell
    have lo : S.Low r := by unfold Low; omega
    have one : S.seen g r = 1 := numAt139 C1.t mzr _ (fun z mz => by
      constructor
      · rintro ⟨_, h⟩; exact only z ((C1.t.atoms z).mp mz) h
      · rintro rfl
        obtain ⟨_, ⟨s, h, hs, e⟩, _⟩ := er
        refine ⟨lo, ?_⟩
        rcases hs with rfl | rfl
        · exact .inl ⟨h, e⟩
        · exact .inr ⟨h, e⟩)
    obtain ⟨p3, q3, a3, x3, i5, j5, k5, m3, orEq, C3⟩ :=
      SingleCell125.ofSeenOne S C1.t C1.nc ((C1.t.complete.2 r).mpr hr) lo one
    have pq3 := C3.pq
    obtain ⟨i6, j6, k6, w, hw, K3, B3, e3, m3', n3⟩ := colour134 C3
    generalize hz3 : atomF a3 x3 i6 j6 k6 e3 = z3 at n3
    have a3' : S.Atom z3 := hz3 ▸ frameAtom K3.C.fr e3 (empties_lt w e3 m3')
    have d3 : z3 ≠ x ∧ z3 ≠ x2 ∧ z3 ≠ zr :=
      ⟨fun h => n3 (h ▸ Fx), fun h => n3 (h ▸ Fx2), fun h => n3 (h ▸ Fzr)⟩
    by_cases h31 : z3 = z1
    · exact commonFalse139 C1 C3 (dist139 orEq pq dr.1 dr.2.1)
        hu K1 B1 hw K3 B3 m1 (by rw [hz1]; exact n1) m3' (by rw [hz3]; exact n3) (by rw [hz1, hz3, h31])
    · have h32 : z3 = z2 := pig139 fr fr.hx C2.fr.hx azr a1 a3' a2'
        ⟨d.1, fun h => dz.1 h.symm, d.2.1, fun h => dz.2.1 h.symm, d.2.2.2.1, dz.2.2.1⟩
        ⟨d3.1, d3.2.1, d3.2.2, h31⟩
        ⟨fun h => d.2.2.1 h.symm, fun h => d.2.2.2.2.1 h.symm, fun h => dz.2.2.2 h.symm,
          fun h => d.2.2.2.2.2 h.symm⟩
      exact commonFalse139 C2 C3 (dist139 orEq pq2 dr.2.2.1 dr.2.2.2)
        hv K2 B2 hw K3 B3 m2 (by rw [hz2]; exact n2) m3' (by rw [hz3]; exact n3) (by rw [hz2, hz3, h32])

/-- Same statement as E128 `secondSingle128`, through common-empty-column pairs only. -/
theorem secondSingle139 {p q a x i j k p' : Int} {m : Nat} (t : S.LargeAS l g) (nc : S.NoCross)
    (C : S.SingleCell125 l g p q a x i j k m) (mp : p' ∈ l) (lo : S.Low p') (h1 : p' ≠ p)
    (h2 : p' ≠ S.F - p) (one : S.seen g p' = 1) : False := by
  obtain ⟨p2, q2, a2, x2, i2, j2, k2, m2, orEq, C2⟩ := SingleCell125.ofSeenOne S t nc mp lo one
  have pq := C.pq
  exact twoSingle139 C C2 (by rcases orEq with rfl | rfl <;> constructor <;> omega)

/-- Same statement as `secondLow128` / `secondLow134` (E123A's obligation `SecondLow123`). -/
theorem secondLow139 : SecondLow123 := by
  intro S l g p q a x i j k m C c mc lo h1 h2 one
  exact secondSingle139 C.t C.nc C mc lo h1 (by have := C.pq; omega) one

/-- twice from `Core123`, by the common-empty-column certificates (same statement as
    `twiceOfCore128` / `twiceOfCore134`). -/
theorem twiceOfCore139 (core : Core123) :
    ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g → S.NoCross → S.TwoInputs g →
      ∀ p ∈ l, S.Low p → 2 ≤ S.seen g p :=
  twiceCore123 secondLow139 secondMid139 core

end P20.Chk
