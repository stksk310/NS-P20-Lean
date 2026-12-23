module

public import P20.SingleCell.Twice123

@[expose] public section

/-!
# E123A Spread123: the column combinatorics of E120-T §4

Under a single cell `{p,q}` in column `x`, an empty column `z ≠ x`, every other colour in two or
more columns and every colour owning an exclusive column (`owned120`): there are exactly two other
colours `c1, c2`, with exclusive columns `y1, y2` and one common column `w`, and the five columns
`x, z, y1, y2, w` are distinct. This is the entry of E102-B (NN / MN). `spread123` reduces
`Spread123` to that core statement `Core123`.
-/
namespace P20.Chk
open P20 P20.NS

/-- Colour `{c, F-c}` has an entry in column `y`. -/
def _root_.P20.NS.Has (S : NS) (c y : Int) : Prop := (∃ h, S.Entry c h y) ∨ ∃ h, S.Entry (S.F - c) h y

/-- E102-B entry (E120-T §4): two other colours with exclusive columns and one common column,
    no further colour, and the five columns `x, z, y1, y2, w` distinct. -/
def Core123 : Prop :=
  ∀ S : NS, ∀ l g p q a x i j k m, S.SingleCell125 l g p q a x i j k m →
    ∀ z c1 c2 y1 y2 w, z ∈ g → ¬ S.FullAt z →
      c1 ∈ l → c2 ∈ l → c1 + c1 ≤ S.F → c2 + c2 ≤ S.F → c1 ≠ c2 →
      c1 ≠ p → c1 ≠ q → c2 ≠ p → c2 ≠ q →
      y1 ∈ g → y2 ∈ g → w ∈ g →
      S.exclusive113 c1 y1 → S.exclusive113 c2 y2 → S.Has c1 w → S.Has c2 w →
      [x, z, y1, y2, w].Nodup →
      (∀ c ∈ l, c = p ∨ c = q ∨ c = c1 ∨ c = S.F - c1 ∨ c = c2 ∨ c = S.F - c2) → False

section
variable {S : NS} {l g : List Int} {p q a x i j k : Int} {m : Nat}

theorem six123 (_nd : g.Nodup) (len : g.length = 5) {u1 u2 u3 u4 u5 u6 : Int}
    (m1 : u1 ∈ g) (m2 : u2 ∈ g) (m3 : u3 ∈ g) (m4 : u4 ∈ g) (m5 : u5 ∈ g) (m6 : u6 ∈ g)
    (d : [u1, u2, u3, u4, u5, u6].Nodup) : False := by
  have := subLength [u1, u2, u3, u4, u5, u6] g d (by
    intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  simp at this; omega

theorem exclHas {c y : Int} (e : S.exclusive113 c y) : S.Has c y := by
  obtain ⟨_, ⟨r, h, orEq, er⟩, _⟩ := e
  rcases orEq with rfl | rfl
  · exact .inl ⟨h, er⟩
  · exact .inr ⟨h, er⟩

theorem exclSame {c d y : Int} (e : S.exclusive113 c y) (hd : S.Has d y)
    (cl : c + c ≤ S.F) (dl : d + d ≤ S.F) : d = c := by
  obtain ⟨_, _, only⟩ := e
  rcases hd with ⟨h, eh⟩ | ⟨h, eh⟩ <;> rcases only _ _ eh with e | e <;> omega

theorem hasFull {c y : Int} (hd : S.Has c y) : S.FullAt y := by
  rcases hd with ⟨h, eh⟩ | ⟨h, eh⟩
  · exact ⟨c, h, eh⟩
  · exact ⟨S.F - c, h, eh⟩

variable (C : S.SingleCell125 l g p q a x i j k m)
include C

theorem notX {c : Int} (cp : c ≠ p) (cq : c ≠ q) : ¬ S.Has c x := by
  intro hd
  obtain ⟨_, _, only⟩ := C.exX
  have := C.pq
  rcases hd with ⟨h, eh⟩ | ⟨h, eh⟩ <;> rcases only _ _ eh with e | e <;> omega

theorem exclOf {c : Int} (mc : c ∈ l) (cl : c + c ≤ S.F) : ∃ y ∈ g, S.exclusive113 c y := by
  have o := S.owned120 C.t C.nc c mc cl
  exact (numPos C.t.nd).mp o

theorem secondOf {c e : Int} (mc : c ∈ l) (cl : c + c ≤ S.F) (cp : c ≠ p) (cq : c ≠ q)
    (hlow : ∀ c ∈ l, S.Low c → c ≠ p → c ≠ q → 2 ≤ S.seen g c)
    (hmid : ∀ f ∈ l, S.Mid f → 2 ≤ num g (S.MidCol f)) :
    ∃ w ∈ g, w ≠ e ∧ S.Has c w := by
  by_cases md : c + c = S.F
  · obtain ⟨u, v, mu, mv, hu, hv, uv⟩ := numTwo C.t.nd (show 1 < num g (S.MidCol c) by
      have := hmid c mc md; omega)
    by_cases ue : u = e
    · exact ⟨v, mv, fun h => uv (ue.trans h.symm), .inl hv⟩
    · exact ⟨u, mu, ue, .inl hu⟩
  · have lo : S.Low c := by unfold Low; omega
    obtain ⟨u, v, mu, mv, hu, hv, uv⟩ := numTwo C.t.nd (show 1 < S.seen g c by
      have := hlow c mc lo cp cq; omega)
    by_cases ue : u = e
    · exact ⟨v, mv, fun h => uv (ue.trans h.symm), hv.2⟩
    · exact ⟨u, mu, ue, hu.2⟩

theorem repOf {c : Int} (mc : c ∈ l) (cp : c ≠ p) (cq : c ≠ q) :
    ∃ c', c' ∈ l ∧ c' + c' ≤ S.F ∧ c' ≠ p ∧ c' ≠ q ∧ (c' = c ∨ c' = S.F - c) := by
  have hpq := C.pq
  by_cases h : c + c ≤ S.F
  · exact ⟨c, mc, h, cp, cq, .inl rfl⟩
  · have hP := (C.t.complete.2 c).mp mc
    have mF := (C.t.complete.2 _).mpr (S.reflect C.t.asym hP)
    exact ⟨S.F - c, mF, by omega, by omega, by omega, .inr rfl⟩

end

/-- **E120-T §4 combinatorics**: `Spread123` follows from the E102-B entry `Core123`. -/
theorem spread123 (core : Core123) : Spread123 := by
  intro S l g p q a x i j k m C ⟨z, hz, zx, nz⟩ hlow hmid
  have nd := C.t.nd
  have len := C.t.len
  have lnd := C.t.complete.1
  have hpq := C.pq
  have mx : x ∈ g := (C.t.atoms x).mpr C.exX.1
  have mz : z ∈ g := (C.t.atoms z).mpr hz
  -- a first other colour
  obtain ⟨c0, mc0, c0p, c0q⟩ : ∃ c ∈ l, c ≠ p ∧ c ≠ q := by
    apply Classical.byContradiction; intro no
    have sl := subLength l [p, q] lnd (by
      intro v hv
      apply Classical.byContradiction; intro nv
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at nv
      exact no ⟨v, hv, nv.1, nv.2⟩)
    have := C.t.big; simp only [List.length_cons, List.length_nil] at sl; omega
  obtain ⟨c1, mc1, l1, c1p, c1q, -⟩ := repOf C mc0 c0p c0q
  -- a second other colour
  obtain ⟨d0, md0, d0p, d0q, d01, d01'⟩ : ∃ c ∈ l, c ≠ p ∧ c ≠ q ∧ c ≠ c1 ∧ c ≠ S.F - c1 := by
    apply Classical.byContradiction; intro no
    have sl := subLength l [p, q, c1, S.F - c1] lnd (by
      intro v hv
      apply Classical.byContradiction; intro nv
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at nv
      exact no ⟨v, hv, nv.1, nv.2.1, nv.2.2.1, nv.2.2.2⟩)
    have := C.t.big; simp only [List.length_cons, List.length_nil] at sl; omega
  obtain ⟨c2, mc2, l2, c2p, c2q, e2⟩ := repOf C md0 d0p d0q
  have c12 : c1 ≠ c2 := by rcases e2 with rfl | rfl <;> omega
  -- exclusive columns
  obtain ⟨y1, my1, x1⟩ := exclOf C mc1 l1
  obtain ⟨y2, my2, x2⟩ := exclOf C mc2 l2
  have y1x : y1 ≠ x := fun h => notX C c1p c1q (h ▸ exclHas x1)
  have y2x : y2 ≠ x := fun h => notX C c2p c2q (h ▸ exclHas x2)
  have y1z : y1 ≠ z := fun h => nz (h ▸ hasFull (exclHas x1))
  have y2z : y2 ≠ z := fun h => nz (h ▸ hasFull (exclHas x2))
  have y12 : y1 ≠ y2 := fun h => c12 (exclSame x1 (h ▸ exclHas x2) l1 l2).symm
  -- second columns
  obtain ⟨w1, mw1, w1y, h1⟩ := secondOf (e := y1) C mc1 l1 c1p c1q hlow hmid
  obtain ⟨w2, mw2, w2y, h2⟩ := secondOf (e := y2) C mc2 l2 c2p c2q hlow hmid
  have w1x : w1 ≠ x := fun h => notX C c1p c1q (h ▸ h1)
  have w2x : w2 ≠ x := fun h => notX C c2p c2q (h ▸ h2)
  have w1z : w1 ≠ z := fun h => nz (h ▸ hasFull h1)
  have w2z : w2 ≠ z := fun h => nz (h ▸ hasFull h2)
  have w1y2 : w1 ≠ y2 := fun h => c12 (exclSame x2 (h ▸ h1) l2 l1)
  have w2y1 : w2 ≠ y1 := fun h => c12 (exclSame x1 (h ▸ h2) l1 l2).symm
  have w12 : w1 = w2 := by
    apply Classical.byContradiction; intro ne
    exact six123 nd len mx mz my1 my2 mw1 mw2 (by
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨⟨Ne.symm zx, Ne.symm y1x, Ne.symm y2x, Ne.symm w1x, Ne.symm w2x⟩,
        ⟨Ne.symm y1z, Ne.symm y2z, Ne.symm w1z, Ne.symm w2z⟩, ⟨y12, Ne.symm w1y, Ne.symm w2y1⟩,
        ⟨Ne.symm w1y2, Ne.symm w2y⟩, ne, id, List.nodup_nil⟩)
  subst w12
  -- no third colour
  have only : ∀ c ∈ l, c = p ∨ c = q ∨ c = c1 ∨ c = S.F - c1 ∨ c = c2 ∨ c = S.F - c2 := by
    intro c mc
    apply Classical.byContradiction; intro nc
    simp only [not_or] at nc
    obtain ⟨ncp, ncq, n1, n1', n2, n2'⟩ := nc
    obtain ⟨c3, mc3, l3, c3p, c3q, e3⟩ := repOf C mc ncp ncq
    have c31 : c3 ≠ c1 := by rcases e3 with rfl | rfl <;> omega
    have c32 : c3 ≠ c2 := by rcases e3 with rfl | rfl <;> omega
    obtain ⟨y3, my3, x3⟩ := exclOf C mc3 l3
    have y3x : y3 ≠ x := fun h => notX C c3p c3q (h ▸ exclHas x3)
    have y3z : y3 ≠ z := fun h => nz (h ▸ hasFull (exclHas x3))
    have y31 : y3 ≠ y1 := fun h => c31 (exclSame x1 (h ▸ exclHas x3) l1 l3)
    have y32 : y3 ≠ y2 := fun h => c32 (exclSame x2 (h ▸ exclHas x3) l2 l3)
    have wy3 : w1 ≠ y3 := fun h => c31 (exclSame x3 (h ▸ h1) l3 l1).symm
    exact six123 nd len mx mz my1 my2 my3 mw1 (by
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨⟨Ne.symm zx, Ne.symm y1x, Ne.symm y2x, Ne.symm y3x, Ne.symm w1x⟩,
        ⟨Ne.symm y1z, Ne.symm y2z, Ne.symm y3z, Ne.symm w1z⟩,
        ⟨y12, Ne.symm y31, Ne.symm w1y⟩, ⟨Ne.symm y32, Ne.symm w1y2⟩, fun h => wy3 h.symm, id, List.nodup_nil⟩)
  exact core S l g p q a x i j k m C z c1 c2 y1 y2 w1 mz nz mc1 mc2 l1 l2 c12 c1p c1q c2p c2q
    my1 my2 mw1 x1 x2 h1 h2 (by
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨⟨Ne.symm zx, Ne.symm y1x, Ne.symm y2x, Ne.symm w1x⟩,
        ⟨Ne.symm y1z, Ne.symm y2z, Ne.symm w1z⟩, ⟨y12, Ne.symm w1y⟩, Ne.symm w1y2, id, List.nodup_nil⟩) only

/-- **twice** (statement of `Twice201`) from §3 (`SecondLow123`, `SecondMid123`) and the E102-B
    entry `Core123`. -/
theorem twiceCore123 (h3 : SecondLow123) (hm : SecondMid123) (core : Core123) :
    ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g → S.NoCross → S.TwoInputs g →
      ∀ p ∈ l, S.Low p → 2 ≤ S.seen g p :=
  twice123 h3 hm (spread123 core)

end P20.Chk
