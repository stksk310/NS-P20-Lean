module

public import P20.Checker.Sound202
public import P20.LastCases.Tab138

@[expose] public section

/-!
# E138N Base138: the real contest outcomes of a one-mark-one-edge colour

For a colour `{p, q}` (`p + q = F`) and the atoms `atomOf a x i j k`, cell `c < 5` is `p + h_c`
and cell `5 + l` is `q + h_l`.  The real outcome of contest `(g, 5+l)` is `0` if `p + h_g`
uses `h_l`, `1` if `q + h_l` uses `h_g`, and `2` otherwise; by E91-R the last case is exactly
`p + h_g - h_l ∈ P`.
-/
namespace P20.E138
open P20 P20.NS

variable {S : NS}

/-- E91-R: exactly one of the three. -/
theorem tri (asym : S.AS) {p q g l : Int} (hp : S.P p) (hpq : p + q = S.F) :
    ¬ (S.Uses (p + g) l ∧ S.Uses (q + l) g) ∧
    (¬ S.Uses (p + g) l → ¬ S.Uses (q + l) g → S.P (p + g - l)) ∧
    (S.P (p + g - l) → ¬ S.Uses (p + g) l ∧ ¬ S.Uses (q + l) g) := by
  refine ⟨fun ⟨u, v⟩ => S.gap (S.via (S.add u v) (by omega)), ?_, ?_⟩
  · intro u v
    unfold Uses at u v
    have pf := asym (p + g - l) u (by rw [show S.F - (p + g - l) = q + l - g by omega]; exact v)
    refine ⟨pf, ?_⟩
    intro e
    apply v
    rw [show q + l - g = 0 by omega]; exact S.zero
  · intro h
    have h' := S.reflect asym h
    refine ⟨h.1.1, ?_⟩
    unfold Uses
    rw [show q + l - g = S.F - (p + g - l) by omega]
    exact h'.1.1

/-- value of cell `c` -/
def cellV (p q a x i j k : Int) (c : Nat) : Int :=
  (if c < 5 then p else q) + atomOf a x i j k (c % 5)

open Classical in
/-- the real outcome of contest `(g, b)` -/
noncomputable def realO (p q a x i j k : Int) (g b : Nat) : Nat :=
  if S.Uses (cellV p q a x i j k g) (atomOf a x i j k (b - 5)) then 0
  else if S.Uses (cellV p q a x i j k b) (atomOf a x i j k g) then 1 else 2


/-- The single-colour setting: colour `{p,q}` in exactly the edge column `x` (rows `a` of `p`
and `i` of the neighbour `r`) and the mark column `y` (only `p`, `q` enter it). -/
structure Setup (S : NS) (a x i j k p q r s : Int) (y : Nat) : Prop where
  asym : S.AS
  fr : S.Frame a x i j k
  hp : S.P p
  hq : S.P q
  hpq : p + q = S.F
  hne : p ≠ q
  hr : S.P r
  hrs : r + s = S.F
  hpa : S.Entry p a x
  hri : S.Entry r i x
  hrp : r ≠ p
  hrq : r ≠ q
  two : ∀ z u h1 v h2 w h3, S.Atom z → S.Entry u h1 z → S.Entry v h2 z → S.Entry w h3 z →
    h1 = h2 ∨ h1 = h3 ∨ h2 = h3
  hy5 : y < 5
  hy1 : y ≠ 1
  cols : ∀ h z, (S.Entry p h z ∨ S.Entry q h z) → z = x ∨ z = atomOf a x i j k y
  stampY : ∀ u h, S.Entry u h (atomOf a x i j k y) → u = p ∨ u = q
  markEx : ∃ h, S.Entry p h (atomOf a x i j k y) ∨ S.Entry q h (atomOf a x i j k y)
  nc : S.NoCross

section
variable {a x i j k p q r s : Int} {y : Nat} (U : Setup S a x i j k p q r s y)
include U

theorem Setup.atom (z : Nat) (hz : z < 5) : S.Atom (atomOf a x i j k z) := atomOf_atom U.fr z hz

theorem Setup.pq_cell (c : Nat) : S.P (if c < 5 then p else q) := by
  split
  · exact U.hp
  · exact U.hq

theorem Setup.r_eq : p + a = r + i := S.sameColumn U.fr.hx U.hpa U.hri

/-- the one-support cells: cell `0` with `x`, or a cell with the mark letter `y`
    (not cell `7`, not an input `y`). -/
theorem Setup.single_cell (c : Nat) (hc : c < 10) (z : Int)
    (hs : S.Single (cellV p q a x i j k c) z) :
    (c = 0 ∧ z = x) ∨ (z = atomOf a x i j k y ∧ c ≠ 0 ∧ c ≠ 7 ∧ c % 5 ≠ y) := by
  have hh := U.atom (c % 5) (Nat.mod_lt _ (by omega))
  have hu := U.pq_cell c
  unfold cellV at hs
  have use := S.atSingle hu.1 hh hs
  have hz : S.Atom z := by
    obtain ⟨b, hb, ub⟩ := S.anyUse (hu.1.2 _ hh.1 hh.2.1) (by have := S.pfPositive hu.1; have := hh.2.1; omega)
    have := hs b hb ub; subst this; exact hb
  have ent : S.Entry (if c < 5 then p else q) (atomOf a x i j k (c % 5)) z := ⟨hu, hh, hs⟩
  have hcol : z = x ∨ z = atomOf a x i j k y := by
    apply U.cols _ z
    by_cases h5 : c < 5
    · left; simpa [h5] using ent
    · right; simpa [h5] using ent
  have nd := U.fr.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  rcases hcol with hzx | hzy
  · left
    rw [hzx] at ent
    have e := S.sameColumn U.fr.hx ent U.hpa
    by_cases h5 : c < 5
    · simp only [h5, if_true] at e
      have : atomOf a x i j k (c % 5) = atomOf a x i j k 0 := by show atomOf a x i j k (c % 5) = a; omega
      have := atomOf_inj U.fr (Nat.mod_lt _ (by omega)) (by omega) this
      exact ⟨by omega, hzx⟩
    · simp only [h5, if_false] at ent e
      exfalso
      rcases U.two _ _ _ _ _ _ _ U.fr.hx U.hpa U.hri ent with h | h | h
      · exact nd.1.2.1 h
      · apply U.hne; omega
      · have := U.r_eq; apply U.hrq; omega
  · right
    rw [hzy] at ent hs use
    refine ⟨hzy, ?_, ?_, ?_⟩
    · rintro rfl
      have hx := S.atSingle U.hp.1 U.fr.ha U.hpa.2.2
      simp [cellV, atomOf] at hs
      have := hs x U.fr.hx hx
      have := atomOf_inj U.fr (by omega) U.hy5 (show atomOf a x i j k 1 = atomOf a x i j k y by simpa [atomOf] using this)
      exact U.hy1 this.symm
    · rintro rfl
      have e7 : S.Entry (S.F - p) i (atomOf a x i j k y) := by
        rw [show S.F - p = q by have := U.hpq; omega]; simpa [atomOf] using ent
      have := U.nc p a x i (atomOf a x i j k y) U.fr.hx (U.atom y U.hy5) U.hpa e7 nd.1.2.1
        (by rw [show p + a - i = r by have := U.r_eq; omega]; exact U.hr)
      have := U.r_eq; apply U.hrq; have := U.hpq; omega
    · intro h
      rw [h] at use
      exact S.noLoop hu.1 _ use

omit U in
theorem mem_elig {y c : Nat} (hc : c < 10) (h0 : c ≠ 0) (h7 : c ≠ 7) (hy : c % 5 ≠ y) :
    c ∈ eligible y := by
  unfold eligible
  rw [List.mem_filter]
  refine ⟨by simp; omega, ?_⟩
  simp only [Bool.not_eq_true']
  cases h : Nat.beq (c % 5) y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) hy

/-- mark cells: value `D_y` -/
def MarkC (S : NS) (p q a x i j k : Int) (y c : Nat) : Prop :=
  c < 10 ∧ c ≠ 0 ∧ S.Single (cellV p q a x i j k c) (atomOf a x i j k y)

theorem Setup.mark_entry {c : Nat} (hc : MarkC S p q a x i j k y c) :
    S.Entry (if c < 5 then p else q) (atomOf a x i j k (c % 5)) (atomOf a x i j k y) :=
  ⟨U.pq_cell c, U.atom _ (Nat.mod_lt _ (by omega)), hc.2.2⟩

theorem Setup.mark_val {c c' : Nat} (hc : MarkC S p q a x i j k y c) (hc' : MarkC S p q a x i j k y c') :
    cellV p q a x i j k c = cellV p q a x i j k c' :=
  S.sameColumn (U.atom y U.hy5) (U.mark_entry hc) (U.mark_entry hc')

theorem Setup.mark_sep {c c' : Nat} (hc : MarkC S p q a x i j k y c) (hc' : MarkC S p q a x i j k y c')
    (ne : c ≠ c') : (c < 5 ↔ ¬ c' < 5) ∧ c % 5 ≠ c' % 5 := by
  have e := U.mark_val hc hc'
  unfold cellV at e
  have hm := hc.1; have hm' := hc'.1
  have m1 : c % 5 < 5 := Nat.mod_lt _ (by omega)
  have m2 : c' % 5 < 5 := Nat.mod_lt _ (by omega)
  have key : (c < 5 ↔ c' < 5) → False := by
    intro iff
    have e2 : atomOf a x i j k (c % 5) = atomOf a x i j k (c' % 5) := by
      by_cases h5 : c < 5
      · have h5' := iff.mp h5
        simp only [h5, h5', if_true] at e; omega
      · have h5' : ¬ c' < 5 := fun h => h5 (iff.mpr h)
        simp only [h5, h5', if_false] at e; omega
    have := atomOf_inj U.fr m1 m2 e2
    omega
  have key2 : c % 5 = c' % 5 → (c < 5 ↔ c' < 5) := by
    intro hmod
    rw [hmod] at e
    by_cases h5 : c < 5 <;> by_cases h5' : c' < 5
    · exact ⟨fun _ => h5', fun _ => h5⟩
    · simp only [h5, h5', if_true, if_false] at e; exact absurd (by omega) U.hne
    · simp only [h5, h5', if_true, if_false] at e; exact absurd (by omega) U.hne
    · exact ⟨fun h => absurd h h5, fun h => absurd h h5'⟩
  refine ⟨⟨fun h5 h5' => key ⟨fun _ => h5', fun _ => h5⟩, fun h5' => ?_⟩, fun hmod => key (key2 hmod)⟩
  by_cases h5 : c < 5
  · exact h5
  · exact absurd ⟨fun h => absurd h h5, fun h => absurd h h5'⟩ key

theorem Setup.mark_three {c c' c'' : Nat} (hc : MarkC S p q a x i j k y c)
    (hc' : MarkC S p q a x i j k y c') (hc'' : MarkC S p q a x i j k y c'')
    (n1 : c ≠ c') (n2 : c ≠ c'') : c' = c'' := by
  apply Classical.byContradiction
  intro n3
  have s1 := (U.mark_sep hc hc' n1).2
  have s2 := (U.mark_sep hc hc'' n2).2
  have s3 := (U.mark_sep hc' hc'' n3).2
  have hm := hc.1; have hm' := hc'.1; have hm'' := hc''.1
  rcases U.two _ _ _ _ _ _ _ (U.atom y U.hy5) (U.mark_entry hc) (U.mark_entry hc') (U.mark_entry hc'') with
    h | h | h
  · exact s1 (atomOf_inj U.fr (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h)
  · exact s2 (atomOf_inj U.fr (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h)
  · exact s3 (atomOf_inj U.fr (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h)

theorem Setup.mark_elig {c : Nat} (hc : MarkC S p q a x i j k y c) : c ∈ eligible y := by
  rcases U.single_cell c hc.1 _ hc.2.2 with ⟨h0, _⟩ | ⟨_, h0, h7, hy⟩
  · exact absurd h0 hc.2.1
  · exact mem_elig hc.1 h0 h7 hy

theorem Setup.mark_exists : ∃ c, MarkC S p q a x i j k y c := by
  obtain ⟨h, e⟩ := U.markEx
  have hh := e.elim (fun e => e.2.1) (fun e => e.2.1)
  obtain ⟨z, hz5, rfl⟩ := atomOf_surj U.fr hh
  have ne0 : ∀ c, c < 10 → c % 5 = z → S.Single (cellV p q a x i j k c) (atomOf a x i j k y) →
      MarkC S p q a x i j k y c := by
    intro c hc _ hs
    refine ⟨hc, ?_, hs⟩
    rintro rfl
    rcases U.single_cell 0 (by omega) _ hs with ⟨_, h⟩ | ⟨_, h, _⟩
    · have := atomOf_inj U.fr U.hy5 (by omega) (show atomOf a x i j k y = atomOf a x i j k 1 by simpa [atomOf] using h)
      exact U.hy1 this
    · exact h rfl
  rcases e with e | e
  · exact ⟨z, ne0 z (by omega) (Nat.mod_eq_of_lt hz5) (by
      unfold cellV; simp only [hz5, if_true, Nat.mod_eq_of_lt hz5]; exact e.2.2)⟩
  · exact ⟨z + 5, ne0 (z + 5) (by omega) (by omega) (by
      unfold cellV; simp only [show ¬ (z + 5 < 5) by omega, if_false, show (z + 5) % 5 = z by omega]; exact e.2.2)⟩

/-- the real list of mark cells is one of `markSets y` -/
theorem Setup.marks : ∃ ms ∈ markSets y, ∀ c, (c ∈ ms ↔ MarkC S p q a x i j k y c) := by
  obtain ⟨c0, h0⟩ := U.mark_exists
  by_cases two : ∃ c1, MarkC S p q a x i j k y c1 ∧ c1 ≠ c0
  · obtain ⟨c1, h1, n⟩ := two
    have sep := U.mark_sep h0 h1 n.symm
    have all : ∀ c, MarkC S p q a x i j k y c ↔ c = c0 ∨ c = c1 := by
      intro c
      constructor
      · intro hc
        by_cases e : c = c0
        · exact .inl e
        · exact .inr (U.mark_three h0 hc h1 (Ne.symm e) n.symm)
      · rintro (rfl | rfl) <;> assumption
    have e0 := U.mark_elig h0; have e1 := U.mark_elig h1
    have hm0 := h0.1; have hm1 := h1.1
    by_cases l0 : c0 < 5
    · refine ⟨[c0, c1], ?_, fun c => by rw [all]; simp⟩
      unfold markSets
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨c0, e0, List.mem_filterMap.mpr ⟨c1, e1, ?_⟩⟩
      have l1 : ¬ c1 < 5 := sep.1.mp l0
      have hb : Nat.beq c0 (c1 - 5) = false := by
        cases h : Nat.beq c0 (c1 - 5)
        · rfl
        · have := Nat.eq_of_beq_eq_true h; exact absurd (by omega : c0 % 5 = c1 % 5) sep.2
      rw [show Nat.blt c0 5 = true from Nat.blt_eq.mpr l0,
        show Nat.ble 5 c1 = true from Nat.ble_eq.mpr (by omega), hb]
      rfl
    · have l1 : c1 < 5 := by
        by_cases h : c1 < 5
        · exact h
        · exact absurd (sep.1.mpr h) l0
      refine ⟨[c1, c0], ?_, fun c => by rw [all]; simp [Or.comm]⟩
      unfold markSets
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨c1, e1, List.mem_filterMap.mpr ⟨c0, e0, ?_⟩⟩
      have hb : Nat.beq c1 (c0 - 5) = false := by
        cases h : Nat.beq c1 (c0 - 5)
        · rfl
        · have := Nat.eq_of_beq_eq_true h; exact absurd (by omega : c0 % 5 = c1 % 5) sep.2
      rw [show Nat.blt c1 5 = true from Nat.blt_eq.mpr l1,
        show Nat.ble 5 c0 = true from Nat.ble_eq.mpr (by omega), hb]
      rfl
  · refine ⟨[c0], ?_, fun c => ?_⟩
    · unfold markSets
      exact List.mem_append_left _ (List.mem_map.mpr ⟨c0, U.mark_elig h0, rfl⟩)
    · constructor
      · intro hc; simp at hc; subst hc; exact h0
      · intro hc
        apply Classical.byContradiction
        intro e
        exact two ⟨c, hc, by simpa using e⟩

end
end P20.E138
