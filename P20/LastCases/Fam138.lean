module

public import P20.LastCases.Real138
public import P20.Checker.Bridge202

@[expose] public section

/-!
# E138N Fam138: the real support table, splits and cover words of a one-mark-one-edge colour

The table enumerated by `runRoot` is the real support table (`hasBit ↔ Uses`).  Split cells
(two letters, every factorization pure) avoid `x` and `y`, and two split cells have the same
value, are in different layers and have different inputs.  The cover words chosen
mix-first are real and meet the pure condition of `SingleRealized`.
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

variable {S : NS}

theorem allC_mem {g l : Nat} (hg : g < 5) (hl : l < 5) (ne : g ≠ l) : (g, 5 + l) ∈ allC := by
  rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4) with rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl ne | decide

theorem hasBit_sum (b0 b1 b2 b3 b4 : Bool) (z : Nat) (hz : z < 5) :
    hasBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0)) z =
    (if z = 0 then b0 else if z = 1 then b1 else if z = 2 then b2 else if z = 3 then b3 else b4) := by
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl <;>
    revert b0 b1 b2 b3 b4 <;> decide

theorem hasBit_maskOf (os : List Out) (c z : Nat) (hz : z < 5) :
    hasBit (maskOf os c) z = hasL os c z := by
  unfold maskOf
  rw [hasBit_sum _ _ _ _ _ z hz]
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem getAtD_tabOf (os : List Out) (c : Nat) (hc : c < 10) : getAtD (tabOf os) c 0 = maskOf os c := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem hasL_perm {os os' : List Out} (h : os.Perm os') (c z : Nat) : hasL os c z = hasL os' c z := by
  unfold hasL
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨e, he, h2⟩ => ⟨e, h.subset he, h2⟩, fun ⟨e, he, h2⟩ => ⟨e, h.symm.subset he, h2⟩⟩

section
variable {a x i j k p q r s : Int} {y : Nat} (U : Setup S a x i j k p q r s y)
include U

theorem Setup.excl {g b : Nat} (hg : g < 5) (h1 : 5 ≤ b) (h2 : b < 10) :
    ¬ (S.Uses (cellV p q a x i j k g) (atomOf a x i j k (b - 5)) ∧
      S.Uses (cellV p q a x i j k b) (atomOf a x i j k g)) := by
  have T := tri U.asym (g := atomOf a x i j k g) (l := atomOf a x i j k (b - 5)) U.hp U.hpq
  rw [cellV_lo hg, cellV_hi h1 h2]; exact T.1

/-- the enumerated table is the real support table -/
theorem Setup.hasL_iff (c z : Nat) (hc : c < 10) (hz : z < 5) :
    hasL (outs (realO (S := S) p q a x i j k) allC) c z = true ↔
    S.Uses (cellV p q a x i j k c) (atomOf a x i j k z) := by
  unfold hasL
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    unfold outs at he
    obtain ⟨⟨g, b⟩, hgb, rfl⟩ := List.mem_map.mp he
    obtain ⟨hg, h1, h2, ne⟩ := allC_shape _ hgb
    simp only at hg h1 h2 ne
    rw [Bool.and_eq_true, U.gives_eq hgb] at h
    obtain ⟨hgv, hl⟩ := h
    have hl := Nat.eq_of_beq_eq_true hl
    unfold letterOf at hl
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hgv
    rcases hgv with ⟨hgc, hu⟩ | ⟨hbc, hu⟩
    · have hgc := Nat.eq_of_beq_eq_true hgc; subst hgc
      have hu := U.fU_iff.mp hu
      have o0 : realO (S := S) p q a x i j k g b = 0 := by unfold realO; rw [if_pos hu]
      rw [o0] at hl; simp only [show Nat.beq 0 0 = true from rfl, if_true] at hl
      rw [← hl]; exact hu
    · have hbc := Nat.eq_of_beq_eq_true hbc; subst hbc
      have hu := U.fU_iff.mp hu
      have n0 : ¬ S.Uses (cellV p q a x i j k g) (atomOf a x i j k (b - 5)) :=
        fun h => U.excl hg h1 h2 ⟨h, hu⟩
      have o1 : realO (S := S) p q a x i j k g b = 1 := by unfold realO; rw [if_neg n0, if_pos hu]
      rw [o1] at hl; simp only [show Nat.beq 1 0 = false from rfl] at hl
      rw [← hl]; exact hu
  · intro hu
    have own : z ≠ c % 5 := by
      intro e; have := U.fU_own c hc; rw [← e, U.fU_iff.mpr hu] at this; cases this
    by_cases h5 : c < 5
    · have hz' : z ≠ c := by rw [Nat.mod_eq_of_lt h5] at own; exact own
      refine ⟨(c, 5 + z, realO (S := S) p q a x i j k c (5 + z)),
        List.mem_map.mpr ⟨(c, 5 + z), allC_mem h5 hz (Ne.symm hz'), rfl⟩, ?_⟩
      have hu' : S.Uses (cellV p q a x i j k c) (atomOf a x i j k (5 + z - 5)) := by
        rw [show 5 + z - 5 = z by omega]; exact hu
      have o0 : realO (S := S) p q a x i j k c (5 + z) = 0 := by unfold realO; rw [if_pos hu']
      simp only [gives, letterOf, o0, Bool.and_eq_true, Bool.or_eq_true, show Nat.beq 0 0 = true from rfl, if_true]
      refine ⟨.inl ⟨trivial, beqT rfl⟩, beqT (by omega)⟩
    · have hl : z ≠ c - 5 := by rw [show c % 5 = c - 5 by omega] at own; exact own
      have hmem : (z, c) ∈ allC := by
        have := allC_mem hz (by omega : c - 5 < 5) hl; rwa [show 5 + (c - 5) = c by omega] at this
      refine ⟨(z, c, realO (S := S) p q a x i j k z c), List.mem_map.mpr ⟨(z, c), hmem, rfl⟩, ?_⟩
      have n0 : ¬ S.Uses (cellV p q a x i j k z) (atomOf a x i j k (c - 5)) :=
        fun h => U.excl hz (by omega) hc ⟨h, hu⟩
      have o1 : realO (S := S) p q a x i j k z c = 1 := by unfold realO; rw [if_neg n0, if_pos hu]
      simp only [gives, letterOf, o1, Bool.and_eq_true, Bool.or_eq_true]
      refine ⟨.inr ⟨rfl, beqT rfl⟩, beqT rfl⟩

theorem Setup.tab_exact {os : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC))
    (c : Nat) (hc : c < 10) (z : Nat) (hz : z < 5) :
    hasBit (getAtD (tabOf os) c 0) z = true ↔
      S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k z) := by
  rw [getAtD_tabOf os c hc, hasBit_maskOf os c z hz, hasL_perm hos, U.hasL_iff c z hc hz]
  have : pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5) = cellV p q a x i j k c := by
    unfold cellV
    by_cases h5 : c < 5
    · rw [if_pos h5, show c / 5 = 0 by omega]; rfl
    · rw [if_neg h5, show c / 5 = 1 by omega]; rfl
  rw [this]

omit U in
theorem sum_const {l : List Int} {e : Int} (h : ∀ t ∈ l, t = e) : l.sum = (l.length : Int) * e := by
  induction l with
  | nil => simp
  | cons t rest ih =>
    rw [List.sum_cons, ih (fun u hu => h u (by simp [hu])), h t (by simp)]
    simp [Int.add_mul]; omega

/-- a split cell: exactly two letters, every factorization pure -/
def SplitC (S : NS) (p q a x i j k : Int) (c u v : Nat) : Prop :=
  u < 5 ∧ v < 5 ∧ u ≠ v ∧
  S.Uses (cellV p q a x i j k c) (atomOf a x i j k u) ∧ S.Uses (cellV p q a x i j k c) (atomOf a x i j k v) ∧
  (∀ t, S.Atom t → S.Uses (cellV p q a x i j k c) t → t = atomOf a x i j k u ∨ t = atomOf a x i j k v) ∧
  (∀ lst, S.Z (cellV p q a x i j k c) lst →
    (∀ t ∈ lst, t = atomOf a x i j k u) ∨ (∀ t ∈ lst, t = atomOf a x i j k v))

omit U in
theorem SplitC.symm {c u v : Nat} (h : SplitC S p q a x i j k c u v) : SplitC S p q a x i j k c v u :=
  ⟨h.2.1, h.1, Ne.symm h.2.2.1, h.2.2.2.2.1, h.2.2.2.1,
    fun t ht ut => (h.2.2.2.2.2.1 t ht ut).symm, fun lst hl => (h.2.2.2.2.2.2 lst hl).symm⟩

theorem Setup.split_crit {c u v : Nat} (hc : c < 10) (h : SplitC S p q a x i j k c u v) :
    cellV p q a x i j k c = ((betaOf U.fr u : Int) + 1) * atomOf a x i j k u := by
  obtain ⟨hu, hv, ne, uu, uv, _, pure⟩ := h
  have hne : atomOf a x i j k u ≠ atomOf a x i j k v := fun e => ne (atomOf_inj U.fr hu hv e)
  obtain ⟨w, hw⟩ := S.factor uu
  have hZ : S.Z (cellV p q a x i j k c) (atomOf a x i j k u :: w) :=
    ⟨fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact U.atom u hu
      · exact hw.1 t ht, by rw [List.sum_cons, hw.2]; omega⟩
  have pu : ∀ t ∈ atomOf a x i j k u :: w, t = atomOf a x i j k u := by
    rcases pure _ hZ with h | h
    · exact h
    · exact absurd (h _ (by simp)) hne
  have hs := sum_const pu
  rw [hZ.2] at hs
  have key := pure_word_in_multi_eq_crit202 U.fr (p := if c < 5 then p else q)
    (h := atomOf a x i j k (c % 5)) hu
    (fun hsg => hne (hsg _ (U.atom v hv) (by unfold cellV at uv; exact uv)).symm)
    (fun w' hw' hm t ht => by
      rcases pure w' (by unfold cellV; exact hw') with h | h
      · exact h t ht
      · exact absurd (h _ hm) hne)
    (by omega : (0 : Int) ≤ ((atomOf a x i j k u :: w).length : Int))
    (by unfold cellV at hs; exact hs)
  rw [hs, key]

theorem Setup.split_no_x {c u v : Nat} (hc : c < 10) (h : SplitC S p q a x i j k c u v) : u ≠ 1 := by
  rintro rfl
  have e := U.split_crit hc h
  have nd := U.fr.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨t, ht, ut, n1, n2⟩ := crit_not_subset_two_edge202 U.fr (z := 1) (by omega) U.hpa U.hri nd.1.2.1
    (atomOf a x i j k 1) (atomOf a x i j k v)
  rw [← e] at ut
  rcases h.2.2.2.2.2.1 t ht ut with h | h
  · exact n1 h
  · exact n2 h

theorem Setup.split_no_y {c u v : Nat} (hc : c < 10) (h : SplitC S p q a x i j k c u v) : u ≠ y := by
  rintro rfl
  have e := U.split_crit hc h
  have nd := U.fr.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨hh, ey⟩ := U.markEx
  have only : ∀ (g : Int), (g = p ∨ g = q) → ∀ b, S.Atom b → S.Entry g (atomOf a x i j k u) b →
      b = atomOf a x i j k 1 := by
    intro g hg b hb eb
    have := U.cols (atomOf a x i j k u) b (by rcases hg with rfl | rfl; exact .inl eb; exact .inr eb)
    rcases this with h | h
    · exact h
    · exfalso
      rw [h] at eb
      exact S.noLoop eb.1.1 _ (S.atSingle eb.1.1 eb.2.1 eb.2.2)
  have go : ∀ g, (g = p ∨ g = q) → S.Entry g hh (atomOf a x i j k u) → False := by
    intro g hg eg
    obtain ⟨t, ht, ut, n1, n2⟩ := crit_not_subset_two_stamp202 U.fr (ex := 1) U.hy5 (by omega) eg
      (only g hg) U.hpa U.hri nd.1.2.1 (atomOf a x i j k u) (atomOf a x i j k v)
    rw [← e] at ut
    rcases h.2.2.2.2.2.1 t ht ut with h | h
    · exact n1 h
    · exact n2 h
  rcases ey with ey | ey
  · exact go p (.inl rfl) ey
  · exact go q (.inr rfl) ey

theorem Setup.cell_sep {c c' : Nat} (hc : c < 10) (hc' : c' < 10) (ne : c ≠ c')
    (e : cellV p q a x i j k c = cellV p q a x i j k c') : (c < 5 ↔ ¬ c' < 5) ∧ c % 5 ≠ c' % 5 := by
  unfold cellV at e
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

/-- two split cells have the same value, are in different layers and have different inputs -/
theorem Setup.split_two {c c' u v u' v' : Nat} (hc : c < 10) (hc' : c' < 10) (ne : c ≠ c')
    (h : SplitC S p q a x i j k c u v) (h' : SplitC S p q a x i j k c' u' v') :
    cellV p q a x i j k c = cellV p q a x i j k c' ∧ (c < 5 ↔ ¬ c' < 5) ∧ c % 5 ≠ c' % 5 := by
  have a1 := U.split_no_x hc h; have a2 := U.split_no_x hc h.symm
  have a3 := U.split_no_x hc' h'; have a4 := U.split_no_x hc' h'.symm
  have b1 := U.split_no_y hc h; have b2 := U.split_no_y hc h.symm
  have b3 := U.split_no_y hc' h'; have b4 := U.split_no_y hc' h'.symm
  have l1 := h.1; have l2 := h.2.1; have l3 := h'.1; have l4 := h'.2.1
  have n1 := h.2.2.1; have n2 := h'.2.2.1
  have hy := U.hy5; have hy1 := U.hy1
  have e : cellV p q a x i j k c = cellV p q a x i j k c' := by
    rcases (by omega : u = u' ∨ u = v' ∨ v = u' ∨ v = v') with rfl | rfl | rfl | rfl
    · rw [U.split_crit hc h, U.split_crit hc' h']
    · rw [U.split_crit hc h, U.split_crit hc' h'.symm]
    · rw [U.split_crit hc h.symm, U.split_crit hc' h']
    · rw [U.split_crit hc h.symm, U.split_crit hc' h'.symm]
  exact ⟨e, U.cell_sep hc hc' ne e⟩

end
end P20.E138
