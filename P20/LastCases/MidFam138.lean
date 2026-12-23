module

public import P20.LastCases.MidBase138

@[expose] public section

/-!
# E138N MidFam138: the word families of a one-mark-one-edge mid colour

The split cells (two letters, every factorization pure) are free, and there is at most one
(two would share a letter, and both values are its critical multiple).  Each cell's words are
chosen as in the non-mid case (`cellWordsV`, value-generic).  The ten cells of the E202N
checker are the five mid cells twice.
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

variable {S : NS}

/-- a split value: two letters, every factorization pure -/
def SplitV (S : NS) (a x i j k v : Int) (u w : Nat) : Prop :=
  u < 5 ∧ w < 5 ∧ u ≠ w ∧
  S.Uses v (atomOf a x i j k u) ∧ S.Uses v (atomOf a x i j k w) ∧
  (∀ t, S.Atom t → S.Uses v t → t = atomOf a x i j k u ∨ t = atomOf a x i j k w) ∧
  (∀ lst, S.Z v lst → (∀ t ∈ lst, t = atomOf a x i j k u) ∨ (∀ t ∈ lst, t = atomOf a x i j k w))

theorem SplitV.symm {a x i j k v : Int} {u w : Nat} (h : SplitV S a x i j k v u w) : SplitV S a x i j k v w u :=
  ⟨h.2.1, h.1, Ne.symm h.2.2.1, h.2.2.2.2.1, h.2.2.2.1,
    fun t ht ut => (h.2.2.2.2.2.1 t ht ut).symm, fun lst hl => (h.2.2.2.2.2.2 lst hl).symm⟩

theorem split_critV {a x i j k : Int} (fr : S.Frame a x i j k) {p h : Int} {u w : Nat}
    (hs : SplitV S a x i j k (p + h) u w) : p + h = ((betaOf fr u : Int) + 1) * atomOf a x i j k u := by
  obtain ⟨hu, hw, ne, uu, uw, _, pure⟩ := hs
  have hne : atomOf a x i j k u ≠ atomOf a x i j k w := fun e => ne (atomOf_inj fr hu hw e)
  obtain ⟨l0, hl0⟩ := S.factor uu
  have hZ : S.Z (p + h) (atomOf a x i j k u :: l0) :=
    ⟨fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact atomOf_atom fr u hu
      · exact hl0.1 t ht, by rw [List.sum_cons, hl0.2]; omega⟩
  have pu : ∀ t ∈ atomOf a x i j k u :: l0, t = atomOf a x i j k u := by
    rcases pure _ hZ with h | h
    · exact h
    · exact absurd (h _ (by simp)) hne
  have hsum := sum_const pu
  rw [hZ.2] at hsum
  have key := pure_word_in_multi_eq_crit202 fr (p := p) (h := h) hu
    (fun hsg => hne (hsg _ (atomOf_atom fr w hw) uw).symm)
    (fun w' hw' hm t ht => by
      rcases pure w' hw' with h | h
      · exact h t ht
      · exact absurd (h _ hm) hne)
    (by omega : (0 : Int) ≤ ((atomOf a x i j k u :: l0).length : Int)) hsum
  rw [hsum, key]

section
variable {a x i j k f r : Int} {y : Nat} (U : MidSetup S a x i j k f r y)
include U

theorem MidSetup.split_no_x {c u w : Nat} (h : SplitV S a x i j k (midV f a x i j k c) u w) : u ≠ 1 := by
  rintro rfl
  have e := split_critV U.fr h
  have nd := U.fr.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨t, ht, ut, n1, n2⟩ := crit_not_subset_two_edge202 U.fr (z := 1) (by omega) U.hpa U.hri nd.1.2.1
    (atomOf a x i j k 1) (atomOf a x i j k w)
  unfold midV at e
  rw [← e] at ut
  rcases h.2.2.2.2.2.1 t ht ut with h | h
  · exact n1 h
  · exact n2 h

theorem MidSetup.split_no_y {c u w : Nat} (h : SplitV S a x i j k (midV f a x i j k c) u w) : u ≠ y := by
  rintro rfl
  have e := split_critV U.fr h
  have nd := U.fr.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨hh, ey⟩ := U.markEx
  have only : ∀ b, S.Atom b → S.Entry f (atomOf a x i j k u) b → b = atomOf a x i j k 1 := by
    intro b hb eb
    rcases U.cols _ b eb with h | h
    · exact h
    · exfalso
      rw [h] at eb
      exact S.noLoop eb.1.1 _ (S.atSingle eb.1.1 eb.2.1 eb.2.2)
  obtain ⟨t, ht, ut, n1, n2⟩ := crit_not_subset_two_stamp202 U.fr (ex := 1) U.hy5 (by omega) ey
    only U.hpa U.hri nd.1.2.1 (atomOf a x i j k u) (atomOf a x i j k w)
  unfold midV at e
  rw [← e] at ut
  rcases h.2.2.2.2.2.1 t ht ut with h | h
  · exact n1 h
  · exact n2 h

/-- at most one split cell -/
theorem MidSetup.split_one {c c' u w u' w' : Nat} (hc : c < 5) (hc' : c' < 5)
    (h : SplitV S a x i j k (midV f a x i j k c) u w) (h' : SplitV S a x i j k (midV f a x i j k c') u' w') :
    c = c' := by
  have x1 := U.split_no_x h; have x2 := U.split_no_x h.symm
  have x3 := U.split_no_x h'; have x4 := U.split_no_x h'.symm
  have y1 := U.split_no_y h; have y2 := U.split_no_y h.symm
  have y3 := U.split_no_y h'; have y4 := U.split_no_y h'.symm
  have hu := h.1; have hw := h.2.1; have huw := h.2.2.1
  have hu' := h'.1; have hw' := h'.2.1; have huw' := h'.2.2.1
  -- a shared letter
  have share : ∀ {u0 w0 : Nat}, SplitV S a x i j k (midV f a x i j k c) u0 w0 →
      SplitV S a x i j k (midV f a x i j k c') u0 w0 ∨ SplitV S a x i j k (midV f a x i j k c') w0 u0 ∨ True := by
    intro _ _ _; exact .inr (.inr trivial)
  clear share
  have eqv : ∀ {t0 s0 s1 : Nat}, SplitV S a x i j k (midV f a x i j k c) t0 s0 →
      SplitV S a x i j k (midV f a x i j k c') t0 s1 → c = c' := by
    intro t0 s0 s1 h1 h2
    have e1 := split_critV U.fr h1
    have e2 := split_critV U.fr h2
    unfold midV at e1 e2
    exact atomOf_inj U.fr hc hc' (by omega)
  have hy5 := U.hy5; have hy1 := U.hy1
  rcases (by omega : u = u' ∨ u = w' ∨ w = u' ∨ w = w') with e | e | e | e
  · subst e; exact eqv h h'
  · subst e; exact eqv h h'.symm
  · subst e; exact eqv h.symm h'
  · subst e; exact eqv h.symm h'.symm

end
/-! ## words of one cell, for any value -/

def CellV (S : NS) (a x i j k v : Int) (wc : List Nat) : Prop :=
  (∀ w ∈ wc, w < 32 ∧ ∃ lst, S.Z v lst ∧ ∀ z, z < 5 → (hasBit w z = true ↔ atomOf a x i j k z ∈ lst)) ∧
  (∀ w ∈ wc, maskPop w = 1 → ∀ z, z < 5 → w = bitOf z →
    ∀ lst, S.Z v lst → atomOf a x i j k z ∈ lst → ∀ t ∈ lst, t = atomOf a x i j k z)

theorem fac_withV {a x i j k v : Int} (fr : S.Frame a x i j k) {z : Nat} (hz : z < 5)
    (u : S.Uses v (atomOf a x i j k z)) : ∃ lst, S.Z v lst ∧ atomOf a x i j k z ∈ lst := by
  obtain ⟨w0, hw0⟩ := S.factor u
  refine ⟨atomOf a x i j k z :: w0, ⟨fun t ht => ?_, by rw [List.sum_cons, hw0.2]; omega⟩, by simp⟩
  rcases List.mem_cons.mp ht with rfl | ht
  · exact atomOf_atom fr z hz
  · exact hw0.1 t ht

theorem cellWordsV {a x i j k v : Int} (fr : S.Frame a x i j k) (hcm : S.mem v ∧ 0 < v)
    {T : List Nat} {sp c : Nat} (hlt : getAtD T c 0 < 32)
    (hM : ∀ z, z < 5 → (hasBit (getAtD T c 0) z = true ↔ S.Uses v (atomOf a x i j k z)))
    (hsp : hasBit10 sp c = true ↔ ∃ u w, SplitV S a x i j k v u w)
    (hb : 1 ≤ maskPop (getAtD T c 0) ∧ maskPop (getAtD T c 0) ≤ 3) :
    ∃ wc ∈ cellW T sp c, CellV S a x i j k v wc := by
  rcases (by omega : maskPop (getAtD T c 0) = 1 ∨ maskPop (getAtD T c 0) = 2 ∨
      maskPop (getAtD T c 0) = 3) with h1 | h2 | h3
  · -- one letter
    obtain ⟨z, hsz⟩ := pop1_single hlt h1
    obtain ⟨hz, hmz⟩ := single_bits hlt hsz
    have only : ∀ t, S.Atom t → S.Uses v t → t = atomOf a x i j k z := by
      intro t ht ut
      obtain ⟨z', hz', rfl⟩ := atomOf_surj fr ht
      have := (hM z' hz').mpr ut
      rw [hmz, hasBit_bitOf z hz z' hz'] at this
      rw [(beq_iff_eq.mp this)]
    refine ⟨[getAtD T c 0], by unfold cellW; rw [beqT h1]; simp, ?_, ?_⟩
    · intro w hw
      rw [List.mem_singleton] at hw; subst hw
      refine ⟨hlt, ?_⟩
      obtain ⟨lst, hl⟩ := S.factor hcm.1
      refine ⟨lst, hl, fun z' hz' => ⟨fun hb' => ?_, fun hm => (hM z' hz').mpr (uses_of_mem hl hm)⟩⟩
      rw [hmz, hasBit_bitOf z hz z' hz'] at hb'
      have e := beq_iff_eq.mp hb'; subst e
      cases lst with
      | nil => have := hl.2; simp at this; omega
      | cons t rest =>
        have := only t (hl.1 t (by simp)) (uses_of_mem hl (by simp))
        rw [← this]; simp
    · intro w hw _ z0 hz0 hwz lst hl _ t ht
      rw [List.mem_singleton] at hw
      have e : z0 = z := bitOf_inj z0 hz0 z hz (by rw [← hwz, hw, hmz])
      subst e
      exact only t (hl.1 t ht) (uses_of_mem hl ht)
  · -- two letters
    obtain ⟨u, w, hp⟩ := pop2_pair hlt h2
    obtain ⟨hu, hv, ne, bits⟩ := pair_bits hlt hp
    have hne : atomOf a x i j k u ≠ atomOf a x i j k w := fun e => ne (atomOf_inj fr hu hv e)
    have uu := (hM u hu).mp ((bits u hu).mpr (.inl rfl))
    have uv := (hM w hv).mp ((bits w hv).mpr (.inr rfl))
    have sup : ∀ t, S.Atom t → S.Uses v t → t = atomOf a x i j k u ∨ t = atomOf a x i j k w := by
      intro t ht ut
      obtain ⟨z', hz', rfl⟩ := atomOf_surj fr ht
      rcases (bits z' hz').mp ((hM z' hz').mpr ut) with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    by_cases hs : hasBit10 sp c = true
    · obtain ⟨u', v', hs'⟩ := hsp.mp hs
      have sb : ∀ z, z < 5 → (hasBit (getAtD T c 0) z = true ↔ z = u' ∨ z = v') := by
        intro z hz
        rw [hM z hz]
        obtain ⟨hu', hv', _, uu', uv', sup', _⟩ := hs'
        constructor
        · intro wz
          rcases sup' _ (atomOf_atom fr z hz) wz with e | e
          · exact .inl (atomOf_inj fr hz hu' e)
          · exact .inr (atomOf_inj fr hz hv' e)
        · rintro (rfl | rfl)
          · exact uu'
          · exact uv'
      have mu' := (bits u' hs'.1).mp ((sb u' hs'.1).mpr (.inl rfl))
      have mv' := (bits v' hs'.2.1).mp ((sb v' hs'.2.1).mpr (.inr rfl))
      have pure : ∀ lst, S.Z v lst →
          (∀ t ∈ lst, t = atomOf a x i j k u) ∨ (∀ t ∈ lst, t = atomOf a x i j k w) :=
        fun lst hl => pure_among mu' mv' (hs'.2.2.2.2.2.2 lst hl)
      refine ⟨[bitOf u, bitOf w], by unfold cellW; rw [if_neg (by rw [h2]; decide), beqT h2, if_pos hs, hp]; simp, ?_, ?_⟩
      · intro w' hw
        have one : ∀ z, z < 5 → S.Uses v (atomOf a x i j k z) →
            (z = u ∨ z = w) → w' = bitOf z → w' < 32 ∧ ∃ lst, S.Z v lst ∧
              ∀ z', z' < 5 → (hasBit w' z' = true ↔ atomOf a x i j k z' ∈ lst) := by
          intro z hz uz hzuv hw'
          subst hw'
          obtain ⟨lst, hl, hm⟩ := fac_withV fr hz uz
          have pz : ∀ t ∈ lst, t = atomOf a x i j k z := by
            rcases pure lst hl with h | h <;> rcases hzuv with rfl | rfl
            · exact h
            · exact absurd (h _ hm) (Ne.symm hne)
            · exact absurd (h _ hm) hne
            · exact h
          refine ⟨by rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with
            rfl | rfl | rfl | rfl | rfl <;> decide, lst, hl, fun z' hz' => ?_⟩
          rw [hasBit_bitOf z hz z' hz', beq_iff_eq]
          constructor
          · rintro rfl; exact hm
          · intro h; exact (atomOf_inj fr hz' hz (pz _ h)).symm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact one u hu uu (.inl rfl) rfl
        · exact one w hv uv (.inr rfl) rfl
      · intro w' hw _ z0 hz0 hwz lst hl hm t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have hz0' : z0 = u ∨ z0 = w := by
          rcases hw with rfl | rfl
          · exact .inl (bitOf_inj z0 hz0 u hu hwz.symm)
          · exact .inr (bitOf_inj z0 hz0 w hv hwz.symm)
        rcases pure lst hl with h | h <;> rcases hz0' with rfl | rfl
        · exact h t ht
        · exact absurd (h _ hm) (Ne.symm hne)
        · exact absurd (h _ hm) hne
        · exact h t ht
    · have nsp : ¬ SplitV S a x i j k v u w := fun h => hs (hsp.mpr ⟨u, w, h⟩)
      have : ¬ ∀ lst, S.Z v lst →
          (∀ t ∈ lst, t = atomOf a x i j k u) ∨ (∀ t ∈ lst, t = atomOf a x i j k w) :=
        fun h => nsp ⟨hu, hv, ne, uu, uv, sup, h⟩
      obtain ⟨lst, hl, hn⟩ : ∃ lst, S.Z v lst ∧
          ¬ ((∀ t ∈ lst, t = atomOf a x i j k u) ∨ (∀ t ∈ lst, t = atomOf a x i j k w)) := by
        apply Classical.byContradiction
        intro h
        exact this (fun lst hl => Classical.byContradiction (fun h' => h ⟨lst, hl, h'⟩))
      have memu : atomOf a x i j k u ∈ lst := by
        apply Classical.byContradiction
        intro hnu
        apply hn; right
        intro t ht
        rcases sup t (hl.1 t ht) (uses_of_mem hl ht) with rfl | e
        · exact absurd ht hnu
        · exact e
      have memv : atomOf a x i j k w ∈ lst := by
        apply Classical.byContradiction
        intro hnv
        apply hn; left
        intro t ht
        rcases sup t (hl.1 t ht) (uses_of_mem hl ht) with e | rfl
        · exact e
        · exact absurd ht hnv
      refine ⟨[getAtD T c 0], by unfold cellW; rw [if_neg (by rw [h2]; decide), beqT h2, if_neg hs]; simp, ?_, ?_⟩
      · intro w' hw
        rw [List.mem_singleton] at hw; subst hw
        refine ⟨hlt, lst, hl, fun z hz => ⟨fun hb' => ?_, fun hm => (hM z hz).mpr (uses_of_mem hl hm)⟩⟩
        rcases (bits z hz).mp hb' with rfl | rfl
        · exact memu
        · exact memv
      · intro w' hw hp1
        rw [List.mem_singleton] at hw; subst hw
        rw [h2] at hp1; cases hp1
  · -- three letters
    obtain ⟨cv, hcv, hr, hp⟩ := words3 fr (pop3_mem _ hlt h3) hM
    refine ⟨cv, ?_, hr, hp⟩
    unfold cellW
    rw [if_neg (by rw [h3]; decide), if_neg (by rw [h3]; decide), beqT h3]
    exact hcv

end P20.E138
