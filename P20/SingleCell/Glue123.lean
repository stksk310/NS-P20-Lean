module

public import P20.SingleCell.Fin123
public import P20.Midpoint.Words

@[expose] public section

/-! From a numerical semigroup to the support tables of E88: rows and word families. -/
namespace P20.Chk
open P20 P20.NS
open Classical

def atomF (a x i j k : Int) : Nat → Int := fun c => [a, x, i, j, k].getD c 0

def posRow (A X I J K : Nat) : Row :=
  [decide (0 < A), decide (0 < X), decide (0 < I), decide (0 < J), decide (0 < K)]

def coefs (A X I J K : Nat) (s : List Nat) : List Int := s.map fun c => ([A, X, I, J, K].getD c 0 : Nat)

theorem wordSum (a x i j k : Int) (A X I J K : Nat) :
    (coefs A X I J K (supp (posRow A X I J K))).length = (supp (posRow A X I J K)).length ∧
    (∀ c ∈ coefs A X I J K (supp (posRow A X I J K)), 1 ≤ c) ∧
    word5 a x i j k A X I J K = (((supp (posRow A X I J K)).zip (coefs A X I J K (supp (posRow A X I J K)))).map
      (fun y => y.2 * atomF a x i j k y.1)).sum := by
  simp only [word5, multValue]
  rcases Nat.eq_zero_or_pos A with hA|hA <;> rcases Nat.eq_zero_or_pos X with hX|hX <;>
  rcases Nat.eq_zero_or_pos I with hI|hI <;> rcases Nat.eq_zero_or_pos J with hJ|hJ <;>
  rcases Nat.eq_zero_or_pos K with hK|hK <;>
  simp [posRow, supp, suppFrom, coefs, atomF, hA, hX, hI, hJ, hK] <;> omega

theorem posRow_mem (A X I J K : Nat) : posRow A X I J K ∈ allVecs := allVecs_mem _ (by simp [posRow])

variable (S : NS) {a x i j k : Int}

noncomputable def U5 (a x i j k v : Int) : Row :=
  [decide (S.Uses v a), decide (S.Uses v x), decide (S.Uses v i), decide (S.Uses v j), decide (S.Uses v k)]

theorem U5_mem (v : Int) : U5 S a x i j k v ∈ allVecs := allVecs_mem _ (by simp [U5])

theorem bget_U5 (v : Int) (c : Nat) (hc : c < 5) :
    bget (U5 S a x i j k v) c = true ↔ S.Uses v (atomF a x i j k c) := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp [U5, bget, atomF]

theorem bget_posRow (A X I J K : Nat) (c : Nat) (hc : c < 5) :
    bget (posRow A X I J K) c = true ↔ 0 < [A, X, I, J, K].getD c 0 := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp [posRow, bget]

theorem bget_ge (r : Row) (c : Nat) (hc : 5 ≤ c) (hr : r ∈ allVecs) : bget r c = false := by
  have : r.length = 5 := by
    unfold allVecs at hr; simp only [List.mem_flatMap, List.mem_map, List.mem_cons] at hr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hr; rfl
  unfold bget; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- A real word of `v` whose letter set is `w`. -/
def RealW (a x i j k v : Int) (w : List Nat) : Prop :=
  ∃ A X I J K, v = word5 a x i j k A X I J K ∧ supp (posRow A X I J K) = w

theorem wordSub (fr : S.Frame a x i j k) {v : Int} {A X I J K : Nat}
    (e : v = word5 a x i j k A X I J K) : subRow (posRow A X I J K) (U5 S a x i j k v) = true := by
  obtain ⟨ua, ux, ui, uj, uk⟩ := S.wordUses fr e
  simp only [subRow, idx5, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true']
  simp only [posRow, bget, U5, List.getD_cons_zero, List.getD_cons_succ, decide_eq_false_iff_not,
    decide_eq_true_eq, Nat.not_lt, Nat.le_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : A = 0
    · exact .inl h
    · exact .inr (ua (by omega))
  · by_cases h : X = 0
    · exact .inl h
    · exact .inr (ux (by omega))
  · by_cases h : I = 0
    · exact .inl h
    · exact .inr (ui (by omega))
  · by_cases h : J = 0
    · exact .inl h
    · exact .inr (uj (by omega))
  · by_cases h : K = 0
    · exact .inl h
    · exact .inr (uk (by omega))

theorem exWord (fr : S.Frame a x i j k) {v : Int} (c : Nat) (hc : c < 5)
    (h : S.Uses v (atomF a x i j k c)) :
    ∃ A X I J K, v = word5 a x i j k A X I J K ∧ bget (posRow A X I J K) c = true := by
  obtain ⟨A, X, I, J, K, e⟩ := S.factor5 fr h
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp only [atomF, List.getD_cons_zero, List.getD_cons_succ] at e
  · exact ⟨A+1, X, I, J, K, by simp only [word5, nextMult] at e ⊢; omega, by simp [posRow, bget]⟩
  · exact ⟨A, X+1, I, J, K, by simp only [word5, nextMult] at e ⊢; omega, by simp [posRow, bget]⟩
  · exact ⟨A, X, I+1, J, K, by simp only [word5, nextMult] at e ⊢; omega, by simp [posRow, bget]⟩
  · exact ⟨A, X, I, J+1, K, by simp only [word5, nextMult] at e ⊢; omega, by simp [posRow, bget]⟩
  · exact ⟨A, X, I, J, K+1, by simp only [word5, nextMult] at e ⊢; omega, by simp [posRow, bget]⟩

theorem subRow_self (R : Row) : subRow R R = true := by
  simp [subRow, idx5]

theorem cands_self (R : Row) (c : Nat) (hR : R ∈ allVecs) : R ∈ cands R c := by
  unfold cands; split
  · rw [List.mem_filter]; exact ⟨hR, by simp [subRow_self, *]⟩
  · simp

theorem cands_sub (R r : Row) (c : Nat) (hr : r ∈ allVecs) (hs : subRow r R = true)
    (hc : bget r c = true) (hRc : bget R c = true) : r ∈ cands R c := by
  unfold cands; rw [if_pos hRc, List.mem_filter]; exact ⟨hr, by simp [hs, hc]⟩

theorem cnt_pos : ∀ R ∈ allVecs, 1 ≤ cntT R → ∃ c, c < 5 ∧ bget R c = true := by
  have h : allVecs.all (fun R => !decide (1 ≤ cntT R) || idx5.any (fun c => bget R c)) = true := by
    decide +kernel
  intro R hR h1
  rw [List.all_eq_true] at h
  have := h R hR
  simp only [h1, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, idx5,
    List.mem_cons, List.mem_nil_iff, or_false] at this
  obtain ⟨c, hc, hb⟩ := this
  exact ⟨c, by omega, hb⟩

theorem rowFamily (fr : S.Frame a x i j k) (v : Int) (h1 : 1 ≤ cntT (U5 S a x i j k v))
    (h3 : cntT (U5 S a x i j k v) ≤ 3)
    (hx : cntT (U5 S a x i j k v) = 2 → bget (U5 S a x i j k v) 1 = true →
      RealW a x i j k v (supp (U5 S a x i j k v))) :
    ∃ f ∈ options (supp (U5 S a x i j k v)), (∀ w ∈ f, RealW a x i j k v w) ∧
      (isDP f = true → ¬ RealW a x i j k v (supp (U5 S a x i j k v))) := by
  generalize hRdef : U5 S a x i j k v = R at *
  have hR : R ∈ allVecs := hRdef ▸ U5_mem S v
  obtain ⟨c0, hc0, hb0⟩ := cnt_pos R hR h1
  -- a real word with full support forces every chosen row to be `R`
  have fullR : ∀ w, RealW a x i j k v w → w = supp R →
      ∃ A X I J K, v = word5 a x i j k A X I J K ∧ posRow A X I J K = R := by
    rintro w ⟨A, X, I, J, K, e, hw⟩ rfl
    exact ⟨A, X, I, J, K, e, supp_inj _ (posRow_mem _ _ _ _ _) R hR hw⟩
  by_cases hfull : ∃ A X I J K, v = word5 a x i j k A X I J K ∧ posRow A X I J K = R
  · obtain ⟨A, X, I, J, K, e, hp⟩ := hfull
    have rw0 : RealW a x i j k v (supp R) := ⟨A, X, I, J, K, e, by rw [hp]⟩
    have hn : needFull R [R, R, R, R, R] = false := by
      unfold needFull
      apply Bool.eq_false_iff.mpr; intro hh
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        bne_iff_ne, ne_eq] at hh
      have := hh.2 c0 (by simp [idx5]; omega)
      rcases this with h|h
      · rw [hb0] at h; exact Bool.noConfusion h
      · apply h; rcases (show c0 = 0 ∨ c0 = 1 ∨ c0 = 2 ∨ c0 = 3 ∨ c0 = 4 by omega) with
          rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨f, hf, hok⟩ := finChoice R hR h1 h3 R R R R R (cands_self R 0 hR) (cands_self R 1 hR)
      (cands_self R 2 hR) (cands_self R 3 hR) (cands_self R 4 hR) hn
    refine ⟨f, hf, ?_, ?_⟩
    · intro w hw
      simp only [famOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hok
      obtain ⟨c, hc, hbc, hs⟩ := hok.1 w hw
      have : [R, R, R, R, R].getD c [] = R := by
        simp [idx5] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [this] at hs; rw [← hs]; exact rw0
    · intro hdp
      simp only [famOK, Bool.and_eq_true, List.all_eq_true, hdp, Bool.not_true, Bool.false_or,
        Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hok
      have := hok.2 c0 (by simp [idx5]; omega)
      rcases this with h|h
      · rw [hb0] at h; exact absurd h (by decide)
      · exfalso; apply h; rcases (show c0 = 0 ∨ c0 = 1 ∨ c0 = 2 ∨ c0 = 3 ∨ c0 = 4 by omega) with
          rfl|rfl|rfl|rfl|rfl <;> rfl
  · have pick : ∀ c, c < 5 → ∃ r, r ∈ cands R c ∧ (bget R c = true → RealW a x i j k v (supp r)) := by
      intro c hc
      by_cases hbc : bget R c = true
      · have hu := (bget_U5 S v c hc).mp (hRdef ▸ hbc)
        obtain ⟨A, X, I, J, K, e, hb⟩ := exWord S fr c hc hu
        have hs := wordSub S fr e
        rw [hRdef] at hs
        exact ⟨posRow A X I J K, cands_sub R _ c (posRow_mem _ _ _ _ _) hs hb hbc,
          fun _ => ⟨A, X, I, J, K, e, rfl⟩⟩
      · exact ⟨R, cands_self R c hR, fun h => absurd h hbc⟩
    obtain ⟨r0, m0, w0⟩ := pick 0 (by omega)
    obtain ⟨r1, m1, w1⟩ := pick 1 (by omega)
    obtain ⟨r2, m2, w2⟩ := pick 2 (by omega)
    obtain ⟨r3, m3, w3⟩ := pick 3 (by omega)
    obtain ⟨r4, m4, w4⟩ := pick 4 (by omega)
    have hn : needFull R [r0, r1, r2, r3, r4] = false := by
      apply Bool.eq_false_iff.mpr; intro hh
      unfold needFull at hh
      simp only [Bool.and_eq_true, beq_iff_eq] at hh
      exact hfull (fullR _ (hx hh.1.1 hh.1.2) rfl)
    obtain ⟨f, hf, hok⟩ := finChoice R hR h1 h3 r0 r1 r2 r3 r4 m0 m1 m2 m3 m4 hn
    refine ⟨f, hf, ?_, fun _ hw => hfull (fullR _ hw rfl)⟩
    intro w hw
    simp only [famOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hok
    obtain ⟨c, hc, hbc, hs⟩ := hok.1 w hw
    simp [idx5] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl
    · rw [← hs]; exact w0 hbc
    · rw [← hs]; exact w1 hbc
    · rw [← hs]; exact w2 hbc
    · rw [← hs]; exact w3 hbc
    · rw [← hs]; exact w4 hbc

end P20.Chk
