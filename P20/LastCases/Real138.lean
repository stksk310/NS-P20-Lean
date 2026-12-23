module

public import P20.LastCases.Base138

@[expose] public section

/-!
# E138N Real138: the real contest outcomes satisfy the rules of `dfs2`

For a `Setup` with mark list `ms`, the real outcome function `realO` meets the local options
`opts`, the final condition `finalOK` and the vacancy bound along `ordOf (mkFz y ms)`, so by
`dfs2_mem` its outcome list is one of the tables enumerated from the root `rootOf y ms`.
-/
namespace P20.E138
open P20 P20.NS

variable {S : NS}

/-! ## pure facts -/

theorem allC_shape : ∀ e ∈ allC, e.1 < 5 ∧ 5 ≤ e.2 ∧ e.2 < 10 ∧ e.1 ≠ e.2 - 5 := by decide

theorem count5 (g : Nat → Bool) :
    (List.countP g [0, 1, 2, 3, 4] = 1 ↔ ∃ l, l < 5 ∧ g l = true ∧ ∀ l', l' < 5 → g l' = true → l' = l) := by
  constructor
  · intro h
    cases h0 : g 0 <;> cases h1 : g 1 <;> cases h2 : g 2 <;> cases h3 : g 3 <;> cases h4 : g 4 <;>
      simp [List.countP_cons, h0, h1, h2, h3, h4] at h
    all_goals first
      | exact ⟨0, by omega, h0, fun l' hl' hg => by
          rcases (by omega : l' = 0 ∨ l' = 1 ∨ l' = 2 ∨ l' = 3 ∨ l' = 4) with rfl | rfl | rfl | rfl | rfl <;> simp_all⟩
      | exact ⟨1, by omega, h1, fun l' hl' hg => by
          rcases (by omega : l' = 0 ∨ l' = 1 ∨ l' = 2 ∨ l' = 3 ∨ l' = 4) with rfl | rfl | rfl | rfl | rfl <;> simp_all⟩
      | exact ⟨2, by omega, h2, fun l' hl' hg => by
          rcases (by omega : l' = 0 ∨ l' = 1 ∨ l' = 2 ∨ l' = 3 ∨ l' = 4) with rfl | rfl | rfl | rfl | rfl <;> simp_all⟩
      | exact ⟨3, by omega, h3, fun l' hl' hg => by
          rcases (by omega : l' = 0 ∨ l' = 1 ∨ l' = 2 ∨ l' = 3 ∨ l' = 4) with rfl | rfl | rfl | rfl | rfl <;> simp_all⟩
      | exact ⟨4, by omega, h4, fun l' hl' hg => by
          rcases (by omega : l' = 0 ∨ l' = 1 ∨ l' = 2 ∨ l' = 3 ∨ l' = 4) with rfl | rfl | rfl | rfl | rfl <;> simp_all⟩
  · rintro ⟨l, hl, hg, hu⟩
    have u : ∀ l', l' < 5 → l' ≠ l → g l' = false := fun l' h1 h2 => by
      cases e : g l'
      · rfl
      · exact absurd (hu l' h1 e) h2
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [List.countP_cons, hg, u 0 (by omega), u 1 (by omega), u 2 (by omega), u 3 (by omega),
        u 4 (by omega)]

theorem count5_pos (g : Nat → Bool) (l : Nat) (hl : l < 5) (h : g l = true) :
    1 ≤ List.countP g [0, 1, 2, 3, 4] :=
  List.countP_pos_iff.mpr ⟨l, by simp; omega, h⟩

/-- contest counting per cell, with the own letter never used -/
theorem cnt_count (f : Nat → Nat → Bool) (hf : ∀ c, c < 10 → f c (c % 5) = false) (c : Nat) (hc : c < 10) :
    allC.countP (fun e => (Nat.beq e.1 c && f c (e.2 - 5)) || (Nat.beq e.2 c && f c e.1)) =
    List.countP (f c) [0, 1, 2, 3, 4] := by
  have h := hf c hc
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [allC, List.countP_cons, h] <;> omega

theorem beqT {m n : Nat} (h : m = n) : Nat.beq m n = true := by
  subst h
  cases h' : Nat.beq m m
  · exact absurd rfl (Nat.ne_of_beq_eq_false h')
  · rfl

theorem fz_get {y : Nat} {ms : List Nat} {c : Nat} (hc : c < 10) :
    (mkFz y ms).getD c 5 = if c = 0 then 1 else if c ∈ ms then y else 5 := by
  unfold mkFz
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
  simp only [Option.map_some, Option.getD_some]
  by_cases h0 : c = 0
  · subst h0; rfl
  · rw [if_neg (by intro h; exact h0 (Nat.eq_of_beq_eq_true h)), if_neg h0]
    by_cases hm : c ∈ ms
    · rw [if_pos (List.elem_eq_true_of_mem hm), if_pos hm]
    · rw [if_neg (by intro h; exact hm (List.mem_of_elem_eq_true h)), if_neg hm]

theorem frc_iff {y : Nat} (hy : y < 5) {ms : List Nat} {c : Nat} (hc : c < 10) :
    frc (mkFz y ms) c = true ↔ c = 0 ∨ c ∈ ms := by
  unfold frc
  rw [fz_get hc, Nat.blt_eq]
  by_cases h0 : c = 0
  · simp [h0]
  · by_cases hm : c ∈ ms <;> simp [h0, hm, hy]

theorem ms_shape {y : Nat} {ms : List Nat} (h : ms ∈ markSets y) :
    (∃ c, ms = [c]) ∨ (∃ c c', ms = [c, c'] ∧ c < 5 ∧ 5 ≤ c') := by
  unfold markSets at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
    exact .inl ⟨c, rfl⟩
  · obtain ⟨c, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨c', _, h⟩ := List.mem_filterMap.mp h
    split at h
    · rename_i hb
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hb
      exact .inr ⟨c, c', rfl, hb.1.1, hb.1.2⟩
    · cases h

/-- the forced vacancies of a root -/
theorem vp_mem {y : Nat} {ms : List Nat} (hms : ms ∈ markSets y) {g b : Nat}
    (h : (rootOf y ms).vp.contains (g, b) = true) :
    (g = 0 ∧ b = 7) ∨ (g ∈ ms ∧ b ∈ ms ∧ g < 5 ∧ 5 ≤ b) := by
  have h' := List.mem_of_elem_eq_true h
  unfold rootOf at h'
  simp only [List.mem_cons] at h'
  rcases h' with e | h'
  · simp only [Prod.mk.injEq] at e; exact .inl e
  · rcases ms_shape hms with ⟨c, rfl⟩ | ⟨c, c', rfl, h1, h2⟩
    · simp at h'
    · simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact .inr ⟨by simp, by simp, h1, h2⟩

theorem vp_of {y : Nat} {ms : List Nat} (hms : ms ∈ markSets y) {g b : Nat}
    (h : (g = 0 ∧ b = 7) ∨ (g ∈ ms ∧ b ∈ ms ∧ g < 5 ∧ 5 ≤ b)) :
    (rootOf y ms).vp.contains (g, b) = true := by
  apply List.elem_eq_true_of_mem
  unfold rootOf
  rcases h with ⟨rfl, rfl⟩ | ⟨hg, hb, h1, h2⟩
  · simp
  · rcases ms_shape hms with ⟨c, rfl⟩ | ⟨c, c', rfl, h3, h4⟩
    · simp at hg hb; omega
    · simp at hg hb
      have : g = c := by omega
      have : b = c' := by omega
      subst_vars
      simp

theorem gv (e : Out) :
    gn 0 e + gn 1 e + gn 2 e + gn 3 e + gn 4 e + gn 5 e + gn 6 e + gn 7 e + gn 8 e + gn 9 e +
      (if isVac e then 1 else 0) ≤ 1 := by
  have h := gn_sum e
  obtain ⟨g, b, t⟩ := e
  by_cases ht : Nat.beq t 2 = true
  · have := Nat.eq_of_beq_eq_true ht; subst this
    simp [gn, gives, isVac]
  · have : isVac (g, b, t) = false := by
      unfold isVac; simp only
      cases h' : Nat.beq t 2
      · rfl
      · exact absurd h' ht
    rw [this]; simpa using h

theorem csum_vacs (os : List Out) : csum os + vacs os ≤ os.length := by
  induction os with
  | nil => simp [csum, cnt, vacs]
  | cons e rest ih =>
    have h := gv e
    simp only [gn] at h
    simp only [csum, cnt, vacs, List.countP_cons, List.length_cons] at ih ⊢
    omega

def sumReq (fz : List Nat) : Nat :=
  req fz 0 + req fz 1 + req fz 2 + req fz 3 + req fz 4 + req fz 5 + req fz 6 + req fz 7 +
  req fz 8 + req fz 9

theorem sumReq_roots : ∀ y ∈ [0, 2, 3, 4], ∀ ms ∈ markSets y, sumReq (mkFz y ms) + ms.length = 19 := by
  decide

theorem cnt_perm {l l' : List (Nat × Nat)} (o : Nat → Nat → Nat) (h : l.Perm l') (c : Nat) :
    cnt (outs o l) c = cnt (outs o l') c := by
  unfold cnt outs; exact (h.map _).countP_eq _

theorem vacs_perm {l l' : List (Nat × Nat)} (o : Nat → Nat → Nat) (h : l.Perm l') :
    vacs (outs o l) = vacs (outs o l') := by
  unfold vacs outs; exact (h.map _).countP_eq _

theorem ordOf_perm (fz : List Nat) : (ordOf fz).Perm allC := by
  unfold ordOf; exact List.filter_append_perm _ _

section
variable {a x i j k p q r s : Int} {y : Nat} (U : Setup S a x i j k p q r s y)
include U

omit U in
theorem cellV_lo {g : Nat} (hg : g < 5) : cellV p q a x i j k g = p + atomOf a x i j k g := by
  unfold cellV; rw [if_pos hg, Nat.mod_eq_of_lt hg]

omit U in
theorem cellV_hi {b : Nat} (h1 : 5 ≤ b) (h2 : b < 10) :
    cellV p q a x i j k b = q + atomOf a x i j k (b - 5) := by
  unfold cellV; rw [if_neg (by omega), show b % 5 = b - 5 by omega]

theorem Setup.realO_spec {g b : Nat} (hg : g < 5) (h1 : 5 ≤ b) (h2 : b < 10) (ne : g ≠ b - 5) :
    (realO (S := S) p q a x i j k g b = 0 ↔ S.Uses (p + atomOf a x i j k g) (atomOf a x i j k (b - 5))) ∧
    (realO (S := S) p q a x i j k g b = 1 ↔ S.Uses (q + atomOf a x i j k (b - 5)) (atomOf a x i j k g)) ∧
    (realO (S := S) p q a x i j k g b = 2 ↔ S.P (p + atomOf a x i j k g - atomOf a x i j k (b - 5))) := by
  have T := tri U.asym (g := atomOf a x i j k g) (l := atomOf a x i j k (b - 5)) U.hp U.hpq
  unfold realO
  rw [cellV_lo hg, cellV_hi h1 h2]
  by_cases u0 : S.Uses (p + atomOf a x i j k g) (atomOf a x i j k (b - 5))
  · have n1 : ¬ S.Uses (q + atomOf a x i j k (b - 5)) (atomOf a x i j k g) := fun h => T.1 ⟨u0, h⟩
    have n2 : ¬ S.P (p + atomOf a x i j k g - atomOf a x i j k (b - 5)) := fun h => (T.2.2 h).1 u0
    simp [u0, n1, n2]
  · by_cases u1 : S.Uses (q + atomOf a x i j k (b - 5)) (atomOf a x i j k g)
    · have n2 : ¬ S.P (p + atomOf a x i j k g - atomOf a x i j k (b - 5)) := fun h => (T.2.2 h).2 u1
      simp [u0, u1, n2]
    · have v := T.2.1 u0 u1
      simp [u0, u1, v]

theorem Setup.vac0 {l : Nat} (hl : l < 5) (h0 : l ≠ 0)
    (hv : S.P (p + atomOf a x i j k 0 - atomOf a x i j k l)) : l = 2 := by
  have hh := U.atom l hl
  have e : S.Entry (p + a - atomOf a x i j k l) (atomOf a x i j k l) x :=
    ⟨hv, hh, by rw [show p + a - atomOf a x i j k l + atomOf a x i j k l = p + a by omega]; exact U.hpa.2.2⟩
  rcases U.two _ _ _ _ _ _ _ U.fr.hx U.hpa U.hri e with h | h | h
  · have nd := U.fr.nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    exact absurd h nd.1.2.1
  · exact absurd (atomOf_inj U.fr (by omega) hl (show atomOf a x i j k 0 = _ from h)) (Ne.symm h0)
  · exact (atomOf_inj U.fr (by omega) hl (show atomOf a x i j k 2 = _ from h)).symm

theorem Setup.markVacLo {g l : Nat} (hm : MarkC S p q a x i j k y g) (hg : g < 5) (hl : l < 5)
    (ne : g ≠ l) (hv : S.P (p + atomOf a x i j k g - atomOf a x i j k l)) :
    MarkC S p q a x i j k y (5 + l) := by
  have hs := hm.2.2
  rw [cellV_lo hg] at hs
  have e : S.Entry (p + atomOf a x i j k g - atomOf a x i j k l) (atomOf a x i j k l) (atomOf a x i j k y) :=
    ⟨hv, U.atom l hl, by rw [show p + atomOf a x i j k g - atomOf a x i j k l + atomOf a x i j k l =
      p + atomOf a x i j k g by omega]; exact hs⟩
  rcases U.stampY _ _ e with h | h
  · exact absurd (atomOf_inj U.fr hg hl (by omega)) ne
  · refine ⟨by omega, by omega, ?_⟩
    rw [cellV_hi (by omega) (by omega), show 5 + l - 5 = l by omega,
      show q + atomOf a x i j k l = p + atomOf a x i j k g by omega]
    exact hs

theorem Setup.markVacHi {g l : Nat} (hm : MarkC S p q a x i j k y (5 + l)) (hg : g < 5) (hl : l < 5)
    (ne : g ≠ l) (hv : S.P (p + atomOf a x i j k g - atomOf a x i j k l)) :
    MarkC S p q a x i j k y g := by
  have hs := hm.2.2
  rw [cellV_hi (by omega) (by omega), show 5 + l - 5 = l by omega] at hs
  have hv' := S.reflect U.asym hv
  rw [show S.F - (p + atomOf a x i j k g - atomOf a x i j k l) =
    q + atomOf a x i j k l - atomOf a x i j k g by have := U.hpq; omega] at hv'
  have e : S.Entry (q + atomOf a x i j k l - atomOf a x i j k g) (atomOf a x i j k g) (atomOf a x i j k y) :=
    ⟨hv', U.atom g hg, by rw [show q + atomOf a x i j k l - atomOf a x i j k g + atomOf a x i j k g =
      q + atomOf a x i j k l by omega]; exact hs⟩
  have eq : p + atomOf a x i j k g = q + atomOf a x i j k l := by
    rcases U.stampY _ _ e with h | h
    · omega
    · exact absurd (atomOf_inj U.fr hl hg (by omega)) (Ne.symm ne)
  have hs' : S.Single (cellV p q a x i j k g) (atomOf a x i j k y) := by
    rw [cellV_lo hg, eq]; exact hs
  refine ⟨by omega, ?_, hs'⟩
  rintro rfl
  rcases U.single_cell 0 (by omega) _ hs' with ⟨_, h⟩ | ⟨_, h, _⟩
  · exact U.hy1 (atomOf_inj U.fr U.hy5 (by omega) (show atomOf a x i j k y = atomOf a x i j k 1 from h))
  · exact h rfl

omit U in
theorem realO_le (g b : Nat) : realO (S := S) p q a x i j k g b ≤ 2 := by
  unfold realO
  split
  · omega
  · split <;> omega

theorem Setup.opts_mem {ms : List Nat} (hms : ms ∈ markSets y)
    (Hms : ∀ c, c ∈ ms ↔ MarkC S p q a x i j k y c) {e : Nat × Nat} (he : e ∈ allC) :
    realO (S := S) p q a x i j k e.1 e.2 ∈ opts (mkFz y ms) (rootOf y ms).vp e.1 e.2 := by
  obtain ⟨g, b⟩ := e
  obtain ⟨hg, h1, h2, ne⟩ := allC_shape _ he
  simp only at hg h1 h2 ne ⊢
  have sp := U.realO_spec hg h1 h2 ne
  have hl : b - 5 < 5 := by omega
  have hb5 : b = 5 + (b - 5) := by omega
  -- forced vacancies are real vacancies
  have V : (rootOf y ms).vp.contains (g, b) = true → realO (S := S) p q a x i j k g b = 2 := by
    intro hc
    apply sp.2.2.mpr
    rcases vp_mem hms hc with ⟨rfl, rfl⟩ | ⟨hgm, hbm, _, _⟩
    · show S.P (p + atomOf a x i j k 0 - atomOf a x i j k 2)
      rw [show p + atomOf a x i j k 0 - atomOf a x i j k 2 = r by have := U.r_eq; simp [atomOf]; omega]
      exact U.hr
    · have e := U.mark_val ((Hms g).mp hgm) ((Hms b).mp hbm)
      rw [cellV_lo hg, cellV_hi h1 h2] at e
      rw [e, show q + atomOf a x i j k (b - 5) - atomOf a x i j k (b - 5) = q by omega]
      exact U.hq
  -- a touched vacancy is forced
  have TV : realO (S := S) p q a x i j k g b = 2 → touchC (mkFz y ms) g b = true →
      (rootOf y ms).vp.contains (g, b) = true := by
    intro h2' ht
    have hv := sp.2.2.mp h2'
    apply vp_of hms
    unfold touchC at ht
    rcases Bool.or_eq_true _ _ ▸ ht with hf | hf
    · rcases (frc_iff U.hy5 (by omega)).mp hf with rfl | hgm
      · exact .inl ⟨rfl, by have := U.vac0 hl (by omega) hv; omega⟩
      · have m := U.markVacLo ((Hms g).mp hgm) hg hl ne hv
        rw [← hb5] at m
        exact .inr ⟨hgm, (Hms b).mpr m, hg, h1⟩
    · rcases (frc_iff U.hy5 h2).mp hf with h0 | hbm
      · omega
      · have m := (Hms b).mp hbm
        rw [hb5] at m
        have m' := U.markVacHi m hg hl ne hv
        exact .inr ⟨(Hms g).mpr m', hbm, hg, h1⟩
  have F0 : realO (S := S) p q a x i j k g b = 0 → frc (mkFz y ms) g = true →
      Nat.beq ((mkFz y ms).getD g 5) (b - 5) = true := by
    intro h0 hf
    have u := sp.1.mp h0
    rw [fz_get (by omega)]
    apply beqT
    rcases (frc_iff U.hy5 (by omega)).mp hf with rfl | hgm
    · simp only [if_true]
      have hs := U.hpa.2.2
      have := hs _ (U.atom _ hl) u
      exact (atomOf_inj U.fr (by omega) hl (show atomOf a x i j k 1 = _ from this.symm))
    · have m := (Hms g).mp hgm
      rw [if_neg m.2.1, if_pos hgm]
      have hs := m.2.2
      rw [cellV_lo hg] at hs
      exact (atomOf_inj U.fr hl U.hy5 (hs _ (U.atom _ hl) u)).symm
  have F1 : realO (S := S) p q a x i j k g b = 1 → frc (mkFz y ms) b = true →
      Nat.beq ((mkFz y ms).getD b 5) g = true := by
    intro h0 hf
    have u := sp.2.1.mp h0
    rw [fz_get h2]
    apply beqT
    rcases (frc_iff U.hy5 h2).mp hf with h0 | hbm
    · omega
    · have m := (Hms b).mp hbm
      rw [if_neg m.2.1, if_pos hbm]
      have hs := m.2.2
      rw [cellV_hi h1 h2] at hs
      exact (atomOf_inj U.fr hg U.hy5 (hs _ (U.atom _ hg) u)).symm
  unfold opts
  by_cases top : (touchC (mkFz y ms) g b && (rootOf y ms).vp.contains (g, b)) = true
  · rw [if_pos top]
    simp only [Bool.and_eq_true] at top
    rw [V top.2]; simp
  · rw [if_neg top]
    have hle := realO_le (S := S) (p := p) (q := q) (a := a) (x := x) (i := i) (j := j) (k := k) g b
    rcases (by omega : realO (S := S) p q a x i j k g b = 0 ∨ realO (S := S) p q a x i j k g b = 1 ∨
        realO (S := S) p q a x i j k g b = 2) with h | h | h
    · rw [h]
      apply List.mem_append_left; apply List.mem_append_left
      have : (!(frc (mkFz y ms) g) || Nat.beq ((mkFz y ms).getD g 5) (b - 5)) = true := by
        cases hf : frc (mkFz y ms) g
        · rfl
        · rw [F0 h hf]; rfl
      rw [if_pos this]; simp
    · rw [h]
      apply List.mem_append_left; apply List.mem_append_right
      have : (!(frc (mkFz y ms) b) || Nat.beq ((mkFz y ms).getD b 5) g) = true := by
        cases hf : frc (mkFz y ms) b
        · rfl
        · rw [F1 h hf]; rfl
      rw [if_pos this]; simp
    · rw [h]
      apply List.mem_append_right
      have : touchC (mkFz y ms) g b = false := by
        cases ht : touchC (mkFz y ms) g b
        · rfl
        · exact absurd (by rw [ht, TV h ht]; rfl) top
      rw [this]; simp

open Classical in
/-- does cell `c` use letter `l`? -/
noncomputable def fU (S : NS) (p q a x i j k : Int) (c l : Nat) : Bool :=
  decide (S.Uses (cellV p q a x i j k c) (atomOf a x i j k l))

theorem Setup.gives_eq {e : Nat × Nat} (he : e ∈ allC) (c : Nat) :
    gives c (e.1, e.2, realO (S := S) p q a x i j k e.1 e.2) =
    ((Nat.beq e.1 c && fU S p q a x i j k c (e.2 - 5)) || (Nat.beq e.2 c && fU S p q a x i j k c e.1)) := by
  obtain ⟨g, b⟩ := e
  obtain ⟨hg, h1, h2, ne⟩ := allC_shape _ he
  simp only at hg h1 h2 ne ⊢
  have T := tri U.asym (g := atomOf a x i j k g) (l := atomOf a x i j k (b - 5)) U.hp U.hpq
  have ex : ¬ (S.Uses (cellV p q a x i j k g) (atomOf a x i j k (b - 5)) ∧
      S.Uses (cellV p q a x i j k b) (atomOf a x i j k g)) := by
    rw [cellV_lo hg, cellV_hi h1 h2]; exact T.1
  unfold gives realO fU
  have k1 : Nat.beq 1 0 = false := rfl
  have k2 : Nat.beq 2 0 = false := rfl
  have k3 : Nat.beq 2 1 = false := rfl
  have k4 : Nat.beq 0 0 = true := rfl
  have k5 : Nat.beq 1 1 = true := rfl
  have k6 : Nat.beq 0 1 = false := rfl
  by_cases hgc : g = c
  · subst hgc
    have nb : Nat.beq b g = false := by
      cases h : Nat.beq b g
      · rfl
      · have := Nat.eq_of_beq_eq_true h; omega
    have bg : Nat.beq g g = true := beqT rfl
    by_cases u0 : S.Uses (cellV p q a x i j k g) (atomOf a x i j k (b - 5))
    · simp [u0, nb, bg, k1, k2, k3, k4, k5, k6]
    · by_cases u1 : S.Uses (cellV p q a x i j k b) (atomOf a x i j k g)
      · simp [u0, u1, nb, bg, k1, k2, k3, k4, k5, k6]
      · simp [u0, u1, nb, bg, k1, k2, k3, k4, k5, k6]
  · have ng : Nat.beq g c = false := by
      cases h : Nat.beq g c
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) hgc
    by_cases hbc : b = c
    · subst hbc
      have bb : Nat.beq b b = true := beqT rfl
      by_cases u0 : S.Uses (cellV p q a x i j k g) (atomOf a x i j k (b - 5))
      · have u1 : ¬ S.Uses (cellV p q a x i j k b) (atomOf a x i j k g) := fun h => ex ⟨u0, h⟩
        simp [u0, u1, ng, bb, k1, k2, k3, k4, k5, k6]
      · by_cases u1 : S.Uses (cellV p q a x i j k b) (atomOf a x i j k g)
        · simp [u0, u1, ng, bb, k1, k2, k3, k4, k5, k6]
        · simp [u0, u1, ng, bb, k1, k2, k3, k4, k5, k6]
    · have nb : Nat.beq b c = false := by
        cases h : Nat.beq b c
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hbc
      simp [ng, nb, k1, k2, k3, k4, k5, k6]

theorem Setup.fU_own (c : Nat) (hc : c < 10) : fU S p q a x i j k c (c % 5) = false := by
  unfold fU cellV
  have := S.noLoop (U.pq_cell c).1 (atomOf a x i j k (c % 5))
  simp [this]

theorem Setup.cnt_real (c : Nat) (hc : c < 10) (L : List (Nat × Nat)) (hL : L.Perm allC) :
    cnt (outs (realO (S := S) p q a x i j k) L) c = List.countP (fU S p q a x i j k c) [0, 1, 2, 3, 4] := by
  rw [cnt_perm _ hL]
  unfold cnt outs
  rw [List.countP_map]
  rw [← cnt_count (fU S p q a x i j k) (fun c hc => U.fU_own c hc) c hc]
  apply List.countP_congr
  intro e he
  have := U.gives_eq he c
  simp only [Function.comp] at this ⊢
  rw [this]

theorem Setup.fU_iff {c l : Nat} : fU S p q a x i j k c l = true ↔
    S.Uses (cellV p q a x i j k c) (atomOf a x i j k l) := by
  unfold fU; simp

theorem Setup.count_pos (c : Nat) (hc : c < 10) : 1 ≤ List.countP (fU S p q a x i j k c) [0, 1, 2, 3, 4] := by
  have hu := U.pq_cell c
  have hh := U.atom (c % 5) (Nat.mod_lt _ (by omega))
  obtain ⟨b, hb, ub⟩ := S.anyUse (hu.1.2 _ hh.1 hh.2.1)
    (by have := S.pfPositive hu.1; have := hh.2.1; omega)
  obtain ⟨l, hl, rfl⟩ := atomOf_surj U.fr hb
  exact count5_pos _ l hl (U.fU_iff.mpr (by unfold cellV; exact ub))

theorem Setup.count_one (c : Nat) (hc : c < 10) :
    List.countP (fU S p q a x i j k c) [0, 1, 2, 3, 4] = 1 ↔ ∃ z, S.Single (cellV p q a x i j k c) z := by
  rw [count5]
  constructor
  · rintro ⟨l, hl, hf, hu⟩
    refine ⟨atomOf a x i j k l, fun b hb ub => ?_⟩
    obtain ⟨l', hl', rfl⟩ := atomOf_surj U.fr hb
    rw [hu l' hl' (U.fU_iff.mpr ub)]
  · rintro ⟨z, hs⟩
    have hu := U.pq_cell c
    have hh := U.atom (c % 5) (Nat.mod_lt _ (by omega))
    have use := S.atSingle hu.1 hh hs
    obtain ⟨b, hb, ub⟩ := S.anyUse (hu.1.2 _ hh.1 hh.2.1)
      (by have := S.pfPositive hu.1; have := hh.2.1; omega)
    have hbz := hs b hb ub
    subst hbz
    obtain ⟨l, hl, rfl⟩ := atomOf_surj U.fr hb
    refine ⟨l, hl, U.fU_iff.mpr (by unfold cellV; exact use), fun l' hl' hf => ?_⟩
    exact atomOf_inj U.fr hl' hl (hs _ (U.atom l' hl') (U.fU_iff.mp hf))

theorem Setup.frc_single {ms : List Nat} (Hms : ∀ c, c ∈ ms ↔ MarkC S p q a x i j k y c)
    (c : Nat) (hc : c < 10) :
    frc (mkFz y ms) c = true ↔ ∃ z, S.Single (cellV p q a x i j k c) z := by
  rw [frc_iff U.hy5 hc]
  constructor
  · rintro (rfl | hm)
    · exact ⟨x, by rw [cellV_lo (by omega)]; exact U.hpa.2.2⟩
    · exact ⟨_, ((Hms c).mp hm).2.2⟩
  · rintro ⟨z, hs⟩
    rcases U.single_cell c hc z hs with ⟨h0, _⟩ | ⟨rfl, h0, _, _⟩
    · exact .inl h0
    · exact .inr ((Hms c).mpr ⟨hc, h0, hs⟩)

theorem Setup.final {ms : List Nat} (Hms : ∀ c, c ∈ ms ↔ MarkC S p q a x i j k y c)
    (L : List (Nat × Nat)) (hL : L.Perm allC) :
    finalOK (mkFz y ms) (outs (realO (S := S) p q a x i j k) L) = true := by
  unfold finalOK
  rw [List.all_eq_true]
  intro c hc
  have hc := List.mem_range.mp hc
  unfold cellOK
  rw [U.cnt_real c hc L hL]
  have pos := U.count_pos c hc
  have one := U.count_one c hc
  have fs := U.frc_single Hms c hc
  by_cases hf : frc (mkFz y ms) c = true
  · rw [if_pos hf]; exact beqT (one.mpr (fs.mp hf))
  · rw [if_neg hf]
    apply Nat.ble_eq.mpr
    have : List.countP (fU S p q a x i j k c) [0, 1, 2, 3, 4] ≠ 1 := fun h => hf (fs.mpr (one.mp h))
    omega

theorem Setup.vacs_le {ms : List Nat} (hms : ms ∈ markSets y)
    (Hms : ∀ c, c ∈ ms ↔ MarkC S p q a x i j k y c)
    (L : List (Nat × Nat)) (hL : L.Perm allC) :
    vacs (outs (realO (S := S) p q a x i j k) L) ≤ ms.length + 1 := by
  have hf := U.final Hms L hL
  have cv := csum_vacs (outs (realO (S := S) p q a x i j k) L)
  have len : (outs (realO (S := S) p q a x i j k) L).length = 20 := by
    unfold outs; rw [List.length_map, hL.length_eq]; rfl
  have r : ∀ c, c < 10 → req (mkFz y ms) c ≤ cnt (outs (realO (S := S) p q a x i j k) L) c :=
    fun c hc => cellOK_req _ (final_cell _ hf c hc)
  have sr : sumReq (mkFz y ms) + ms.length = 19 := by
    have hy : y ∈ [0, 2, 3, 4] := by
      have := U.hy5; have := U.hy1
      rcases (by omega : y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 4) with h | h | h | h <;> simp [h]
    exact sumReq_roots y hy ms hms
  have := r 0 (by omega); have := r 1 (by omega); have := r 2 (by omega); have := r 3 (by omega)
  have := r 4 (by omega); have := r 5 (by omega); have := r 6 (by omega); have := r 7 (by omega)
  have := r 8 (by omega); have := r 9 (by omega)
  unfold sumReq at sr; unfold csum at cv
  omega

/-- **Exhaustiveness of the root enumeration.** The real outcome list of a one-mark-one-edge
colour is among the tables enumerated from its root. -/
theorem Setup.inRoot : ∃ ms ∈ markSets y, (∀ c, c ∈ ms ↔ MarkC S p q a x i j k y c) ∧
    (outs (realO (S := S) p q a x i j k) (ordOf (mkFz y ms))).reverse ∈ runRoot (rootOf y ms) := by
  obtain ⟨ms, hms, Hms⟩ := U.marks
  refine ⟨ms, hms, Hms, ?_⟩
  have hL := ordOf_perm (mkFz y ms)
  have h := dfs2_mem (mkFz y ms) (rootOf y ms).vp (ms.length + 1) (realO (S := S) p q a x i j k)
    (ordOf (mkFz y ms)) []
    (fun e he => U.opts_mem hms Hms (hL.subset he))
    (by rw [List.nil_append]; exact U.final Hms _ hL)
    (by rw [List.nil_append]; exact U.vacs_le hms Hms _ hL)
  simpa [runRoot, rootOf, vacs] using h

end
end P20.E138
