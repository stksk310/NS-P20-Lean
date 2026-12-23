module

public import P20.SingleCell.Opt123

@[expose] public section

/-! Soundness of the table checker `tableOK`. -/
namespace P20.Chk

variable (atom : Nat → Int)

theorem coOf_mem (s : List Nat) (n : Nat) (x : Nat × Nat) (h : x ∈ coOf s n) :
    n < x.2 ∧ x.2 ≤ n + s.length := coOf_vars s n x h

/-- `mkWords_real` with the lower bound of each word. -/
theorem mkWords_lb (p q : Int) :
    ∀ (rs : List (Nat × List Nat)) (n : Nat) (val0 : Nat → Int),
      (∀ x ∈ rs, ∃ cs, RowWord atom p q x.1 x.2 cs ∧ (x.1 = 0 → ∀ c ∈ cs, 2 ≤ c)) →
      (∀ v, n < v → val0 v ≥ 1) →
      ∃ val : Nat → Int, (∀ v, v ≤ n → val v = val0 v) ∧ (∀ v, n < v → val v ≥ 1) ∧
        ∀ w ∈ mkWordsFrom n rs, wordOK atom val p q w ∧ ∀ x ∈ w.co, val x.2 ≥ lbOf w := by
  intro rs
  induction rs with
  | nil => intro n val0 _ h1; exact ⟨val0, fun _ _ => rfl, h1, by simp [mkWordsFrom]⟩
  | cons x rest ih =>
    intro n val0 hr h1
    obtain ⟨r, s⟩ := x
    obtain ⟨cs, ⟨hl, hpos, he⟩, h2⟩ := hr (r, s) (by simp)
    simp only at hl hpos he h2
    let val1 : Nat → Int := fun v => if n < v ∧ v ≤ n + s.length then cs.getD (v - n - 1) 1 else val0 v
    have h1' : ∀ v, n + s.length < v → val1 v ≥ 1 := by
      intro v hv; simp only [val1]; rw [if_neg (by omega)]; exact h1 v (by omega)
    obtain ⟨val, hsame, hge, hws⟩ := ih (n + s.length) val1 (fun y hy => hr y (by simp [hy])) h1'
    refine ⟨val, ?_, ?_, ?_⟩
    · intro v hv; rw [hsame v (by omega)]; simp only [val1]; rw [if_neg (by omega)]
    · intro v hv
      by_cases h : v ≤ n + s.length
      · rw [hsame v h]; simp only [val1]; rw [if_pos ⟨hv, h⟩]
        have hk : v - n - 1 < cs.length := by omega
        exact hpos _ (getD_mem 1 cs _ hk)
      · exact hge v (by omega)
    · intro w hw
      simp only [mkWordsFrom, List.mem_cons] at hw
      rcases hw with rfl|hw
      · refine ⟨?_, ?_⟩
        · unfold wordOK
          simp only
          rw [coOf_eval atom val s cs n hl (fun k hk => by
            rw [hsame (n + 1 + k) (by omega)]; simp only [val1]
            rw [if_pos (by omega)]; congr 1; omega)]
          exact he
        · intro y hy
          simp only at hy
          obtain ⟨a1, a2⟩ := coOf_mem s n y hy
          rw [hsame y.2 a2]; simp only [val1]; rw [if_pos ⟨a1, a2⟩]
          have hk : y.2 - n - 1 < cs.length := by omega
          have hm := getD_mem 1 cs _ hk
          unfold lbOf
          by_cases hr0 : r = 0
          · subst hr0; simp; exact h2 rfl _ hm
          · have : ¬ (!decide (5 ≤ r) && r % 5 == 0) = true := by
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
              omega
            rw [if_neg this]; exact hpos _ hm
      · exact hws w hw

theorem pairsFrom_mem : ∀ (l : List (List (List Nat))) (n : Nat) (x : Nat × List Nat),
    x ∈ pairsFrom n l → n ≤ x.1 ∧ x.2 ∈ l.getD (x.1 - n) []
  | [], _, _, h => by simp [pairsFrom] at h
  | f :: rest, n, x, h => by
    simp only [pairsFrom, List.mem_append, List.mem_map] at h
    rcases h with ⟨s, hs, rfl⟩|h
    · simpa using hs
    · obtain ⟨a, b⟩ := pairsFrom_mem rest (n + 1) x h
      refine ⟨by omega, ?_⟩
      have : x.1 - n = (x.1 - (n + 1)) + 1 := by omega
      rw [this]; simpa using b

theorem covered_mem (c sel : List (List (List Nat))) (h : covered c sel = true) (r : Nat)
    (s : List Nat) (hs : s ∈ c.getD r []) : s ∈ sel.getD r [] := by
  simp only [covered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hl, h⟩ := h
  have hr : r < 10 := by
    apply Classical.byContradiction; intro hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hs; simp at hs
  have := h r (by simp [idx10]; omega) s hs
  simpa using this

theorem idx10_mem (r : Nat) (h : r < 10) : r ∈ idx10 := by simp [idx10]; omega

/-- Semantic hypotheses on a support table: absent atoms are forbidden. -/
def TabForb (M : Int → Prop) (p q : Int) (U : Tab) : Prop :=
  ∀ (s : Bool) (t u : Nat), t < 5 → u < 5 →
    bget (U.getD ((if s then 5 else 0) + t) []) u = false → ¬ M (sideVal p q s + atom t - atom u)

theorem forbOf_sound (M : Int → Prop) (p q : Int) (U : Tab) (h : TabForb atom M p q U) :
    ∀ x ∈ forbOf U, ¬ M (sideVal p q x.1 + atom x.2.1 - atom x.2.2) := by
  intro x hx
  simp only [forbOf, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_cons,
    List.mem_nil_iff, or_false, Bool.not_eq_true'] at hx
  obtain ⟨s, -, t, ht, u, ⟨hu, hb⟩, rfl⟩ := hx
  exact h s t u (by rcases ht with rfl|rfl|rfl|rfl|rfl <;> decide)
    (by rcases hu with rfl|rfl|rfl|rfl|rfl <;> decide) hb

theorem lbEdges_sound (val : Nat → Int) (hz : val 0 = 0) (W : List Word)
    (h : ∀ w ∈ W, ∀ x ∈ w.co, val x.2 ≥ lbOf w) : ∀ e ∈ lbEdges W, edgeOK val e := by
  intro e he
  simp only [lbEdges, List.mem_flatMap, List.mem_map] at he
  obtain ⟨w, hw, x, hx, rfl⟩ := he
  unfold edgeOK; simp only; rw [hz]; have := h w hw x hx; omega

theorem getD_list_mem {α : Type} (d : α) (l : List α) (i : Nat) (h : i < l.length) :
    l.getD i d ∈ l := getD_mem d l i h

/-- **Soundness of the table checker.** Every valid selection of a real configuration is
one of the recorded residual selections. -/
theorem tableOK_sound (M : Int → Prop) (h0 : M 0) (hadd : ∀ a b, M a → M b → M (a + b))
    (p q : Int) (np : ¬ M p) (nq : ¬ M q) (nF : ¬ M (p + q))
    (hat : ∀ c, c < 5 → M (atom c))
    (U : Tab) (hU : TabForb atom M p q U)
    (certs : List (List (List (List Nat)) × Tree)) (resid : List (List (List (List Nat))))
    (hT : tableOK U certs resid = true)
    (sel : List (List (List Nat))) (hs : sel ∈ selsOf U) (hv : validSel sel = true)
    (hreal : ∀ r s, s ∈ sel.getD r [] →
      ∃ cs, RowWord atom p q r s cs ∧ (r = 0 → ∀ c ∈ cs, 2 ≤ c)) :
    sel ∈ resid := by
  simp only [tableOK, Bool.and_eq_true, List.all_eq_true] at hT
  obtain ⟨hc, hsel⟩ := hT
  have := hsel sel hs
  simp only [hv, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem,
    List.any_eq_true] at this
  rcases this with h|⟨ct, hct, hcov⟩
  · exact h
  · exfalso
    simp only [certsOK, List.all_eq_true] at hc
    have hck := hc ct hct
    obtain ⟨val, hsame, hge, hws⟩ := mkWords_lb atom p q (pairsFrom 0 ct.1) 0
      (fun v => if v = 0 then 0 else 1)
      (fun x hx => by
        obtain ⟨-, hm⟩ := pairsFrom_mem ct.1 0 x hx
        simp only [Nat.sub_zero] at hm
        exact hreal x.1 x.2 (covered_mem ct.1 sel hcov x.1 x.2 hm))
      (fun v hv => by simp only [if_neg (show v ≠ 0 by omega)]; omega)
    have hz : val 0 = 0 := by rw [hsame 0 (Nat.le_refl 0)]; simp
    have hv' : ∀ v, v ≠ 0 → val v ≥ 1 := fun v hv => hge v (by omega)
    have hw : ∀ i, i < (wordsOf ct.1).length → wordOK atom val p q ((wordsOf ct.1).getD i dw) :=
      fun i hi => (hws _ (getD_mem dw _ i hi)).1
    have hcs := lbEdges_sound val hz (wordsOf ct.1) (fun w hw => (hws w hw).2)
    exact checkT_sound (atom := atom) (val := val) (W := wordsOf ct.1) (forb := forbOf U)
      (M := M) (h0 := h0) (hadd := hadd) (p := p) (q := q) (np := np) (nq := nq) (nF := nF)
      (hforb := forbOf_sound atom M p q U hU) (hat := hat) (hw := hw) (hz := hz) (hv := hv')
      ct.2 _ hcs hck

end P20.Chk
