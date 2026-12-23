module

public import P20.SingleCell.Chk123

@[expose] public section

/-! Words generated from a selection of supports, and their realisation. -/
namespace P20.Chk

def coOf : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | c :: s, n => (c, n + 1) :: coOf s (n + 1)

def mkWordsFrom : Nat → List (Nat × List Nat) → List Word
  | _, [] => []
  | n, (r, s) :: rest => ⟨decide (5 ≤ r), r % 5, coOf s n⟩ :: mkWordsFrom (n + s.length) rest

variable (atom : Nat → Int)

/-- A real word of row `r` with support `s` and positive coefficients `cs`. -/
def RowWord (p q : Int) (r : Nat) (s : List Nat) (cs : List Int) : Prop :=
  cs.length = s.length ∧ (∀ c ∈ cs, 1 ≤ c) ∧
  sideVal p q (decide (5 ≤ r)) + atom (r % 5) = ((s.zip cs).map (fun x => x.2 * atom x.1)).sum

theorem getD_mem {α : Type} (d : α) : ∀ (l : List α) (k : Nat), k < l.length → l.getD k d ∈ l
  | [], _, h => by simp at h
  | a :: l, 0, _ => by simp
  | a :: l, k + 1, h => by
    simp only [List.getD_cons_succ, List.mem_cons]
    exact .inr (getD_mem d l k (by simp at h; omega))

theorem coOf_vars (s : List Nat) (n : Nat) : ∀ x ∈ coOf s n, n < x.2 ∧ x.2 ≤ n + s.length := by
  induction s generalizing n with
  | nil => simp [coOf]
  | cons c s ih =>
    intro x hx
    simp only [coOf, List.mem_cons] at hx
    rcases hx with rfl|hx
    · simp
    · have := ih (n + 1) x hx; simp; omega

theorem coOf_eval (val : Nat → Int) (s : List Nat) (cs : List Int) (n : Nat) (hl : cs.length = s.length)
    (hv : ∀ k, k < s.length → val (n + 1 + k) = cs.getD k 1) :
    ((coOf s n).map (fun x => val x.2 * atom x.1)).sum = ((s.zip cs).map (fun x => x.2 * atom x.1)).sum := by
  induction s generalizing n cs with
  | nil => simp [coOf]
  | cons c s ih =>
    match cs, hl with
    | d :: cs', hl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [coOf, List.map_cons, List.sum_cons, List.zip_cons_cons]
      have h0 := hv 0 (by simp)
      simp at h0
      rw [h0, ih cs' (n + 1) hl (fun k hk => by
        have := hv (k + 1) (by simp; omega)
        simp at this; rw [show n + 1 + 1 + k = n + 1 + (k + 1) by omega]; exact this)]

theorem mkWords_real (p q : Int) :
    ∀ (rs : List (Nat × List Nat)) (n : Nat) (val0 : Nat → Int),
      (∀ x ∈ rs, ∃ cs, RowWord atom p q x.1 x.2 cs) → (∀ v, n < v → val0 v ≥ 1) →
      ∃ val : Nat → Int, (∀ v, v ≤ n → val v = val0 v) ∧ (∀ v, n < v → val v ≥ 1) ∧
        ∀ w ∈ mkWordsFrom n rs, wordOK atom val p q w := by
  intro rs
  induction rs with
  | nil => intro n val0 _ h1; exact ⟨val0, fun _ _ => rfl, h1, by simp [mkWordsFrom]⟩
  | cons x rest ih =>
    intro n val0 hr h1
    obtain ⟨r, s⟩ := x
    obtain ⟨cs, hl, hpos, he⟩ := hr (r, s) (by simp)
    simp only at hl hpos he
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
      · unfold wordOK
        simp only
        rw [coOf_eval atom val s cs n hl (fun k hk => by
          rw [hsame (n + 1 + k) (by omega)]; simp only [val1]
          rw [if_pos (by omega)]; congr 1; omega)]
        exact he
      · exact hws w hw

end P20.Chk
