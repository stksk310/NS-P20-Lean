module

public import P20.SingleCell.BoundSem133

@[expose] public section

/-! E133S Real133: `realSel` of E123A, also returning the row specifications (`RowSpec`) of the
selection, which the bound edges need (split rule of two-support rows). -/
namespace P20.Chk
open P20 P20.NS
open Classical

variable {S : NS} {a x i j k : Int}

section
variable {p : Int} (C : Cell88 S a x i j k p)
include C

theorem realSel133 (h3 : ∀ r, r < 10 → cntT (U5 S a x i j k (rv p (S.F - p) a x i j k r)) ≤ 3) :
    ∃ sel, sel ∈ selsOf (tabOf S a x i j k p (S.F - p)) ∧ validSel sel = true ∧
      (∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i j k) p (S.F - p) r sw cs ∧
        (r = 0 → ∀ c ∈ cs, 2 ≤ c)) ∧
      ∀ r, r < 10 → RowSpec S a x i j k (rv p (S.F - p) a x i j k r) (sel.getD r []) := by
  have spec : ∀ r, r < 10 → ∃ f, RowSpec S a x i j k (rv p (S.F - p) a x i j k r) f := by
    intro r hr
    obtain ⟨hm, hpos⟩ := rv_mem C r
    exact rowFamily S C.fr _ (cnt_U5_pos C _ hm hpos) (h3 r hr) (xRule C _)
  let F : Nat → List (List Nat) := fun r => if h : r < 10 then Classical.choose (spec r h) else []
  have hF : ∀ r (h : r < 10), RowSpec S a x i j k (rv p (S.F - p) a x i j k r) (F r) := by
    intro r h; simp only [F, dif_pos h]; exact Classical.choose_spec (spec r h)
  let sel := [F 0, F 1, F 2, F 3, F 4, F 5, F 6, F 7, F 8, F 9]
  have gd : ∀ r, sel.getD r [] = F r := by
    intro r
    by_cases hr : r < 10
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 by omega)
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · have : F r = [] := by simp only [F, dif_neg hr]
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [sel]; omega)]; rfl
  refine ⟨sel, ?_, ?_, ?_, fun r hr => by rw [gd r]; exact hF r hr⟩
  · apply prod_mem
    · simp [sel, tabOf]
    · intro r hr
      have hr' : r < 10 := by simpa [tabOf] using hr
      rw [gd r]
      have := (hF r hr').1
      rw [← tabOf_get S p (S.F - p) r hr'] at this
      have e : ((tabOf S a x i j k p (S.F - p)).map fun v => options (supp v)).getD r [] =
          options (supp ((tabOf S a x i j k p (S.F - p)).getD r [])) := by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 by omega)
          with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [e]; exact this
  · unfold validSel
    rw [List.all_eq_true]; intro r1 m1; rw [List.all_eq_true]; intro r2 m2
    have l1 : r1 < 10 := by simp [idx10] at m1; omega
    have l2 : r2 < 10 := by simp [idx10] at m2; omega
    rw [gd, gd]
    exact dpPairSem C r1 r2 l1 l2 _ _ (hF r1 l1) (hF r2 l2)
  · intro r sw hs
    rw [gd] at hs
    by_cases hr : r < 10
    · have rw' := (hF r hr).2.1 sw hs
      by_cases r0 : r = 0
      · subst r0
        have hf := (hF 0 hr).1
        have e0 : U5 S a x i j k (rv p (S.F - p) a x i j k 0) = [false, true, false, false, false] :=
          row0 C
        rw [e0] at hf
        have hm : F 0 = [[1]] := by simpa [supp, suppFrom, options] using hf
        rw [hm] at hs
        obtain ⟨cs, h1, h2⟩ := row0Coef C sw hs [] rw'
        exact ⟨cs, h1, fun _ => h2⟩
      · obtain ⟨cs, h1⟩ := rowWordOf (S := S) (p := p) r sw rw'
        exact ⟨cs, h1, fun h => absurd h r0⟩
    · simp only [F, dif_neg hr] at hs; simp at hs


end
end P20.Chk
