module

public import P20.SingleCell.Sel123

@[expose] public section

/-! Support tables of a singleton cell (E88 §1) and their finite enumeration. -/
namespace P20.Chk

abbrev Row := List Bool
abbrev Tab := List Row

def bget (v : Row) (c : Nat) : Bool := v.getD c false
def cntT (v : Row) : Nat := (v.filter id).length

def allVecs : List Row :=
  [false, true].flatMap fun b0 => [false, true].flatMap fun b1 => [false, true].flatMap fun b2 =>
  [false, true].flatMap fun b3 => [false, true].map fun b4 => [b0, b1, b2, b3, b4]

/-- Row `r` (P layer `0..4`, Q layer `5..9`, input `r % 5`). -/
def rowOK (r : Nat) (v : Row) : Bool :=
  v.length == 5 && !bget v (r % 5) &&
  (if r == 0 then v == [false, true, false, false, false] else decide (2 ≤ cntT v)) &&
  (if r == 7 || r == 8 || r == 9 then bget v 0 else true)

def cand (r : Nat) : List Row := allVecs.filter (rowOK r)

def oppOK (vp vq : Row) (t u : Nat) : Bool := t == u || !(bget vp u && bget vq t)

def candQ (u : Nat) (P : Tab) : List Row :=
  (cand (5 + u)).filter (fun v => [0, 1, 2, 3, 4].all (fun t => oppOK (P.getD t []) v t u))

def genAll : List Tab :=
  (cand 0).flatMap fun r0 => (cand 1).flatMap fun r1 => (cand 2).flatMap fun r2 =>
  (cand 3).flatMap fun r3 => (cand 4).flatMap fun r4 =>
  (candQ 0 [r0, r1, r2, r3, r4]).flatMap fun q0 => (candQ 1 [r0, r1, r2, r3, r4]).flatMap fun q1 =>
  (candQ 2 [r0, r1, r2, r3, r4]).flatMap fun q2 => (candQ 3 [r0, r1, r2, r3, r4]).flatMap fun q3 =>
  (candQ 4 [r0, r1, r2, r3, r4]).map fun q4 => [r0, r1, r2, r3, r4, q0, q1, q2, q3, q4]

theorem allVecs_mem (v : Row) (h : v.length = 5) : v ∈ allVecs := by
  match v, h with
  | [b0, b1, b2, b3, b4], _ =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem cand_mem (r : Nat) (v : Row) (h : rowOK r v = true) : v ∈ cand r := by
  unfold cand; rw [List.mem_filter]
  refine ⟨allVecs_mem v ?_, h⟩
  unfold rowOK at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1

theorem genAll_mem (r0 r1 r2 r3 r4 q0 q1 q2 q3 q4 : Row)
    (h0 : rowOK 0 r0 = true) (h1 : rowOK 1 r1 = true) (h2 : rowOK 2 r2 = true) (h3 : rowOK 3 r3 = true)
    (h4 : rowOK 4 r4 = true) (g0 : rowOK 5 q0 = true) (g1 : rowOK 6 q1 = true) (g2 : rowOK 7 q2 = true)
    (g3 : rowOK 8 q3 = true) (g4 : rowOK 9 q4 = true)
    (opp : ∀ t u, t < 5 → u < 5 →
      oppOK ([r0, r1, r2, r3, r4].getD t []) ([q0, q1, q2, q3, q4].getD u []) t u = true) :
    [r0, r1, r2, r3, r4, q0, q1, q2, q3, q4] ∈ genAll := by
  have cq : ∀ u (q : Row), u < 5 → rowOK (5 + u) q = true → [q0, q1, q2, q3, q4].getD u [] = q →
      q ∈ candQ u [r0, r1, r2, r3, r4] := by
    intro u q hu hr hq
    unfold candQ; rw [List.mem_filter]
    refine ⟨cand_mem _ q hr, ?_⟩
    rw [List.all_eq_true]
    intro t ht
    have o := opp t u (by simp at ht; omega) hu
    rw [hq] at o; exact o
  unfold genAll
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨r0, cand_mem _ _ h0, r1, cand_mem _ _ h1, r2, cand_mem _ _ h2, r3, cand_mem _ _ h3,
    r4, cand_mem _ _ h4, q0, cq 0 q0 (by omega) g0 rfl, q1, cq 1 q1 (by omega) g1 rfl,
    q2, cq 2 q2 (by omega) g2 rfl, q3, cq 3 q3 (by omega) g3 rfl, q4, cq 4 q4 (by omega) g4 rfl, rfl⟩

end P20.Chk
