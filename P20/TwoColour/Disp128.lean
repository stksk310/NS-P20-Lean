module

public import P20.SingleCell.Single123
public import P20.TwoColour.Perm128

@[expose] public section

/-! E128: each single-cell colour yields an E89 colour (`Colour128`) on a kept selection,
    or a contradiction (family A, E123A `resS*`).  Selection 14 also yields `FormBData125`. -/
namespace P20.Chk
open P20 P20.NS

set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 0

/-- `sel89` and `R33` agree up to the order of the words inside each cell. -/
theorem selIff10 : ∀ u, u < 33 → ∀ r, r < 10 →
    (∀ w ∈ (sel89.getD u []).getD r [], w ∈ ((R33.getD u (0, [])).2).getD r []) ∧
    (∀ w ∈ ((R33.getD u (0, [])).2).getD r [], w ∈ (sel89.getD u []).getD r []) := by
  decide +kernel

theorem selLen : ∀ u, u < 33 → (sel89.getD u []).length = 10 ∧ ((R33.getD u (0, [])).2).length = 10 ∧
    (sel89.getD u []).getD 0 [] = [[1]] := by
  decide +kernel

theorem selIff (u : Nat) (hu : u < 33) (r : Nat) (w : List Nat) :
    w ∈ (sel89.getD u []).getD r [] ↔ w ∈ ((R33.getD u (0, [])).2).getD r [] := by
  by_cases hr : r < 10
  · exact ⟨(selIff10 u hu r hr).1 w, (selIff10 u hu r hr).2 w⟩
  · obtain ⟨l1, l2, _⟩ := selLen u hu
    generalize sel89.getD u [] = A at l1 ⊢
    generalize (R33.getD u (0, [])).2 = B at l2 ⊢
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show A.length ≤ r by omega),
      List.getElem?_eq_none (show B.length ≤ r by omega)]

variable {S : NS} {l g : List Int} {p q a x i j k : Int} {m : Nat}

theorem mkColour (C' : Cell88 S a x i j k p) (sel : List (List (List Nat)))
    (hs : sel ∈ selsOf (tabOf S a x i j k p (S.F - p)))
    (hr : ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i j k) p (S.F - p) r sw cs ∧
      (r = 0 → ∀ c ∈ cs, 2 ≤ c))
    (u : Nat) (hu : u < 33) (hR : (R33.getD u (0, [])).2 = sel) :
    Colour128 S a x i j k p (sel89.getD u []) where
  C := C'
  hs := ⟨sel, hs, fun r w => by rw [← hR]; exact selIff u hu r w⟩
  h0 := (selLen u hu).2.2
  real := fun r sw h => hr r sw (by rw [← hR]; exact (selIff u hu r sw).mp h)

theorem usesWord2 (fr : S.Frame a x i j k) (A B : Int) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (e : q + x = A * i + B * j) : S.Uses (q + x) i := by
  have h1 := S.scaleMem fr.hi.1 (n := A - 1) (by omega)
  have h2 := S.scaleMem fr.hj.1 (n := B) (by omega)
  have h3 := S.add h1 h2
  have : (A - 1) * i = A * i - i := by rw [Int.sub_mul, Int.one_mul]
  unfold NS.Uses
  rw [show q + x - i = (A - 1) * i + B * j by omega]
  exact h3

theorem colour128 (C : S.SingleCell125 l g p q a x i j k m) :
    ∃ i' j' k' u, u ∈ kept89 ∧ Colour128 S a x i' j' k' p (sel89.getD u []) ∧
      (u = 14 → Nonempty (S.FormBData125 l g p q a x i' j' k' m) ∧ S.Uses (q + x) i') := by
  have hq : S.F - p = q := by have := C.pq; omega
  have C88 : Cell88 S a x i j k p := ⟨C.t.asym, C.fr, C.hp, by have := C.pq; have := C.pqNe; omega,
    C.cell, C.onlyP, by rw [hq]; exact C.onlyQ, C.kx, C.t.no⟩
  obtain ⟨i', j', k', t, C', tl, tg, sel, hs, hsel, _, hr⟩ := e88 C88
  have hs' : sel ∈ selsOf (tabOf S a x i' j' k' p (S.F - p)) := by rw [tg]; exact hsel
  have K := fun u hu hR => mkColour C' sel hs' hr u hu hR
  rw [hq] at tg
  have C2 : S.SingleCell125 l g p q a x i' j' k' m := { C with fr := C'.fr }
  have hr' : ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i' j' k') p q r sw cs :=
    fun r sw h => (hr r sw h).elim fun cs h => ⟨cs, by rw [← hq]; exact h.1⟩
  have mem := residCover t tl sel hs
  simp only [R33, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS0 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS1 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS2 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS3 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS4 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS5 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS6 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS7 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS8 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS9 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS10 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 11, by decide, K 11 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 12, by decide, K 12 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 13, by decide, K 13 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨i', j', k', 14, by decide, K 14 (by decide) rfl, fun _ => ⟨resS14 C2 tg hr', ?_⟩⟩
    obtain ⟨A, B, hA, hB, e⟩ := rowWord2 (hr' 6 [2, 3] (by simp))
    exact usesWord2 C'.fr A B hA hB (by simpa [sideVal, atomF] using e)
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 15, by decide, K 15 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 16, by decide, K 16 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 17, by decide, K 17 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 18, by decide, K 18 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 19, by decide, K 19 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 20, by decide, K 20 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS21 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 22, by decide, K 22 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 23, by decide, K 23 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 24, by decide, K 24 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 25, by decide, K 25 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 26, by decide, K 26 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 27, by decide, K 27 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 28, by decide, K 28 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 29, by decide, K 29 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 30, by decide, K 30 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 31, by decide, K 31 (by decide) rfl, fun h => absurd h (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 32, by decide, K 32 (by decide) rfl, fun h => absurd h (by decide)⟩

end P20.Chk
