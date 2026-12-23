module

public import P20.SingleCell.Final123
public import P20.SingleCell.ResidForms123

@[expose] public section

/-! E88 global + residual connections: a single-cell colour gives FormB/FormC data of E125H
    or an empty column.  The residual `S24` is the explicit hypothesis `QCase123` (E98-Q). -/
namespace P20.Chk
open P20 P20.NS

/-- The 33 residual selections of E88 global (E95 names `S0`–`S32`, in this order). -/
def R33 : List (Nat × List (List (List Nat))) := [
  (9, [[[1]], [[0, 2]], [[3, 4]], [[0, 2]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1, 3]]]),
  (9, [[[1]], [[0, 2]], [[3, 4]], [[0], [2]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1, 3]]]),
  (9, [[[1]], [[0], [2]], [[3, 4]], [[0, 2]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1, 3]]]),
  (10, [[[1]], [[0, 2]], [[3, 4]], [[0, 2, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (10, [[[1]], [[0, 2]], [[3, 4]], [[0, 2], [0, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (10, [[[1]], [[0, 2]], [[3, 4]], [[0, 2], [2, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (10, [[[1]], [[0, 2]], [[3, 4]], [[0, 4], [2, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (10, [[[1]], [[0, 2]], [[3, 4]], [[2, 4], [0]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (10, [[[1]], [[0, 2]], [[3, 4]], [[0, 4], [2]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (10, [[[1]], [[0], [2]], [[3, 4]], [[0, 2, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (21, [[[1]], [[0], [2]], [[3, 4]], [[0, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (25, [[[1]], [[0, 2]], [[3, 4]], [[0, 1, 4]], [[2, 3]], [[2, 4]], [[2, 4]], [[0, 3]], [[0, 1]], [[0, 1]]]),
  (25, [[[1]], [[0, 2]], [[3, 4]], [[0, 1, 4]], [[2, 3]], [[2, 4]], [[2], [4]], [[0, 3]], [[0, 1]], [[0, 1]]]),
  (25, [[[1]], [[0, 2]], [[3, 4]], [[0, 1, 4]], [[2, 3]], [[2], [4]], [[2, 4]], [[0, 3]], [[0, 1]], [[0, 1]]]),
  (27, [[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 3, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (27, [[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 3, 4]], [[2], [3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (27, [[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 3], [2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (27, [[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 3], [3, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (27, [[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 4], [3, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (27, [[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[3, 4], [2]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (27, [[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 4], [3]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (28, [[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (29, [[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[3, 4]], [[2], [3]], [[0, 4]], [[0, 1]], [[0, 1]]]),
  (30, [[[1]], [[0, 2]], [[1, 3]], [[0, 4]], [[2, 3]], [[2, 4]], [[3, 4]], [[0, 3]], [[0, 1]], [[0, 2]]]),
  (32, [[[1]], [[0, 2]], [[1, 3]], [[0, 4]], [[2, 3]], [[2, 4]], [[3, 4]], [[0, 3]], [[0, 1]], [[0, 1, 2]]]),
  (32, [[[1]], [[0, 2]], [[1, 3]], [[0, 4]], [[2, 3]], [[2, 4]], [[3, 4]], [[0, 3]], [[0, 1]], [[0, 1], [0, 2]]]),
  (32, [[[1]], [[0, 2]], [[1, 3]], [[0, 4]], [[2, 3]], [[2, 4]], [[3, 4]], [[0, 3]], [[0, 1]], [[0, 2], [1]]]),
  (40, [[[1]], [[0, 2, 3]], [[3, 4]], [[1, 4]], [[0, 2]], [[2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]]),
  (40, [[[1]], [[0, 2], [0, 3]], [[3, 4]], [[1, 4]], [[0, 2]], [[2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]]),
  (40, [[[1]], [[0, 3], [2, 3]], [[3, 4]], [[1, 4]], [[0, 2]], [[2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]]),
  (40, [[[1]], [[0, 3], [2]], [[3, 4]], [[1, 4]], [[0, 2]], [[2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]]),
  (98, [[[1]], [[2, 3]], [[3, 4]], [[1, 4]], [[0, 2]], [[2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]]),
  (100, [[[1]], [[2, 3]], [[3, 4]], [[1, 4]], [[0, 2]], [[1, 2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]])]

/-- Every residual selection of `e88` is one of the 33 listed selections (kernel computation). -/
theorem residCover : ∀ t, t < 104 → ∀ sel, sel ∈ residL.getD t [] → (t, sel) ∈ R33 := by
  decide +kernel

/-- The remaining residual `S24` (E98-Q, table 32): columns `a` and `j` cannot both be full. -/
def QCase123 : Prop :=
  ∀ (S : NS) (l g : List Int) (p q a x i j k : Int) (m : Nat), S.SingleCell125 l g p q a x i j k m →
    tabOf S a x i j k p q = normTabs.getD 32 [] →
    (∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[1, 3]], [[0, 4]], [[2, 3]], [[2, 4]], [[3, 4]], [[0, 3]], [[0, 1]], [[0, 1, 2]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) →
    ¬ S.FullAt a ∨ ¬ S.FullAt j

/-- Output of the single-cell analysis: FormB / FormC data of E125H, or an empty column. -/
def SingleOut123 (S : NS) (l g : List Int) (p q a x : Int) (m : Nat) : Prop :=
  ∃ i j k, Nonempty (S.FormBData125 l g p q a x i j k m) ∨ Nonempty (S.FormCData125 l g p q a x i j k m) ∨
    (S.Frame a x i j k ∧ (¬ S.FullAt a ∨ ¬ S.FullAt i ∨ ¬ S.FullAt j))

theorem single123 (hQ : QCase123) {S : NS} {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) : SingleOut123 S l g p q a x m := by
  have hq : S.F - p = q := by have := C.pq; omega
  have C88 : Cell88 S a x i j k p := ⟨C.t.asym, C.fr, C.hp, by have := C.pq; have := C.pqNe; omega,
    C.cell, C.onlyP, by rw [hq]; exact C.onlyQ, C.kx, C.t.no⟩
  obtain ⟨i', j', k', t, C', tl, tg, sel, hs, _, _, hr⟩ := e88 C88
  rw [hq] at tg hr
  have C2 : S.SingleCell125 l g p q a x i' j' k' m := { C with fr := C'.fr }
  have hr' : ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i' j' k') p q r sw cs :=
    fun r sw h => (hr r sw h).elim fun cs h => ⟨cs, h.1⟩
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
    exact ⟨i', j', k', .inr (.inr ⟨C'.fr, .inr (.inl (resS11 C2 tg hr'))⟩)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', .inr (.inr ⟨C'.fr, .inr (.inl (resS12 C2 tg hr'))⟩)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', .inr (.inr ⟨C'.fr, .inr (.inl (resS13 C2 tg hr'))⟩)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inl (resS14 C2 tg hr')⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inl (resS15 C2 tg hr')⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inl (resS16 C2 tg hr')⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inl (resS17 C2 tg hr')⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inl (resS18 C2 tg hr')⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inl (resS19 C2 tg hr')⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inl (resS20 C2 tg hr')⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS21 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inl (resS22 C2 tg hr')⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inr (.inl (resS23 C2 tg hr'))⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', .inr (.inr ⟨C'.fr, (hQ S l g p q a x i' j' k' m C2 tg hr').elim .inl
      (fun h => .inr (.inr h))⟩)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inr (.inl (resS25 C2 tg hr'))⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inr (.inl (resS26 C2 tg hr'))⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inr (.inl (resS27 C2 tg hr'))⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inr (.inl (resS28 C2 tg hr'))⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inr (.inl (resS29 C2 tg hr'))⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inr (.inl (resS30 C2 tg hr'))⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, .inr (.inl (resS31 C2 tg hr'))⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', .inr (.inr ⟨C'.fr, .inr (.inl (resS32 C2 tg hr'))⟩)⟩

/-- `QCase123` holds: it is E98-Q (`noFormQ127`, E127Q) applied through `resS24`. -/
theorem qCase123 : QCase123 := by
  intro S l g p q a x i j k m C tg hr
  by_cases ha : S.FullAt a
  · by_cases hj : S.FullAt j
    · exact (resS24 C tg hr ha hj).elim
    · exact .inr hj
  · exact .inl ha


/-- Corollary: a single-cell colour forces an empty column other than `x`. -/
theorem singleEmpty123 {S : NS} {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) : ∃ z, S.Atom z ∧ z ≠ x ∧ ¬ S.FullAt z := by
  obtain ⟨i', j', k', h⟩ := single123 qCase123 C
  have xne : ∀ {c}, S.Frame a x i' j' k' → c = a ∨ c = i' ∨ c = j' → c ≠ x := by
    intro c fr hc
    have nd := fr.nd
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at nd
    rcases hc with rfl | rfl | rfl <;> omega
  rcases h with ⟨⟨F⟩⟩ | ⟨⟨F⟩⟩ | ⟨fr, h | h | h⟩
  · exact ⟨i', F.C.fr.hi, xne F.C.fr (.inr (.inl rfl)), (schemaB_H125 F).1⟩
  · exact ⟨i', F.C.fr.hi, xne F.C.fr (.inr (.inl rfl)), (schemaC_H125 F).1⟩
  · exact ⟨a, fr.ha, xne fr (.inl rfl), h⟩
  · exact ⟨i', fr.hi, xne fr (.inr (.inl rfl)), h⟩
  · exact ⟨j', fr.hj, xne fr (.inr (.inr rfl)), h⟩

end P20.Chk