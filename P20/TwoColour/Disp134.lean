module

public import P20.TwoColour.Disp128
public import P20.TwoColour.Pair134

@[expose] public section

/-! E134: `colour128` with the empty column.  Besides the E89 colour, each kept selection `u`
    names an empty column among the atoms `empties u` (E123A `resS*`; E125H `schemaB_H125` and
    `schemaC_H125`; for S24 the dichotomy of E127Q). -/
namespace P20.Chk
open P20 P20.NS

variable {S : NS} {l g : List Int} {p q a x i j k : Int} {m : Nat}

/-- Some atom among `empties u` is an empty column. -/
def EmptyAt (S : NS) (u : Nat) (f : Nat → Int) : Prop := ∃ e, e ∈ empties u ∧ ¬ S.FullAt (f e)

theorem colour134 (C : S.SingleCell125 l g p q a x i j k m) :
    ∃ i' j' k' u, u ∈ kept89 ∧ Colour128 S a x i' j' k' p (sel89.getD u []) ∧
      (u = 14 → Nonempty (S.FormBData125 l g p q a x i' j' k' m) ∧ S.Uses (q + x) i') ∧
      EmptyAt S u (atomF a x i' j' k') := by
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
    exact ⟨i', j', k', 11, by decide, K 11 (by decide) rfl, fun h => absurd h (by decide),
      ⟨2, by decide, resS11 C2 tg hr'⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 12, by decide, K 12 (by decide) rfl, fun h => absurd h (by decide),
      ⟨2, by decide, resS12 C2 tg hr'⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 13, by decide, K 13 (by decide) rfl, fun h => absurd h (by decide),
      ⟨2, by decide, resS13 C2 tg hr'⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨i', j', k', 14, by decide, K 14 (by decide) rfl, fun _ => ⟨resS14 C2 tg hr', ?_⟩, (resS14 C2 tg hr').elim fun F => ⟨2, by decide, (schemaB_H125 F).1⟩⟩
    obtain ⟨A, B, hA, hB, e⟩ := rowWord2 (hr' 6 [2, 3] (by simp))
    exact usesWord2 C'.fr A B hA hB (by simpa [sideVal, atomF] using e)
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 15, by decide, K 15 (by decide) rfl, fun h => absurd h (by decide),
      (resS15 C2 tg hr').elim fun F => ⟨2, by decide, (schemaB_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 16, by decide, K 16 (by decide) rfl, fun h => absurd h (by decide),
      (resS16 C2 tg hr').elim fun F => ⟨2, by decide, (schemaB_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 17, by decide, K 17 (by decide) rfl, fun h => absurd h (by decide),
      (resS17 C2 tg hr').elim fun F => ⟨2, by decide, (schemaB_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 18, by decide, K 18 (by decide) rfl, fun h => absurd h (by decide),
      (resS18 C2 tg hr').elim fun F => ⟨2, by decide, (schemaB_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 19, by decide, K 19 (by decide) rfl, fun h => absurd h (by decide),
      (resS19 C2 tg hr').elim fun F => ⟨2, by decide, (schemaB_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 20, by decide, K 20 (by decide) rfl, fun h => absurd h (by decide),
      (resS20 C2 tg hr').elim fun F => ⟨2, by decide, (schemaB_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact (resS21 C2 tg hr').elim
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 22, by decide, K 22 (by decide) rfl, fun h => absurd h (by decide),
      (resS22 C2 tg hr').elim fun F => ⟨2, by decide, (schemaB_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 23, by decide, K 23 (by decide) rfl, fun h => absurd h (by decide),
      (resS23 C2 tg hr').elim fun F => ⟨4, by decide, (schemaC_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 24, by decide, K 24 (by decide) rfl, fun h => absurd h (by decide),
      by
      by_cases ha : S.FullAt a
      · exact ⟨3, by decide, fun hj => resS24 C2 tg hr' ha hj⟩
      · exact ⟨0, by decide, ha⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 25, by decide, K 25 (by decide) rfl, fun h => absurd h (by decide),
      (resS25 C2 tg hr').elim fun F => ⟨4, by decide, (schemaC_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 26, by decide, K 26 (by decide) rfl, fun h => absurd h (by decide),
      (resS26 C2 tg hr').elim fun F => ⟨4, by decide, (schemaC_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 27, by decide, K 27 (by decide) rfl, fun h => absurd h (by decide),
      (resS27 C2 tg hr').elim fun F => ⟨2, by decide, (schemaC_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 28, by decide, K 28 (by decide) rfl, fun h => absurd h (by decide),
      (resS28 C2 tg hr').elim fun F => ⟨2, by decide, (schemaC_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 29, by decide, K 29 (by decide) rfl, fun h => absurd h (by decide),
      (resS29 C2 tg hr').elim fun F => ⟨2, by decide, (schemaC_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 30, by decide, K 30 (by decide) rfl, fun h => absurd h (by decide),
      (resS30 C2 tg hr').elim fun F => ⟨2, by decide, (schemaC_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 31, by decide, K 31 (by decide) rfl, fun h => absurd h (by decide),
      (resS31 C2 tg hr').elim fun F => ⟨2, by decide, (schemaC_H125 F).1⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i', j', k', 32, by decide, K 32 (by decide) rfl, fun h => absurd h (by decide),
      ⟨2, by decide, resS32 C2 tg hr'⟩⟩

end P20.Chk
