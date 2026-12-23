module

public import P20.TwoColour.Disp134
public import P20.Certificates.Index.PairCAll139
public import P20.SingleCell.FormBB125

@[expose] public section

/-! E139 (S13): two non-midpoint single-cell colours whose empty columns (as named by
    `colour134`) are the same column are excluded by the E89 certificates of `keepC` pairs. -/
namespace P20.Chk
open P20 P20.NS

theorem bbPerm139 (u v : Nat) (perm : List Nat) (h : exclBB u v perm = true) :
    u = 14 ∧ v = 14 ∧ perm = [1, 0, 2, 4, 3] := by
  simp [exclBB] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

variable {S : NS} {l g : List Int}

/-- Two distinct non-midpoint single-cell colours, given with their E89 colours and empty
    columns, cannot share the empty column. -/
theorem commonFalse139 {p q a x i j k p2 q2 a2 x2 i2 j2 k2 i1 j1 k1 i3 j3 k3 : Int} {m m2 : Nat}
    {u v e1 e2 : Nat}
    (C1 : S.SingleCell125 l g p q a x i j k m) (C2 : S.SingleCell125 l g p2 q2 a2 x2 i2 j2 k2 m2)
    (hd : p2 ≠ p ∧ p2 ≠ q)
    (hu : u ∈ kept89) (K1 : Colour128 S a x i1 j1 k1 p (sel89.getD u []))
    (B1 : u = 14 → Nonempty (S.FormBData125 l g p q a x i1 j1 k1 m) ∧ S.Uses (q + x) i1)
    (hv : v ∈ kept89) (K2 : Colour128 S a2 x2 i3 j3 k3 p2 (sel89.getD v []))
    (B2 : v = 14 → Nonempty (S.FormBData125 l g p2 q2 a2 x2 i3 j3 k3 m2) ∧ S.Uses (q2 + x2) i3)
    (m1 : e1 ∈ empties u) (n1 : ¬ S.FullAt (atomF a x i1 j1 k1 e1))
    (m2 : e2 ∈ empties v) (n2 : ¬ S.FullAt (atomF a2 x2 i3 j3 k3 e2))
    (same : atomF a x i1 j1 k1 e1 = atomF a2 x2 i3 j3 k3 e2) : False := by
  have F1 : S.FullAt (atomF a x i1 j1 k1 1) := ⟨p, a, C1.cell⟩
  have F2 : S.FullAt (atomF a2 x2 i3 j3 k3 1) := ⟨p2, a2, C2.cell⟩
  have hx : x2 ≠ x := by
    intro e
    rw [e] at C2
    rcases C1.exX.2.2 p2 a2 C2.cell with h | h
    · exact hd.1 h
    · exact hd.2 (by have := C1.pq; omega)
  obtain ⟨hp, hA⟩ := permFrames K1.C.fr K2.C.fr hx
  generalize permOf _ _ = perm at hp hA
  obtain ⟨pf, _, _⟩ := permFacts perm (.inr hp)
  by_cases huv : u ≤ v
  · cases hb : exclBB u v perm
    · have hk := keepC_of u v perm _ _ S.FullAt hA pf (frameInj K1.C.fr) e1 e2 m1 m2 n1 same F2
      obtain ⟨ch, ok⟩ := pairAllC139 u v hu hv huv perm hp hb hk
      exact pairFalse K1 K2 perm hp hA ch ok
    · obtain ⟨rfl, rfl, rfl⟩ := bbPerm139 u v perm hb
      obtain ⟨⟨F1⟩, U1⟩ := B1 rfl
      obtain ⟨⟨F2⟩, U2⟩ := B2 rfl
      have e0 := hA 0 (by omega)
      have e1 := hA 1 (by omega)
      have e2 := hA 2 (by omega)
      have e3 := hA 3 (by omega)
      have e4 := hA 4 (by omega)
      simp only [atomF, List.getD_cons_zero, List.getD_cons_succ] at e0 e1 e2 e3 e4
      subst e0 e1 e2 e3 e4
      exact noFormBB125 ⟨F1, F2, hd, U1, U2⟩
  · obtain ⟨hp', hinv⟩ := invFacts perm hp
    obtain ⟨pf1, _, _⟩ := permFacts (invP perm) (.inr hp')
    have hA' : ∀ c, c < 5 → atomF a x i1 j1 k1 c = atomF a2 x2 i3 j3 k3 ((invP perm).getD c 0) := by
      intro c hc
      rw [hA _ (pf1 c hc), hinv c hc]
    have hb : exclBB v u (invP perm) = false := by
      have : (v == 14) = false ∨ (u == 14) = false := by
        by_cases h : v = 14
        · right; simp; omega
        · left; simp [h]
      rcases this with h | h <;> simp [exclBB, h]
    have hk := keepC_of v u (invP perm) _ _ S.FullAt hA' pf1 (frameInj K2.C.fr) e2 e1 m2 m1 n2
      same.symm F1
    obtain ⟨ch, ok⟩ := pairAllC139 v u hv hu (by omega) (invP perm) hp' hb hk
    exact pairFalse K2 K1 (invP perm) hp' hA' ch ok

end P20.Chk
