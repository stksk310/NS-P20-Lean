module

public import P20.Owned.Word120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

/-- E119R-C §1, main case (`q+n1` written as the single letter `n3`): the orientation
cannot turn at atoms `0,2`. -/
theorem Rig.pentTurn {p q n0 n1 n2 n3 n4 L0 R2 L2 R4 L3 R0 l3 r2 l4 r3 l0 r4 : Int}
    (R : S.Rig p q n0 n1 n2 n3 n4)
    (hL0 : 0 ≤ L0) (hR2 : 0 ≤ R2) (hL2 : 0 ≤ L2) (hR4 : 0 ≤ R4) (hL3 : 0 ≤ L3) (hR0 : 0 ≤ R0)
    (hl3 : 0 ≤ l3) (hr2 : 0 ≤ r2) (hl4 : l4 = 0) (hr3 : 0 ≤ r3) (hl0 : 0 ≤ l0) (hr4 : 0 ≤ r4)
    (p1 : p + n1 = L0*n0 + R2*n2) (p3 : p + n3 = L2*n2 + R4*n4) (p4 : p + n4 = L3*n3 + R0*n0)
    (coh4 : ∀ X' I' : Int, 1 ≤ X' → 1 ≤ I' → p + n4 = X'*n3 + I'*n0 → 1 ≤ L3 ∧ 1 ≤ R0)
    (q0 : q + n0 = l3*n3 + r2*n2) (q1 : q + n1 = l4*n4 + r3*n3)
    (coh1 : ∀ X' I' : Int, 1 ≤ X' → 1 ≤ I' → q + n1 = X'*n4 + I'*n3 → 1 ≤ l4 ∧ 1 ≤ r3)
    (q2 : q + n2 = l0*n0 + r4*n4)
    (coh2 : ∀ X' I' : Int, 1 ≤ X' → 1 ≤ I' → q + n2 = X'*n0 + I'*n4 → 1 ≤ l0 ∧ 1 ≤ r4)
    (P1 : S.Row p n1 n0 n2) (P3 : S.Row p n3 n2 n4) (P4 : S.Row p n4 n3 n0)
    (Q0 : S.Row q n0 n3 n2) (Q1 : S.Row q n1 n4 n3) (Q2 : S.Row q n2 n0 n4)
    (Q3 : S.Row q n3 n1 n0)
    (hL : L0 ≤ R0) (hR : R2 ≤ L2) : False := by
  have fr := R.frame
  obtain ⟨d01,d02,d03,d04,d12,d13,d14,d23,d24,d34⟩ := distinct5 fr.nd
  have n0p := fr.ha.2.1
  have n1p := fr.hx.2.1
  have n2p := fr.hi.2.1
  have n3p := fr.hj.2.1
  have qp := S.pfPositive R.hq.1
  have row : ∀ r y, S.P r → S.Atom y → S.mem (r + y) := fun r y hr hy => hr.1.2 y hy.1 hy.2.1
  subst hl4
  -- P3 + P4 − P1
  have L3z : L3 = 0 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+n4) (c0 := R0-L0) (c1 := 1) (c2 := L2-R2) (c3 := L3-1)
      (c4 := R4) (by omega) (by omega) (by omega) (by omega) hR4
      (by simp only [Int.sub_mul, Int.one_mul]; omega)).2.2.1 (by omega)
    rcases P4.only n1 fr.hx (.inl u) with h|h
    · exact d13 h
    · exact d01 h.symm
  have R4z : R4 = 0 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+n3) (c0 := R0-L0) (c1 := 1) (c2 := L2-R2) (c3 := L3)
      (c4 := R4-1) (by omega) (by omega) (by omega) hL3 (by omega)
      (by simp only [Int.sub_mul, Int.one_mul]; omega)).2.2.1 (by omega)
    rcases P3.only n1 fr.hx (.inl u) with h|h
    · exact d12 h
    · exact d14 h
  subst L3z R4z
  -- lemma M makes both comparisons strict
  have sR0 : L0 < R0 := by
    apply Classical.byContradiction; intro c
    exact noDom R.hp fr.hk fr.hj fr.ha P4 P1 (by omega)
      (combUses fr (c0 := L0-R0) (c1 := 0) (c2 := R2) (c3 := 0) (c4 := 0) (by omega) (by omega)
        hR2 (by omega) (by omega) (by simp only [Int.sub_mul, Int.zero_mul]; omega)).1
  have sL2 : R2 < L2 := by
    apply Classical.byContradiction; intro c
    exact noDom R.hp fr.hj fr.hi fr.hk P3 P1 (by omega)
      (combUses fr (c0 := L0) (c1 := 0) (c2 := R2-L2) (c3 := 0) (c4 := 0) hL0 (by omega)
        (by omega) (by omega) (by omega) (by simp only [Int.sub_mul, Int.zero_mul]; omega)).1
  have r3p : 1 ≤ r3 := by
    apply Classical.byContradiction; intro c
    have : r3 = 0 := by omega
    subst this; simp at q1; omega
  -- the row p + n4 is one-support
  have noU : ¬ S.Uses (p+n4) n3 := by
    intro u
    obtain ⟨X, Y, hX, hY, e⟩ := usesWord (row _ _ R.hp fr.hk) fr.hj
      (fun z hz w => P4.only z hz (.inl w)) u
    rcases (by omega : Y = 0 ∨ 1 ≤ Y) with Y0|Y1
    · subst Y0
      exact cmpRows R.hp R.hq fr.hk fr.hj fr.ha fr.hx fr.hk fr.hj P4 Q1 fr.hj (c1 := X) (c2 := r3)
        (by rw [e, Int.zero_mul, Int.add_zero]) (by rw [q1, Int.zero_mul, Int.zero_add])
        (fun e => R.noCoin fr.hk fr.hx e)
    · have := coh4 X Y hX Y1 e; omega
  have sP4 : S.Single (p+n4) n0 := fun b hb u => by
    rcases P4.only b hb (.inl u) with h|h
    · exact (noU (h ▸ u)).elim
    · exact h
  -- property (N): q + n1 is not one-support, hence also a single letter n4
  have uQ1 : S.Uses (q+n1) n4 := by
    apply Classical.byContradiction; intro h
    have sQ1 : S.Single (q+n1) n3 := fun b hb u => by
      rcases Q1.only b hb (.inl u) with h'|h'
      · exact (h (h' ▸ u)).elim
      · exact h'
    rcases R.cross fr.hk fr.hx fr.ha fr.hj (fun e => d14 e.symm) sP4 sQ1 with u|u
    · rcases P4.only n1 fr.hx (.inl u) with h'|h'
      · exact d13 h'
      · exact d01 h'.symm
    · exact h u
  obtain ⟨X1, Y1, hX1, hY1, e1⟩ := usesWord (row _ _ R.hq fr.hx) fr.hk
    (fun z hz w => Q1.only z hz (.inl w)) uQ1
  have Y1z : Y1 = 0 := by
    apply Classical.byContradiction; intro c
    have := coh1 X1 Y1 hX1 (by omega) e1; omega
  subst Y1z
  -- q + n2 cohabits
  have l0p : 1 ≤ l0 := by
    apply Classical.byContradiction; intro c
    have : l0 = 0 := by omega
    subst this
    exact cmpRows R.hq R.hq fr.hi fr.ha fr.hk fr.hx fr.hk fr.hj Q2 Q1 fr.hk (c1 := r4) (c2 := X1)
      (by rw [q2, Int.zero_mul, Int.zero_add]) (by rw [e1, Int.zero_mul, Int.add_zero])
      (by omega)
  have r4p : 1 ≤ r4 := by
    apply Classical.byContradiction; intro c
    have : r4 = 0 := by omega
    subst this
    exact cmpRows R.hq R.hp fr.hi fr.ha fr.hk fr.hk fr.hj fr.ha Q2 P4 fr.ha (c1 := l0) (c2 := R0)
      (by rw [q2, Int.zero_mul, Int.add_zero]) (by rw [p4, Int.zero_mul, Int.zero_add])
      (fun e => R.noCoin fr.hk fr.hi e.symm)
  -- P3 + Q2 − P1 + n3 − n4
  have hLl : l0 < L0 := by
    apply Classical.byContradiction; intro c
    have m := (combUses fr (V := q+n3-n4) (c0 := l0-L0) (c1 := 1) (c2 := L2-R2-1) (c3 := 0)
      (c4 := r4-1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.one_mul, Int.zero_mul] at *; omega)).1
    rcases Q3.only n4 fr.hk (.inl (by unfold Uses; exact m)) with h|h
    · exact d14 h.symm
    · exact d04 h.symm
  -- lemma M
  have hLr : r2 < L2 := by
    apply Classical.byContradiction; intro c
    exact noDom R.hp fr.hj fr.hi fr.hk P3 Q0 (fun e => R.noCoin fr.hj fr.ha e.symm)
      (combUses fr (c0 := 0) (c1 := 0) (c2 := r2-L2) (c3 := l3) (c4 := 0) (by omega) (by omega)
        (by omega) hl3 (by omega) (by simp only [Int.sub_mul, Int.zero_mul] at *; omega)).1
  have hrl : l3 < r3 := by
    apply Classical.byContradiction; intro c
    exact noDom R.hq fr.hx fr.hk fr.hj Q1 Q0 (by omega)
      (combUses fr (c0 := 0) (c1 := 0) (c2 := r2) (c3 := l3-r3) (c4 := 0) (by omega) (by omega)
        hr2 (by omega) (by omega) (by simp only [Int.sub_mul, Int.zero_mul] at *; omega)).1
  -- P3 + Q1 − Q0 + n1
  have e5 : p + n1 = 1*n0 + 0*n1 + (L2-r2)*n2 + (r3-l3-1)*n3 + 0*n4 := by
    simp only [Int.sub_mul, Int.one_mul, Int.zero_mul] at *; omega
  have r3e : r3 = l3 + 1 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (by omega) (by omega) (by omega) (by omega) (by omega) e5).2.2.2.2.1
      (by omega)
    rcases P1.only n3 fr.hj (.inl u) with h|h
    · exact d03 h.symm
    · exact d23 h.symm
  have key : (L0-1)*n0 = (L2-r2-R2)*n2 := by
    have e6 : (r3-l3-1)*n3 = 0 := by rw [show r3-l3-1 = 0 by omega, Int.zero_mul]
    rw [e6] at e5
    simp only [Int.sub_mul, Int.one_mul, Int.zero_mul] at e5 p1 ⊢; omega
  have pos : 1 ≤ L2-r2-R2 := by
    apply Classical.byContradiction; intro c
    have a := Int.mul_le_mul_of_nonneg_right (show L2-r2-R2 ≤ 0 by omega) (Int.le_of_lt n2p)
    have b := Int.mul_le_mul_of_nonneg_right (show 1 ≤ L0-1 by omega) (Int.le_of_lt n0p)
    simp only [Int.zero_mul, Int.one_mul] at a b; omega
  have u := (combUses fr (V := p+n4) (c0 := R0-L0+1) (c1 := 0) (c2 := L2-r2-R2) (c3 := 0)
    (c4 := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul] at *; omega)).2.2.2.1
    pos
  rcases P4.only n2 fr.hi (.inl u) with h|h
  · exact d23 h
  · exact d02 h.symm

end
end P20.NS
