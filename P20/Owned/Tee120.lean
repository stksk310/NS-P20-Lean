module

public import P20.Owned.Rig120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

theorem Rig.rot {p q n0 n1 n2 n3 n4 : Int} (R : S.Rig p q n0 n1 n2 n3 n4) :
    S.Rig p q n1 n2 n3 n4 n0 :=
  ⟨R.asym, R.nc, R.hp, R.hq, R.pq, R.ne, S.frameRot R.frame, R.tour⟩

/-- Row coefficients of a complementary pair have opposite signs (p−q, q−p ∉ S). -/
theorem Rig.sign {p q n0 n1 n2 n3 n4 A B C D : Int} (R : S.Rig p q n0 n1 n2 n3 n4)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (e1 : p + n0 = A*n1 + B*n2) (e2 : q + n0 = C*n1 + D*n2) :
    (C < A ∧ B < D) ∨ (A < C ∧ D < B) := by
  have fr := R.frame
  have d := distinct5 fr.nd
  have n1p := fr.hx.2.1
  have n2p := fr.hi.2.1
  rcases (by omega : (C ≤ A ∧ D ≤ B) ∨ (A ≤ C ∧ B ≤ D) ∨ (C < A ∧ B < D) ∨ (A < C ∧ D < B))
    with h|h|h|h
  · exfalso
    apply S.excludes R.hq.1 R.hp.1 (fun e => R.ne e.symm)
    exact (combUses fr (c0 := 0) (c1 := A-C) (c2 := B-D) (c3 := 0) (c4 := 0) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.zero_mul]; omega)).1
  · exfalso
    apply S.excludes R.hp.1 R.hq.1 R.ne
    exact (combUses fr (c0 := 0) (c1 := C-A) (c2 := D-B) (c3 := 0) (c4 := 0) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.zero_mul]; omega)).1
  · exact .inl h
  · exact .inr h

/-- E119R-T, the two local inequalities at row 0 when `A0 > C0`. -/
theorem Rig.tLoc {p q n0 n1 n2 n3 n4 A0 B0 C0 D0 C1 D1 A4 B4 : Int}
    (R : S.Rig p q n0 n1 n2 n3 n4)
    (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0) (hC0 : 0 ≤ C0) (hD0 : 0 ≤ D0) (hC1 : 0 ≤ C1) (hD1 : 0 ≤ D1)
    (hA4 : 0 ≤ A4) (hB4 : 0 ≤ B4)
    (p0 : p + n0 = A0*n1 + B0*n2) (q0 : q + n0 = C0*n1 + D0*n2)
    (q1 : q + n1 = C1*n2 + D1*n3) (p4 : p + n4 = A4*n0 + B4*n1)
    (Q4 : S.Row q n4 n0 n1) (o : C0 < A0) (o' : B0 < D0) :
    C1 < D0 - B0 ∧ B4 < A0 - C0 := by
  have fr := R.frame
  have d := distinct5 fr.nd
  constructor
  · apply Classical.byContradiction; intro c
    have := (combUses fr (V := p + n1) (c0 := 0) (c1 := A0-C0) (c2 := C1-D0+B0) (c3 := D1)
      (c4 := 0) (by omega) (by omega) (by omega) hD1 (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.zero_mul]; omega)).2.2.1 (by omega)
    exact R.hp.1.1 (by unfold Uses at this; simpa using this)
  · apply Classical.byContradiction; intro c
    have := (combUses fr (V := q + n4) (c0 := A4) (c1 := B4-A0+C0) (c2 := D0-B0) (c3 := 0)
      (c4 := 0) hA4 (by omega) (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.zero_mul]; omega)).2.2.2.1 (by omega)
    rcases Q4.only n2 fr.hi (.inl this) with h|h
    · exact d.2.1 h.symm
    · exact d.2.2.2.2.1 h.symm

/-- E119R-T core: `(L)` at row 1, `(R)` at row 0 and lemma M. -/
theorem Rig.tCore {p q n0 n1 n2 n3 n4 A1 B1 A2 B2 C0 D0 C4 D4 : Int}
    (R : S.Rig p q n0 n1 n2 n3 n4)
    (hA1 : 0 ≤ A1) (hB1 : 0 ≤ B1) (hA2 : 0 ≤ A2) (hB2 : 0 ≤ B2) (hC0 : 0 ≤ C0) (hD0 : 0 ≤ D0)
    (hC4 : 0 ≤ C4) (hD4 : 0 ≤ D4)
    (p1 : p + n1 = A1*n2 + B1*n3) (p2 : p + n2 = A2*n3 + B2*n4)
    (q0 : q + n0 = C0*n1 + D0*n2) (q4 : q + n4 = C4*n0 + D4*n1)
    (P1 : S.Row p n1 n2 n3) (P4 : S.Row p n4 n0 n1) (Q0 : S.Row q n0 n1 n2)
    (u2 : B1 < A2) (v4 : C0 < D4) : False := by
  have fr := R.frame
  obtain ⟨_,d02,d03,_,d12,d13,_,d23,_,_⟩ := distinct5 fr.nd
  -- (L) at row 1
  have L1 : D0 ≤ A1 := by
    apply Classical.byContradiction; intro c
    have := (combUses fr (V := q + n0) (c0 := 0) (c1 := C0+1) (c2 := D0-A1-1) (c3 := A2-B1)
      (c4 := B2) (by omega) (by omega) (by omega) (by omega) hB2
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).2.2.2.2.1
      (by omega)
    rcases Q0.only n3 fr.hj (.inl this) with h|h
    · exact d13 h.symm
    · exact d23 h.symm
  -- (R) at row 0
  have c := combUses fr (V := p + n4) (c0 := C4+1) (c1 := D4-C0-1) (c2 := A1-D0) (c3 := B1)
      (c4 := 0) (by omega) (by omega) (by omega) hB1 (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
  have e1 : A1 = D0 := by
    apply Classical.byContradiction; intro h
    rcases P4.only n2 fr.hi (.inl (c.2.2.2.1 (by omega))) with h|h
    · exact d02 h.symm
    · exact d12 h.symm
  have e2 : B1 = 0 := by
    apply Classical.byContradiction; intro h
    rcases P4.only n3 fr.hj (.inl (c.2.2.2.2.1 (by omega))) with h|h
    · exact d03 h.symm
    · exact d13 h.symm
  -- lemma M: q + n0 dominates p + n1
  apply noDom R.hp fr.hx fr.hi fr.hj P1 Q0 (fun e => R.noCoin fr.hx fr.ha e.symm)
  exact (combUses fr (c0 := 0) (c1 := C0) (c2 := 0) (c3 := 0) (c4 := 0) (by omega) hC0
    (by omega) (by omega) (by omega)
    (by subst e1 e2; simp only [Int.zero_mul]; omega)).1

/-- **E119R-T**: the cyclic tournament shape (d=0) is impossible. -/
theorem Rig.shapeT {p q n0 n1 n2 n3 n4 : Int} (R : S.Rig p q n0 n1 n2 n3 n4)
    (P0 : S.Row p n0 n1 n2) (P1 : S.Row p n1 n2 n3) (P2 : S.Row p n2 n3 n4)
    (P3 : S.Row p n3 n4 n0) (P4 : S.Row p n4 n0 n1)
    (Q0 : S.Row q n0 n1 n2) (Q1 : S.Row q n1 n2 n3) (Q2 : S.Row q n2 n3 n4)
    (Q3 : S.Row q n3 n4 n0) (Q4 : S.Row q n4 n0 n1) : False := by
  have R0 := R
  have R1 := R0.rot
  have R2 := R1.rot
  have R3 := R2.rot
  have R4 := R3.rot
  have row : ∀ r y, S.P r → S.Atom y → S.mem (r + y) := fun r y hr hy => hr.1.2 y hy.1 hy.2.1
  obtain ⟨A0,B0,hA0,hB0,p0⟩ := S.rowWord R0.frame (row _ _ R.hp R0.frame.ha) (fun z hz u => P0.only z hz (.inl u))
  obtain ⟨C0,D0,hC0,hD0,q0⟩ := S.rowWord R0.frame (row _ _ R.hq R0.frame.ha) (fun z hz u => Q0.only z hz (.inl u))
  obtain ⟨A1,B1,hA1,hB1,p1⟩ := S.rowWord R1.frame (row _ _ R.hp R1.frame.ha) (fun z hz u => P1.only z hz (.inl u))
  obtain ⟨C1,D1,hC1,hD1,q1⟩ := S.rowWord R1.frame (row _ _ R.hq R1.frame.ha) (fun z hz u => Q1.only z hz (.inl u))
  obtain ⟨A2,B2,hA2,hB2,p2⟩ := S.rowWord R2.frame (row _ _ R.hp R2.frame.ha) (fun z hz u => P2.only z hz (.inl u))
  obtain ⟨C2,D2,hC2,hD2,q2⟩ := S.rowWord R2.frame (row _ _ R.hq R2.frame.ha) (fun z hz u => Q2.only z hz (.inl u))
  obtain ⟨A3,B3,hA3,hB3,p3⟩ := S.rowWord R3.frame (row _ _ R.hp R3.frame.ha) (fun z hz u => P3.only z hz (.inl u))
  obtain ⟨C3,D3,hC3,hD3,q3⟩ := S.rowWord R3.frame (row _ _ R.hq R3.frame.ha) (fun z hz u => Q3.only z hz (.inl u))
  obtain ⟨A4,B4,hA4,hB4,p4⟩ := S.rowWord R4.frame (row _ _ R.hp R4.frame.ha) (fun z hz u => P4.only z hz (.inl u))
  obtain ⟨C4,D4,hC4,hD4,q4⟩ := S.rowWord R4.frame (row _ _ R.hq R4.frame.ha) (fun z hz u => Q4.only z hz (.inl u))
  have s0 := R0.sign hA0 hB0 hC0 hD0 p0 q0
  have s1 := R1.sign hA1 hB1 hC1 hD1 p1 q1
  have s2 := R2.sign hA2 hB2 hC2 hD2 p2 q2
  have s3 := R3.sign hA3 hB3 hC3 hD3 p3 q3
  have s4 := R4.sign hA4 hB4 hC4 hD4 p4 q4
  have lA0 := fun (o : C0 < A0) (o' : B0 < D0) => R0.tLoc hA0 hB0 hC0 hD0 hC1 hD1 hA4 hB4 p0 q0 q1 p4 Q4 o o'
  have lC0 := fun (o : A0 < C0) (o' : D0 < B0) => R0.swap.tLoc hC0 hD0 hA0 hB0 hA1 hB1 hC4 hD4 q0 p0 p1 q4 P4 o o'
  have lA1 := fun (o : C1 < A1) (o' : B1 < D1) => R1.tLoc hA1 hB1 hC1 hD1 hC2 hD2 hA0 hB0 p1 q1 q2 p0 Q0 o o'
  have lC1 := fun (o : A1 < C1) (o' : D1 < B1) => R1.swap.tLoc hC1 hD1 hA1 hB1 hA2 hB2 hC0 hD0 q1 p1 p2 q0 P0 o o'
  have lA2 := fun (o : C2 < A2) (o' : B2 < D2) => R2.tLoc hA2 hB2 hC2 hD2 hC3 hD3 hA1 hB1 p2 q2 q3 p1 Q1 o o'
  have lC2 := fun (o : A2 < C2) (o' : D2 < B2) => R2.swap.tLoc hC2 hD2 hA2 hB2 hA3 hB3 hC1 hD1 q2 p2 p3 q1 P1 o o'
  have lA3 := fun (o : C3 < A3) (o' : B3 < D3) => R3.tLoc hA3 hB3 hC3 hD3 hC4 hD4 hA2 hB2 p3 q3 q4 p2 Q2 o o'
  have lC3 := fun (o : A3 < C3) (o' : D3 < B3) => R3.swap.tLoc hC3 hD3 hA3 hB3 hA4 hB4 hC2 hD2 q3 p3 p4 q2 P2 o o'
  have lA4 := fun (o : C4 < A4) (o' : B4 < D4) => R4.tLoc hA4 hB4 hC4 hD4 hC0 hD0 hA3 hB3 p4 q4 q0 p3 Q3 o o'
  have lC4 := fun (o : A4 < C4) (o' : D4 < B4) => R4.swap.tLoc hC4 hD4 hA4 hB4 hA0 hB0 hC3 hD3 q4 p4 p0 q3 P3 o o'
  rcases s0 with ⟨a0,b0⟩|⟨a0,b0⟩ <;> rcases s1 with ⟨a1,b1⟩|⟨a1,b1⟩ <;> rcases s2 with ⟨a2,b2⟩|⟨a2,b2⟩ <;> rcases s3 with ⟨a3,b3⟩|⟨a3,b3⟩ <;> rcases s4 with ⟨a4,b4⟩|⟨a4,b4⟩
  · exact R.tCore hA1 hB1 hA2 hB2 hC0 hD0 hC4 hD4 p1 p2 q0 q4 P1 P4 Q0 (by have := lA2 a2 b2; omega) (by have := lA4 a4 b4; omega)
  · have := lA0 a0 b0; have := lA1 a1 b1; have := lA2 a2 b2; have := lA3 a3 b3; have := lC4 a4 b4; omega
  · have := lA0 a0 b0; have := lA1 a1 b1; have := lA2 a2 b2; have := lC3 a3 b3; have := lA4 a4 b4; omega
  · have := lA0 a0 b0; have := lA1 a1 b1; have := lA2 a2 b2; have := lC3 a3 b3; have := lC4 a4 b4; omega
  · have := lA0 a0 b0; have := lA1 a1 b1; have := lC2 a2 b2; have := lA3 a3 b3; have := lA4 a4 b4; omega
  · have := lA0 a0 b0; have := lA1 a1 b1; have := lC2 a2 b2; have := lA3 a3 b3; have := lC4 a4 b4; omega
  · have := lA0 a0 b0; have := lA1 a1 b1; have := lC2 a2 b2; have := lC3 a3 b3; have := lA4 a4 b4; omega
  · have := lA0 a0 b0; have := lA1 a1 b1; have := lC2 a2 b2; have := lC3 a3 b3; have := lC4 a4 b4; omega
  · have := lA0 a0 b0; have := lC1 a1 b1; have := lA2 a2 b2; have := lA3 a3 b3; have := lA4 a4 b4; omega
  · have := lA0 a0 b0; have := lC1 a1 b1; have := lA2 a2 b2; have := lA3 a3 b3; have := lC4 a4 b4; omega
  · have := lA0 a0 b0; have := lC1 a1 b1; have := lA2 a2 b2; have := lC3 a3 b3; have := lA4 a4 b4; omega
  · have := lA0 a0 b0; have := lC1 a1 b1; have := lA2 a2 b2; have := lC3 a3 b3; have := lC4 a4 b4; omega
  · have := lA0 a0 b0; have := lC1 a1 b1; have := lC2 a2 b2; have := lA3 a3 b3; have := lA4 a4 b4; omega
  · have := lA0 a0 b0; have := lC1 a1 b1; have := lC2 a2 b2; have := lA3 a3 b3; have := lC4 a4 b4; omega
  · have := lA0 a0 b0; have := lC1 a1 b1; have := lC2 a2 b2; have := lC3 a3 b3; have := lA4 a4 b4; omega
  · have := lA0 a0 b0; have := lC1 a1 b1; have := lC2 a2 b2; have := lC3 a3 b3; have := lC4 a4 b4; omega
  · have := lC0 a0 b0; have := lA1 a1 b1; have := lA2 a2 b2; have := lA3 a3 b3; have := lA4 a4 b4; omega
  · have := lC0 a0 b0; have := lA1 a1 b1; have := lA2 a2 b2; have := lA3 a3 b3; have := lC4 a4 b4; omega
  · have := lC0 a0 b0; have := lA1 a1 b1; have := lA2 a2 b2; have := lC3 a3 b3; have := lA4 a4 b4; omega
  · have := lC0 a0 b0; have := lA1 a1 b1; have := lA2 a2 b2; have := lC3 a3 b3; have := lC4 a4 b4; omega
  · have := lC0 a0 b0; have := lA1 a1 b1; have := lC2 a2 b2; have := lA3 a3 b3; have := lA4 a4 b4; omega
  · have := lC0 a0 b0; have := lA1 a1 b1; have := lC2 a2 b2; have := lA3 a3 b3; have := lC4 a4 b4; omega
  · have := lC0 a0 b0; have := lA1 a1 b1; have := lC2 a2 b2; have := lC3 a3 b3; have := lA4 a4 b4; omega
  · have := lC0 a0 b0; have := lA1 a1 b1; have := lC2 a2 b2; have := lC3 a3 b3; have := lC4 a4 b4; omega
  · have := lC0 a0 b0; have := lC1 a1 b1; have := lA2 a2 b2; have := lA3 a3 b3; have := lA4 a4 b4; omega
  · have := lC0 a0 b0; have := lC1 a1 b1; have := lA2 a2 b2; have := lA3 a3 b3; have := lC4 a4 b4; omega
  · have := lC0 a0 b0; have := lC1 a1 b1; have := lA2 a2 b2; have := lC3 a3 b3; have := lA4 a4 b4; omega
  · have := lC0 a0 b0; have := lC1 a1 b1; have := lA2 a2 b2; have := lC3 a3 b3; have := lC4 a4 b4; omega
  · have := lC0 a0 b0; have := lC1 a1 b1; have := lC2 a2 b2; have := lA3 a3 b3; have := lA4 a4 b4; omega
  · have := lC0 a0 b0; have := lC1 a1 b1; have := lC2 a2 b2; have := lA3 a3 b3; have := lC4 a4 b4; omega
  · have := lC0 a0 b0; have := lC1 a1 b1; have := lC2 a2 b2; have := lC3 a3 b3; have := lA4 a4 b4; omega
  · exact R.swap.tCore hC1 hD1 hC2 hD2 hA0 hB0 hA4 hB4 q1 q2 p0 p4 Q1 Q4 P0 (by have := lC2 a2 b2; omega) (by have := lC4 a4 b4; omega)

end
end P20.NS
