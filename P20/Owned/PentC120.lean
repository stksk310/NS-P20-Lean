module

public import P20.Owned.PentCfg120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

section
variable {p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4
  qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4 : Int}

theorem PentCfg.turnU (C : S.PentCfg p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4
    qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4) (h : qa1 = 0) (hL : pa1 ≤ pb4) (hR : pb1 ≤ pa3) :
    False :=
  C.R.pentTurn C.hpa1 C.hpb1 C.hpa3 C.hpb3 C.hpa4 C.hpb4 C.hqa0 C.hqb0 h C.hqb1 C.hqa2 C.hqb2
    C.ep1 C.ep3 C.ep4 C.cp4 C.eq0 C.eq1 C.cq1 C.eq2 C.cq2 C.P1 C.P3 C.P4 C.Q0 C.Q1 C.Q2 C.Q3 hL hR

/-- E119R-C §1: the orientation cannot turn at atoms `0,2` (both reflections). -/
theorem PentCfg.pentTurn2 (C : S.PentCfg p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4
    qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4) (hL : pa1 ≤ pb4) (hR : pb1 ≤ pa3) : False := by
  have fr := C.R.frame
  obtain ⟨d01,d02,d03,d04,d12,d13,d14,d23,d24,d34⟩ := distinct5 fr.nd
  have ep1 := C.ep1
  have ep3 := C.ep3
  have ep4 := C.ep4
  have eq1 := C.eq1
  have pq := C.R.pq
  have L3z : pa4 = 0 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+n4) (c0 := pb4-pa1) (c1 := 1) (c2 := pa3-pb1) (c3 := pa4-1)
      (c4 := pb3) (by omega) (by omega) (by omega) (by have := C.hpa4; omega) C.hpb3
      (by simp only [Int.sub_mul, Int.one_mul]; omega)).2.2.1 (by omega)
    rcases C.P4.only n1 fr.hx (.inl u) with h|h
    · exact d13 h
    · exact d01 h.symm
  have R4z : pb3 = 0 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+n3) (c0 := pb4-pa1) (c1 := 1) (c2 := pa3-pb1) (c3 := pa4)
      (c4 := pb3-1) (by omega) (by omega) (by omega) C.hpa4 (by have := C.hpb3; omega)
      (by simp only [Int.sub_mul, Int.one_mul]; omega)).2.2.1 (by omega)
    rcases C.P3.only n1 fr.hx (.inl u) with h|h
    · exact d12 h
    · exact d14 h
  have hqa1 := C.hqa1
  have hqb1 := C.hqb1
  rcases (by omega : qa1 = 0 ∨ qb1 = 0 ∨ (1 ≤ qa1 ∧ 1 ≤ qb1)) with h|h|h
  · exact C.turnU h hL hR
  · exact C.refl.turnU h hR hL
  · subst L3z R4z
    apply S.gap
    exact (combUses fr (V := S.F) (c0 := pb4-pa1) (c1 := 0) (c2 := pa3-pb1) (c3 := qb1-1)
      (c4 := qa1-1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.one_mul, Int.zero_mul] at *; omega)).1

/-- E119R-C §2, first comparison (at atom 3). -/
theorem PentCfg.pentA (C : S.PentCfg p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4
    qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4) (o1 : pa2 < pb0) (o2 : qa4 < qb0) (h : pb2 ≤ qb1) :
    False := by
  have fr := C.R.frame
  obtain ⟨d01,d02,d03,d04,d12,d13,d14,d23,d24,d34⟩ := distinct5 fr.nd
  have ep0 := C.ep0
  have ep2 := C.ep2
  have eq0 := C.eq0
  have eq1 := C.eq1
  have eq4 := C.eq4
  have hpa0 := C.hpa0
  have hqa1 := C.hqa1
  have c := combUses fr (V := q+n0) (c0 := 0) (c1 := pb0-pa2-1) (c2 := 1) (c3 := qb1-pb2)
    (c4 := pa0+qa1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
  have e1 : pb0 = pa2 + 1 := by
    apply Classical.byContradiction; intro h'
    rcases C.Q0.only n1 fr.hx (.inl (c.2.2.1 (by omega))) with h|h
    · exact d13 h
    · exact d12 h
  have e2 : pa0 = 0 ∧ qa1 = 0 := by
    apply Classical.byContradiction; intro h'
    rcases C.Q0.only n4 fr.hk (.inl (c.2.2.2.2.2 (by omega))) with h|h
    · exact d34 h.symm
    · exact d24 h.symm
  obtain ⟨z1, z2⟩ := e2
  subst z1 z2 e1
  have l2 : 1 ≤ qa4 := by
    apply Classical.byContradiction; intro c'
    have : qa4 = 0 := by have := C.hqa4; omega
    subst this
    exact cmpRows C.R.hq C.R.hp fr.hk fr.hi fr.hx fr.ha fr.hk fr.hx C.Q4 C.P0 fr.hx (c1 := qb4)
      (c2 := pa2+1) (by rw [eq4, Int.zero_mul, Int.zero_add])
      (by rw [ep0, Int.zero_mul, Int.zero_add]) (fun e => C.R.noCoin fr.ha fr.hk e.symm)
  have u := (combUses fr (V := q+n1) (c0 := 0) (c1 := 0) (c2 := qb0-1) (c3 := pb2+qa0) (c4 := 0)
    (by omega) (by omega) (by omega) (by have := C.hpb2; have := C.hqa0; omega) (by omega)
    (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul] at *; omega)).2.2.2.1
    (by omega)
  rcases C.Q1.only n2 fr.hi (.inl u) with h|h
  · exact d24 h
  · exact d23 h

/-- E119R-C §2 with both layers oriented to the right. -/
theorem PentCfg.pentSide (C : S.PentCfg p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4
    qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4)
    (o0 : pa1 < pb4) (o1 : pa2 < pb0) (o2 : pa3 < pb1) (o3 : pa4 < pb2) (o4 : pa0 < pb3)
    (r0 : qa2 < qb3) (r1 : qa3 < qb4) (r2 : qa4 < qb0) (r3 : qa0 < qb1) (r4 : qa1 < qb2) :
    False := by
  have fr := C.R.frame
  obtain ⟨d01,d02,d03,d04,d12,d13,d14,d23,d24,d34⟩ := distinct5 fr.nd
  have a3 : qb1 < pb2 := by
    apply Classical.byContradiction; intro h; exact C.pentA o1 r2 (by omega)
  have a2 : qb0 < pb1 := by
    apply Classical.byContradiction; intro h; exact C.rot.rot.rot.rot.pentA o0 r1 (by omega)
  have a0 : qb3 < pb4 := by
    apply Classical.byContradiction; intro h; exact C.rot.rot.pentA o3 r4 (by omega)
  have ep1 := C.ep1
  have ep2 := C.ep2
  have ep4 := C.ep4
  have eq0 := C.eq0
  have eq1 := C.eq1
  have eq3 := C.eq3
  have eq4 := C.eq4
  have l1 : 1 ≤ qa3 := by
    apply Classical.byContradiction; intro c
    have : qa3 = 0 := by have := C.hqa3; omega
    subst this
    exact noDom C.R.hq fr.hj fr.hx fr.ha C.Q3 C.P4 (fun e => C.R.noCoin fr.hk fr.hj e)
      (combUses fr (c0 := pb4-qb3) (c1 := 0) (c2 := 0) (c3 := pa4) (c4 := 0) (by omega)
        (by omega) (by omega) C.hpa4 (by omega)
        (by simp only [Int.sub_mul, Int.zero_mul] at *; omega)).1
  have l4 : 1 ≤ qa1 := by
    apply Classical.byContradiction; intro c
    have : qa1 = 0 := by have := C.hqa1; omega
    subst this
    exact noDom C.R.hq fr.hx fr.hk fr.hj C.Q1 C.P2 (fun e => C.R.noCoin fr.hi fr.hx e)
      (combUses fr (c0 := 0) (c1 := pa2) (c2 := 0) (c3 := pb2-qb1) (c4 := 0) (by omega)
        C.hpa2 (by omega) (by omega) (by omega)
        (by simp only [Int.sub_mul, Int.zero_mul] at *; omega)).1
  have pq := C.R.pq
  apply S.gap
  exact (combUses fr (V := S.F) (c0 := pa1+1) (c1 := qb4-2) (c2 := pb1+qa4-qb0) (c3 := qb1-qa0)
    (c4 := qa1-1) (by have := C.hpa1; omega) (by omega) (by have := C.hqa4; omega) (by omega)
    (by omega) (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at *; omega)).1

end

/-- **E119R-C**: the bidirectional pentagon shape (d=5) is impossible. -/
theorem Rig.shapeC {p q n0 n1 n2 n3 n4 : Int} (R : S.Rig p q n0 n1 n2 n3 n4)
    (P0 : S.Row p n0 n4 n1)
    (P1 : S.Row p n1 n0 n2)
    (P2 : S.Row p n2 n1 n3)
    (P3 : S.Row p n3 n2 n4)
    (P4 : S.Row p n4 n3 n0)
    (Q0 : S.Row q n0 n3 n2)
    (Q1 : S.Row q n1 n4 n3)
    (Q2 : S.Row q n2 n0 n4)
    (Q3 : S.Row q n3 n1 n0)
    (Q4 : S.Row q n4 n2 n1) : False := by
  have row : ∀ r y, S.P r → S.Atom y → S.mem (r + y) := fun r y hr hy => hr.1.2 y hy.1 hy.2.1
  obtain ⟨pa0,pb0,hpa0,hpb0,ep0,cp0⟩ := rowWordCoh (row _ _ R.hp R.frame.ha) (fun z hz u => P0.only z hz (.inl u))
  obtain ⟨pa1,pb1,hpa1,hpb1,ep1,cp1⟩ := rowWordCoh (row _ _ R.hp R.frame.hx) (fun z hz u => P1.only z hz (.inl u))
  obtain ⟨pa2,pb2,hpa2,hpb2,ep2,cp2⟩ := rowWordCoh (row _ _ R.hp R.frame.hi) (fun z hz u => P2.only z hz (.inl u))
  obtain ⟨pa3,pb3,hpa3,hpb3,ep3,cp3⟩ := rowWordCoh (row _ _ R.hp R.frame.hj) (fun z hz u => P3.only z hz (.inl u))
  obtain ⟨pa4,pb4,hpa4,hpb4,ep4,cp4⟩ := rowWordCoh (row _ _ R.hp R.frame.hk) (fun z hz u => P4.only z hz (.inl u))
  obtain ⟨qa0,qb0,hqa0,hqb0,eq0,cq0⟩ := rowWordCoh (row _ _ R.hq R.frame.ha) (fun z hz u => Q0.only z hz (.inl u))
  obtain ⟨qa1,qb1,hqa1,hqb1,eq1,cq1⟩ := rowWordCoh (row _ _ R.hq R.frame.hx) (fun z hz u => Q1.only z hz (.inl u))
  obtain ⟨qa2,qb2,hqa2,hqb2,eq2,cq2⟩ := rowWordCoh (row _ _ R.hq R.frame.hi) (fun z hz u => Q2.only z hz (.inl u))
  obtain ⟨qa3,qb3,hqa3,hqb3,eq3,cq3⟩ := rowWordCoh (row _ _ R.hq R.frame.hj) (fun z hz u => Q3.only z hz (.inl u))
  obtain ⟨qa4,qb4,hqa4,hqb4,eq4,cq4⟩ := rowWordCoh (row _ _ R.hq R.frame.hk) (fun z hz u => Q4.only z hz (.inl u))
  have C : S.PentCfg p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4 qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4 :=
    ⟨R, P0, P1, P2, P3, P4, Q0, Q1, Q2, Q3, Q4, hpa0, hpb0, hpa1, hpb1, hpa2, hpb2, hpa3, hpb3, hpa4, hpb4, hqa0, hqb0, hqa1, hqb1, hqa2, hqb2, hqa3, hqb3, hqa4, hqb4, ep0, ep1, ep2, ep3, ep4, eq0, eq1, eq2, eq3, eq4, cp0, cp1, cp2, cp3, cp4, cq0, cq1, cq2, cq3, cq4⟩
  have t0 : ¬(pa1 ≤ pb4 ∧ pb1 ≤ pa3) := fun h => C.pentTurn2 h.1 h.2
  have t1 : ¬(pa2 ≤ pb0 ∧ pb2 ≤ pa4) := fun h => C.rot.pentTurn2 h.1 h.2
  have t2 : ¬(pa3 ≤ pb1 ∧ pb3 ≤ pa0) := fun h => C.rot.rot.pentTurn2 h.1 h.2
  have t3 : ¬(pa4 ≤ pb2 ∧ pb4 ≤ pa1) := fun h => C.rot.rot.rot.pentTurn2 h.1 h.2
  have t4 : ¬(pa0 ≤ pb3 ∧ pb0 ≤ pa2) := fun h => C.rot.rot.rot.rot.pentTurn2 h.1 h.2
  have t5 : ¬(qb3 ≤ qa2 ∧ qa3 ≤ qb4) := fun h => C.step.pentTurn2 h.1 h.2
  have t6 : ¬(qb1 ≤ qa0 ∧ qa1 ≤ qb2) := fun h => C.step.rot.pentTurn2 h.1 h.2
  have t7 : ¬(qb4 ≤ qa3 ∧ qa4 ≤ qb0) := fun h => C.step.rot.rot.pentTurn2 h.1 h.2
  have t8 : ¬(qb2 ≤ qa1 ∧ qa2 ≤ qb3) := fun h => C.step.rot.rot.rot.pentTurn2 h.1 h.2
  have t9 : ¬(qb0 ≤ qa4 ∧ qa0 ≤ qb1) := fun h => C.step.rot.rot.rot.rot.pentTurn2 h.1 h.2
  have po : (pa1 < pb4 ∧ pa2 < pb0 ∧ pa3 < pb1 ∧ pa4 < pb2 ∧ pa0 < pb3) ∨ (pb4 < pa1 ∧ pb0 < pa2 ∧ pb1 < pa3 ∧ pb2 < pa4 ∧ pb3 < pa0) := by omega
  have qo : (qa2 < qb3 ∧ qa3 < qb4 ∧ qa4 < qb0 ∧ qa0 < qb1 ∧ qa1 < qb2) ∨ (qb3 < qa2 ∧ qb4 < qa3 ∧ qb0 < qa4 ∧ qb1 < qa0 ∧ qb2 < qa1) := by omega
  rcases po with po|po <;> rcases qo with qo|qo
  · exact C.pentSide (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact C.step.pentSide (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact C.refl.step.pentSide (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact C.refl.pentSide (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end
end P20.NS
