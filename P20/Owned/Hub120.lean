module

public import P20.Owned.HubCfg120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

section
variable {p q h x0 x1 x2 x3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 u0 u1 u2 u3 : Int}

/-- E119R-H, the three first comparisons: `b3 = 0` (and `b1 < c0`). -/
theorem HubCfg.three (C : S.HubCfg p q h x0 x1 x2 x3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
    d0 d1 d2 d3 u0 u1 u2 u3) (o0 : a0 ≤ a2) (o1 : a1 ≤ a3) : b3 = 0 ∧ b1 < c0 := by
  have fr := C.R.frame
  obtain ⟨dh0,dh1,dh2,dh3,d01,d02,d03,d12,d13,d23⟩ := distinct5 fr.nd
  have eA0 := C.eA0
  have eA1 := C.eA1
  have eA2 := C.eA2
  have eA3 := C.eA3
  have eB0 := C.eB0
  have ne := C.R.ne
  have r1 : d0 ≤ b0 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := q+x2) (c0 := a2-a0) (c1 := 0) (c2 := d0-b0) (c3 := c0)
      (c4 := b2) (by omega) (by omega) (by omega) C.hc0 C.hb2
      (by simp only [Int.sub_mul, Int.zero_mul]; omega)).2.2.2.1 (by omega)
    rcases C.B2.only x1 fr.hi (.inl u) with e|e
    · exact d01 e.symm
    · exact d13 e
  have c0p : 1 ≤ c0 := by
    apply Classical.byContradiction; intro c
    have : c0 = 0 := by have := C.hc0; omega
    subst this
    exact noDom C.R.hq fr.hx fr.hj fr.hi C.B0 C.A0 (by omega)
      (combUses fr (c0 := a0) (c1 := 0) (c2 := b0-d0) (c3 := 0) (c4 := 0) C.ha0 (by omega)
        (by omega) (by omega) (by omega) (by simp only [Int.sub_mul, Int.zero_mul] at *; omega)).1
  have bd : d0 < b0 := by
    apply Classical.byContradiction; intro c
    have : b0 = d0 := by omega
    subst this
    exact C.R.hq.1.1 (combUses fr (V := q) (c0 := a2-a0) (c1 := 0) (c2 := 0) (c3 := c0-1)
      (c4 := b2) (by omega) (by omega) (by omega) (by omega) C.hb2
      (by simp only [Int.sub_mul, Int.one_mul, Int.zero_mul]; omega)).1
  have r2 : b1 < c0 := by
    apply Classical.byContradiction; intro c
    exact C.R.hp.1.1 (combUses fr (V := p) (c0 := a0+a1) (c1 := 0) (c2 := b0-1-d0) (c3 := b1-c0)
      (c4 := 0) (by have := C.ha0; have := C.ha1; omega) (by omega) (by omega) (by omega)
      (by omega) (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).1
  refine ⟨?_, r2⟩
  apply Classical.byContradiction; intro c
  have u := (combUses fr (V := q+x3) (c0 := a3-a1) (c1 := b3-1) (c2 := d0+1) (c3 := c0-b1)
    (c4 := 0) (by omega) (by have := C.hb3; omega) (by have := C.hd0; omega) (by omega)
    (by omega) (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).2.2.2.1
    (by have := C.hd0; omega)
  rcases C.A3.only x1 fr.hi (.inl u) with e|e
  · exact dh1 e.symm
  · exact d01 e.symm

/-- E119R-H with `a0 ≤ a2`, `a1 ≤ a3`. -/
theorem HubCfg.final (C : S.HubCfg p q h x0 x1 x2 x3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
    d0 d1 d2 d3 u0 u1 u2 u3) (o0 : a0 ≤ a2) (o1 : a1 ≤ a3) : False := by
  have fr := C.R.frame
  obtain ⟨dh0,dh1,dh2,dh3,d01,d02,d03,d12,d13,d23⟩ := distinct5 fr.nd
  obtain ⟨b3z, bc⟩ := C.three o0 o1
  have eA0 := C.eA0
  have eA1 := C.eA1
  have eA2 := C.eA2
  have eA3 := C.eA3
  have eB0 := C.eB0
  have eB3 := C.eB3
  have eZ0 := C.eZ0
  have row : ∀ r y, S.P r → S.Atom y → S.mem (r + y) := fun r y hr hy => hr.1.2 y hy.1 hy.2.1
  subst b3z
  have b2p : 1 ≤ b2 := by
    apply Classical.byContradiction; intro c
    have : b2 = 0 := by have := C.hb2; omega
    subst this
    exact cmpRows C.R.hp C.R.hq fr.hj fr.ha fr.hk fr.hk fr.ha fr.hx C.A2 C.A3 fr.ha (c1 := a2)
      (c2 := a3) (by rw [eA2, Int.zero_mul, Int.add_zero]) (by rw [eA3, Int.zero_mul, Int.add_zero])
      (fun e => C.R.noCoin fr.hj fr.hk e)
  have noU : ¬ S.Uses (q+x3) x0 := by
    intro u
    obtain ⟨X, Y, hX, hY, e⟩ := usesWord (b := h) (row _ _ C.R.hq fr.hk) fr.hx
      (fun z hz w => (C.A3.only z hz (.inl w)).symm) u
    rcases (by omega : Y = 0 ∨ 1 ≤ Y) with Y0|Y1
    · subst Y0
      have C' := C.setA3 (a3' := 0) (b3' := X) (by omega) (by omega) (by simp at e ⊢; omega)
        (fun X' I' h1 h2 e' => absurd (C.cA3 X' I' h1 h2 e').2 (by omega))
      have := (C'.rot.rot.rot.three (by have := C.ha1; omega) o0).1
      omega
    · have := C.cA3 Y X Y1 hX (by omega); omega
  have sA3 : S.Single (q+x3) h := fun b hb u => by
    rcases C.A3.only b hb (.inl u) with e|e
    · exact e
    · exact (noU (e ▸ u)).elim
  have a0p : 1 ≤ a0 := by
    apply Classical.byContradiction; intro c
    have : a0 = 0 := by have := C.ha0; omega
    subst this
    by_cases uh : S.Uses (p+x0) h
    · obtain ⟨X, Y, hX, hY, e⟩ := usesWord (b := x1) (row _ _ C.R.hp fr.hx) fr.ha
        (fun z hz w => C.A0.only z hz (.inl w)) uh
      rcases (by omega : Y = 0 ∨ 1 ≤ Y) with Y0|Y1
      · subst Y0
        exact cmpRows C.R.hp C.R.hq fr.hx fr.ha fr.hi fr.hk fr.ha fr.hx C.A0 C.A3 fr.ha (c1 := X)
          (c2 := a3) (by rw [e, Int.zero_mul, Int.add_zero])
          (by rw [eA3, Int.zero_mul, Int.add_zero]) (fun e => C.R.noCoin fr.hx fr.hk e)
      · have := C.cA0 X Y hX Y1 e; omega
    · have s0 : S.Single (p+x0) x1 := fun b hb u => by
        rcases C.A0.only b hb (.inl u) with e|e
        · exact (uh (e ▸ u)).elim
        · exact e
      rcases C.R.cross fr.hx fr.hk fr.hi fr.ha d03 s0 sA3 with u|u
      · rcases C.A0.only x3 fr.hk (.inl u) with e|e
        · exact dh3 e.symm
        · exact d13 e.symm
      · exact noU u
  have a13 : a1 < a3 := by
    apply Classical.byContradiction; intro c
    exact noDom C.R.hq fr.hk fr.ha fr.hx C.A3 C.A1 (by omega)
      (combUses fr (c0 := a1-a3) (c1 := 0) (c2 := 0) (c3 := b1) (c4 := 0) (by omega) (by omega)
        (by omega) C.hb1 (by omega) (by simp only [Int.sub_mul, Int.zero_mul] at *; omega)).1
  have t1 : u2 ≤ b1 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+x3) (c0 := a3-a1-1) (c1 := u0) (c2 := 1) (c3 := u2-b1)
      (c4 := 0) (by omega) C.hu0 (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.one_mul, Int.zero_mul] at *; omega)).2.2.2.2.1 (by omega)
    rcases C.B3.only x2 fr.hj (.inl u) with e|e
    · exact d12 e.symm
    · exact d02 e.symm
  have t2 : c3 < b0 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+x2) (c0 := a2-a0) (c1 := d3+1) (c2 := c3-b0) (c3 := 0)
      (c4 := b2-1) (by omega) (by have := C.hd3; omega) (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul] at *; omega)).2.2.1
      (by have := C.hd3; omega)
    rcases C.A2.only x0 fr.hx (.inl u) with e|e
    · exact dh0 e.symm
    · exact d03 e
  have t3 : u0 < d3 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+x0) (c0 := a0-1) (c1 := u0-d3) (c2 := b0-c3) (c3 := u2)
      (c4 := 1) (by omega) (by omega) (by omega) C.hu2 (by omega)
      (by simp only [Int.sub_mul, Int.one_mul, Int.zero_mul] at *; omega)).2.2.2.2.2 (by omega)
    rcases C.A0.only x3 fr.hk (.inl u) with e|e
    · exact dh3 e.symm
    · exact d13 e.symm
  have u := (combUses fr (V := q+x3) (c0 := 1) (c1 := d3-u0-1) (c2 := c3+d0) (c3 := c0-u2)
    (c4 := 0) (by omega) (by omega) (by have := C.hc3; have := C.hd0; omega) (by omega) (by omega)
    (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul] at *; omega)).2.2.2.2.1
    (by omega)
  rcases C.A3.only x2 fr.hj (.inl u) with e|e
  · exact dh2 e.symm
  · exact d02 e.symm

end

/-- **E119R-H**: the hub shape (d=3) is impossible. -/
theorem Rig.shapeH {p q h x0 x1 x2 x3 : Int} (R : S.Rig p q h x0 x1 x2 x3)
    (A0 : S.Row p x0 h x1) (A1 : S.Row q x1 h x2) (A2 : S.Row p x2 h x3) (A3 : S.Row q x3 h x0)
    (B0 : S.Row q x0 x2 x1) (B1 : S.Row p x1 x3 x2) (B2 : S.Row q x2 x0 x3)
    (B3 : S.Row p x3 x1 x0) (Z0 : S.Row p h x0 x2) (Z1 : S.Row q h x1 x3) : False := by
  have row : ∀ r y, S.P r → S.Atom y → S.mem (r + y) := fun r y hr hy => hr.1.2 y hy.1 hy.2.1
  have fr := R.frame
  obtain ⟨a0,b0,ha0,hb0,eA0,cA0⟩ := rowWordCoh (row _ _ R.hp fr.hx) (fun z hz u => A0.only z hz (.inl u))
  obtain ⟨a1,b1,ha1,hb1,eA1,cA1⟩ := rowWordCoh (row _ _ R.hq fr.hi) (fun z hz u => A1.only z hz (.inl u))
  obtain ⟨a2,b2,ha2,hb2,eA2,cA2⟩ := rowWordCoh (row _ _ R.hp fr.hj) (fun z hz u => A2.only z hz (.inl u))
  obtain ⟨a3,b3,ha3,hb3,eA3,cA3⟩ := rowWordCoh (row _ _ R.hq fr.hk) (fun z hz u => A3.only z hz (.inl u))
  obtain ⟨c0,d0,hc0,hd0,eB0,cB0⟩ := rowWordCoh (row _ _ R.hq fr.hx) (fun z hz u => B0.only z hz (.inl u))
  obtain ⟨c1,d1,hc1,hd1,eB1,cB1⟩ := rowWordCoh (row _ _ R.hp fr.hi) (fun z hz u => B1.only z hz (.inl u))
  obtain ⟨c2,d2,hc2,hd2,eB2,cB2⟩ := rowWordCoh (row _ _ R.hq fr.hj) (fun z hz u => B2.only z hz (.inl u))
  obtain ⟨c3,d3,hc3,hd3,eB3,cB3⟩ := rowWordCoh (row _ _ R.hp fr.hk) (fun z hz u => B3.only z hz (.inl u))
  obtain ⟨u0,u2,hu0,hu2,eZ0,cZ0⟩ := rowWordCoh (row _ _ R.hp fr.ha) (fun z hz u => Z0.only z hz (.inl u))
  obtain ⟨u1,u3,hu1,hu3,eZ1,cZ1⟩ := rowWordCoh (row _ _ R.hq fr.ha) (fun z hz u => Z1.only z hz (.inl u))
  have C : S.HubCfg p q h x0 x1 x2 x3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 u0 u1 u2 u3 :=
    ⟨R, A0, A1, A2, A3, B0, B1, B2, B3, Z0, Z1, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hc0, hc1,
      hc2, hc3, hd0, hd1, hd2, hd3, hu0, hu1, hu2, hu3, eA0, eA1, eA2, eA3, eB0, eB1, eB2, eB3,
      eZ0, eZ1, cA0, cA1, cA2, cA3, cB0, cB1, cB2, cB3, cZ0, cZ1⟩
  rcases (by omega : a0 ≤ a2 ∨ a2 ≤ a0) with o0|o0 <;>
    rcases (by omega : a1 ≤ a3 ∨ a3 ≤ a1) with o1|o1
  · exact C.final o0 o1
  · exact C.rot.rot.rot.final o1 o0
  · exact C.rot.final o1 o0
  · exact C.rot.rot.final o0 o1

end
end P20.NS
