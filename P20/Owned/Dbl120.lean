module

public import P20.Owned.DCfg120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

section
variable {p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1 g0 g1 k0 k1 : Int}

/-- E119R-D (1). -/
theorem DCfg.one (C : S.DCfg p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1
    g0 g1 k0 k1) (o : s0 < r0) (o' : r1 < s1) : f1 < r0 - s0 ∧ c0 < s1 - r1 := by
  have fr := C.R.frame
  obtain ⟨d01,d02,d03,d04,d12,d13,d14,d23,d24,d34⟩ := distinct5 fr.nd
  have eRr := C.eRr
  have eTt := C.eTt
  have eC1 := C.eC1
  have eB0 := C.eB0
  constructor
  · apply Classical.byContradiction; intro c
    have u := (combUses fr (V := q+Y1) (c0 := 0) (c1 := e1) (c2 := 0) (c3 := f1-r0+s0)
      (c4 := s1-r1) (by omega) C.he1 (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.zero_mul]; omega)).2.2.2.2.2 (by omega)
    exact C.R.hq.1.1 (by unfold Uses at u; simpa using u)
  · apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+X0) (c0 := 0) (c1 := 0) (c2 := d0) (c3 := r0-s0)
      (c4 := c0-s1+r1) (by omega) (by omega) C.hd0 (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.zero_mul]; omega)).2.2.2.2.1 (by omega)
    rcases C.A0.only Y0 fr.hj (.inl u) with e|e
    · exact d13 e.symm
    · exact d23 e.symm

/-- E119R-D §1: `d0 ≥ b0, b1, d1`. -/
theorem DCfg.dmax (C : S.DCfg p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1
    g0 g1 k0 k1) (o : s0 < r0) (o' : r1 < s1) : b0 ≤ d0 ∧ b1 ≤ d0 ∧ d1 ≤ d0 := by
  have fr := C.R.frame
  obtain ⟨d01,d02,d03,d04,d12,d13,d14,d23,d24,d34⟩ := distinct5 fr.nd
  obtain ⟨_, e2⟩ := C.one o o'
  have hr1 := C.hr1
  have eTt := C.eTt
  have eA0 := C.eA0
  have eA1 := C.eA1
  have eB0 := C.eB0
  have eB1 := C.eB1
  refine ⟨?_, ?_, ?_⟩
  · apply Classical.byContradiction; intro c
    exact C.R.hp.1.1 (combUses fr (V := p) (c0 := 0) (c1 := a0) (c2 := b0-1-d0) (c3 := s0)
      (c4 := s1-c0) (by omega) C.ha0 (by omega) C.hs0 (by omega)
      (by simp only [Int.sub_mul, Int.one_mul, Int.zero_mul]; omega)).1
  · apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+X1) (c0 := a1+1) (c1 := 0) (c2 := b1-1-d0) (c3 := s0)
      (c4 := s1-c0) (by have := C.ha1; omega) (by omega) (by omega) C.hs0 (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).2.2.2.2.2
      (by omega)
    rcases C.A1.only Y1 fr.hk (.inl u) with e|e
    · exact d04 e.symm
    · exact d24 e.symm
  · apply Classical.byContradiction; intro c
    have u := (combUses fr (V := q+X1) (c0 := 1) (c1 := 0) (c2 := d1-1-d0) (c3 := s0+c1)
      (c4 := s1-c0) (by omega) (by omega) (by omega) (by have := C.hs0; have := C.hc1; omega)
      (by omega) (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).2.1
      (by omega)
    rcases C.B1.only X0 fr.ha (.inl u) with e|e
    · exact d02 e
    · exact d03 e

/-- E119R-D §2: `b0 = 0`. -/
theorem DCfg.bz0 (C : S.DCfg p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1
    g0 g1 k0 k1) (o : s0 < r0) (o' : r1 < s1) : b0 = 0 := by
  have fr := C.R.frame
  obtain ⟨d01,d02,d03,d04,d12,d13,d14,d23,d24,d34⟩ := distinct5 fr.nd
  obtain ⟨e1', _⟩ := C.one o o'
  have hs0 := C.hs0
  obtain ⟨D0, _, _⟩ := C.dmax o o'
  have eRr := C.eRr
  have eA0 := C.eA0
  have eB0 := C.eB0
  have eC1 := C.eC1
  apply Classical.byContradiction; intro bp
  have ea : a0 < e1 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+X0) (c0 := 0) (c1 := a0-e1) (c2 := b0-1) (c3 := r0-f1)
      (c4 := r1+1) (by omega) (by omega) (by have := C.hb0; omega) (by omega)
      (by have := C.hr1; omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).2.2.2.2.2
      (by have := C.hr1; omega)
    rcases C.A0.only Y1 fr.hk (.inl u) with e|e
    · exact d14 e.symm
    · exact d24 e.symm
  have c0z : c0 = 0 := by
    apply Classical.byContradiction; intro c
    exact C.R.hq.1.1 (combUses fr (V := q) (c0 := 0) (c1 := e1-a0) (c2 := d0-b0) (c3 := f1)
      (c4 := c0-1) (by omega) (by omega) (by omega) C.hf1 (by have := C.hc0; omega)
      (by simp only [Int.sub_mul, Int.one_mul, Int.zero_mul]; omega)).1
  subst c0z
  have db : b0 < d0 := by
    apply Classical.byContradiction; intro c
    exact noDom C.R.hq fr.ha fr.hi fr.hk C.B0 C.A0 (by have := C.R.ne; omega)
      (combUses fr (c0 := 0) (c1 := a0) (c2 := b0-d0) (c3 := 0) (c4 := 0) (by omega) C.ha0
        (by omega) (by omega) (by omega) (by simp only [Int.sub_mul, Int.zero_mul] at *; omega)).1
  have u := (combUses fr (V := q+Y1) (c0 := 0) (c1 := e1-a0) (c2 := d0-b0) (c3 := f1) (c4 := 0)
    (by omega) (by omega) (by omega) C.hf1 (by omega)
    (by simp only [Int.sub_mul, Int.one_mul, Int.zero_mul] at *; omega)).2.2.2.1 (by omega)
  rcases C.G1.only h fr.hi (.inl u) with e|e
  · exact d02 e.symm
  · exact d12 e.symm

/-- E119R-D §2: `b1 = 0`. -/
theorem DCfg.bz1 (C : S.DCfg p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1
    g0 g1 k0 k1) (o : s0 < r0) (o' : r1 < s1) : b1 = 0 := by
  have fr := C.R.frame
  obtain ⟨d01,d02,d03,d04,d12,d13,d14,d23,d24,d34⟩ := distinct5 fr.nd
  obtain ⟨_, D1, D2⟩ := C.dmax o o'
  have hb1 := C.hb1
  have hc1 := C.hc1
  have hd0 := C.hd0
  have hd1 := C.hd1
  have he0 := C.he0
  have hr0 := C.hr0
  have eRr := C.eRr
  have eA0 := C.eA0
  have eA1 := C.eA1
  have eB0 := C.eB0
  have eB1 := C.eB1
  have eC0 := C.eC0
  apply Classical.byContradiction; intro bp
  have a1p : 1 ≤ a1 := by
    apply Classical.byContradiction; intro c
    have : a1 = 0 := by have := C.ha1; omega
    subst this
    exact noDom C.R.hp fr.hx fr.ha fr.hi C.A1 C.B0 (fun e => C.R.noCoin fr.hx fr.ha e.symm)
      (combUses fr (c0 := 0) (c1 := 0) (c2 := d0-b1) (c3 := 0) (c4 := c0) (by omega) (by omega)
        (by omega) (by omega) C.hc0 (by simp only [Int.sub_mul, Int.zero_mul] at *; omega)).1
  have c12 : 2 ≤ c1 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+Y0) (c0 := a1-1) (c1 := 0) (c2 := b1+d0-d1) (c3 := 1-c1)
      (c4 := c0) (by omega) (by omega) (by omega) (by omega) C.hc0
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).2.2.2.1
      (by omega)
    rcases C.C0.only h fr.hi (.inl u) with e|e
    · exact d02 e.symm
    · exact d24 e
  have ea : e0 ≤ a1 := by
    apply Classical.byContradiction; intro c
    have hf0 := C.hf0
    have hc0 := C.hc0
    have cu := combUses fr (V := q+Y0) (c0 := e0-a1-1) (c1 := 1) (c2 := d0-b1) (c3 := 0)
      (c4 := f0+c0) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
    rcases (by omega : 1 ≤ d0-b1 ∨ 1 ≤ f0+c0 ∨ (d0 = b1 ∧ f0 = 0 ∧ c0 = 0)) with k|k|⟨k1,k2,k3⟩
    · rcases C.G0.only h fr.hi (.inl (cu.2.2.2.1 k)) with e|e
      · exact d02 e.symm
      · exact d12 e.symm
    · rcases C.G0.only Y1 fr.hk (.inl (cu.2.2.2.2.2 k)) with e|e
      · exact d04 e.symm
      · exact d14 e.symm
    · subst k3
      exact noDom C.R.hq fr.ha fr.hi fr.hk C.B0 C.A1 (fun e => C.R.noCoin fr.hx fr.ha e)
        (combUses fr (c0 := a1) (c1 := 0) (c2 := 0) (c3 := 0) (c4 := 0) C.ha1 (by omega)
          (by omega) (by omega) (by omega)
          (by rw [k1] at eB0; simp only [Int.zero_mul] at *; omega)).1
  have fr1 : r1 < f0 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+X1) (c0 := a1-e0) (c1 := 0) (c2 := b1-1) (c3 := r0+1)
      (c4 := r1-f0) (by omega) (by omega) (by omega) (by have := C.hr0; omega) (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).2.2.2.2.1
      (by have := C.hr0; omega)
    rcases C.A1.only Y0 fr.hj (.inl u) with e|e
    · exact d03 e.symm
    · exact d23 e.symm
  have cr : c1 ≤ r0 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := q+X1) (c0 := e0) (c1 := 0) (c2 := d1+1) (c3 := c1-1-r0)
      (c4 := f0-r1) C.he0 (by omega) (by have := C.hd1; omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).2.2.2.2.2
      (by omega)
    rcases C.B1.only Y1 fr.hk (.inl u) with e|e
    · exact d24 e.symm
    · exact d34 e.symm
  have dd : d1 = d0 := by
    apply Classical.byContradiction; intro c
    have hr1 := C.hr1
    have hc0 := C.hc0
    have cu := combUses fr (V := p+X0) (c0 := 0) (c1 := 1) (c2 := d0-1-d1) (c3 := r0-c1)
      (c4 := r1+c0) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
    rcases (by omega : 1 ≤ r0-c1 ∨ 1 ≤ r1+c0 ∨ (r0 = c1 ∧ r1 = 0 ∧ c0 = 0)) with k|k|⟨k1,k2,k3⟩
    · rcases C.A0.only Y0 fr.hj (.inl (cu.2.2.2.2.1 k)) with e|e
      · exact d13 e.symm
      · exact d23 e.symm
    · rcases C.A0.only Y1 fr.hk (.inl (cu.2.2.2.2.2 k)) with e|e
      · exact d14 e.symm
      · exact d24 e.symm
    · subst k2
      exact noDom C.R.hp fr.hi fr.hj fr.hk C.Rr C.B1 (fun e => C.R.noCoin fr.hi fr.hx e.symm)
        (combUses fr (c0 := 0) (c1 := 0) (c2 := d1) (c3 := 0) (c4 := 0) (by omega) (by omega)
          C.hd1 (by omega) (by omega) (by rw [k1] at eRr; simp only [Int.zero_mul] at *; omega)).1
  subst dd
  have fc : f0 < c0 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := p+X1) (c0 := e0+1) (c1 := 0) (c2 := 0) (c3 := c1-1) (c4 := f0-c0)
      (by have := C.he0; omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).2.2.2.2.1
      (by omega)
    rcases C.A1.only Y0 fr.hj (.inl u) with e|e
    · exact d03 e.symm
    · exact d23 e.symm
  have ae : a1 ≤ e0 := by
    apply Classical.byContradiction; intro c
    have u := (combUses fr (V := q+X1) (c0 := a1-1-e0) (c1 := 0) (c2 := b1+d1) (c3 := 1)
      (c4 := c0-f0) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).2.2.2.2.2
      (by omega)
    rcases C.B1.only Y1 fr.hk (.inl u) with e|e
    · exact d24 e.symm
    · exact d34 e.symm
  have : e0 = a1 := by omega
  subst this
  have u := (combUses fr (V := q+h) (c0 := 0) (c1 := 0) (c2 := d1-b1+1) (c3 := c1-1) (c4 := f0)
    (by omega) (by omega) (by omega) (by omega) C.hf0
    (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).2.2.2.1
    (by omega)
  exact C.R.hq.1.1 (by unfold Uses at u; simpa using u)


/-- E119R-D §3: the transfer through `v = p + X0 − h`. -/
theorem DCfg.final (C : S.DCfg p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1
    g0 g1 k0 k1) (o : s0 < r0) (o' : r1 < s1) : False := by
  have fr := C.R.frame
  obtain ⟨d01,d02,d03,d04,d12,d13,d14,d23,d24,d34⟩ := distinct5 fr.nd
  have b0z := C.bz0 o o'
  have b1z := C.bz1 o o'
  obtain ⟨_, cs⟩ := C.one o o'
  have row : ∀ r y, S.P r → S.Atom y → S.mem (r + y) := fun r y hr hy => hr.1.2 y hy.1 hy.2.1
  have pq := C.R.pq
  have eA0 := C.eA0
  have eA1 := C.eA1
  have eB0 := C.eB0
  have eTt := C.eTt
  have eG0 := C.eG0
  have eG1 := C.eG1
  have hr1 := C.hr1
  subst b0z b1z
  have sA0 : S.Single (p+X0) X1 := fun b hb u => by
    rcases C.A0.only b hb (.inl u) with e|e
    · exact e
    · subst e
      obtain ⟨X, Y, hX, hY, e⟩ := usesWord (b := X1) (row _ _ C.R.hp fr.ha) fr.hi
        (fun z hz w => (C.A0.only z hz (.inl w)).symm) u
      have := (C.setA0 (a0' := Y) (b0' := X) hY (by omega) (by omega)).bz0 o o'
      omega
  have sA1 : S.Single (p+X1) X0 := fun b hb u => by
    rcases C.A1.only b hb (.inl u) with e|e
    · exact e
    · subst e
      obtain ⟨X, Y, hX, hY, e⟩ := usesWord (b := X0) (row _ _ C.R.hp fr.hx) fr.hi
        (fun z hz w => (C.A1.only z hz (.inl w)).symm) u
      have := (C.setA1 (a1' := Y) (b1' := X) hY (by omega) (by omega)).bz1 o o'
      omega
  have hv : S.P (p + X0 - h) := by
    rcases C.A0.fb with u|⟨_,_,hv,_⟩
    · exact absurd (sA0 h fr.hi u) d12.symm
    · exact hv
  have hw : S.P (S.F - (p + X0 - h)) := S.reflect C.R.asym hv
  have g0p : 1 ≤ g0 := by
    apply Classical.byContradiction; intro c
    have : g0 = 0 := by have := C.hg0; omega
    subst this
    exact cmpRows C.R.hq C.R.hp fr.hj fr.ha fr.hx fr.ha fr.hx fr.hi C.G0 C.A0 fr.hx (c1 := k0)
      (c2 := a0) (by rw [eG0, Int.zero_mul, Int.zero_add]) (by rw [eA0, Int.zero_mul, Int.add_zero])
      (fun e => C.R.noCoin fr.ha fr.hj e.symm)
  have k0p : 1 ≤ k0 := by
    apply Classical.byContradiction; intro c
    have : k0 = 0 := by have := C.hk0; omega
    subst this
    exact cmpRows C.R.hq C.R.hp fr.hj fr.ha fr.hx fr.hx fr.ha fr.hi C.G0 C.A1 fr.ha (c1 := g0)
      (c2 := a1) (by rw [eG0, Int.zero_mul, Int.add_zero]) (by rw [eA1, Int.zero_mul, Int.add_zero])
      (fun e => C.R.noCoin fr.hx fr.hj e.symm)
  have g1p : 1 ≤ g1 := by
    apply Classical.byContradiction; intro c
    have : g1 = 0 := by have := C.hg1; omega
    subst this
    exact cmpRows C.R.hq C.R.hp fr.hk fr.ha fr.hx fr.ha fr.hx fr.hi C.G1 C.A0 fr.hx (c1 := k1)
      (c2 := a0) (by rw [eG1, Int.zero_mul, Int.zero_add]) (by rw [eA0, Int.zero_mul, Int.add_zero])
      (fun e => C.R.noCoin fr.ha fr.hk e.symm)
  have k1p : 1 ≤ k1 := by
    apply Classical.byContradiction; intro c
    have : k1 = 0 := by have := C.hk1; omega
    subst this
    exact cmpRows C.R.hq C.R.hp fr.hk fr.ha fr.hx fr.hx fr.ha fr.hi C.G1 C.A1 fr.ha (c1 := g1)
      (c2 := a1) (by rw [eG1, Int.zero_mul, Int.add_zero]) (by rw [eA1, Int.zero_mul, Int.add_zero])
      (fun e => C.R.noCoin fr.hx fr.hk e.symm)
  have uw0 := (combUses fr (V := S.F - (p + X0 - h) + Y0 - X1) (c0 := g0-1) (c1 := k0-1) (c2 := 1)
    (c3 := 0) (c4 := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [Int.sub_mul, Int.one_mul, Int.zero_mul]; omega)).1
  have uw1 := (combUses fr (V := S.F - (p + X0 - h) + Y1 - X1) (c0 := g1-1) (c1 := k1-1) (c2 := 1)
    (c3 := 0) (c4 := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [Int.sub_mul, Int.one_mul, Int.zero_mul]; omega)).1
  have mv : S.mem (p + X0 - h + X1) := hv.1.2 X1 fr.hx.1 fr.hx.2.1
  have only : ∀ z, S.Atom z → S.Uses (p + X0 - h + X1) z → z = h ∨ z = h := by
    intro z hz u
    unfold Uses at u
    rcases fr.gen z hz with e|e|e|e|e <;> subst e
    · exact .inl rfl
    · exact absurd (sA1 h fr.hi (by unfold Uses; exact S.via u (by omega))) d02.symm
    · exact (hv.1.1 (S.via u (by omega))).elim
    · exact (S.gap (S.via (S.add u uw0) (by omega))).elim
    · exact (S.gap (S.via (S.add u uw1) (by omega))).elim
  obtain ⟨K, K', hK, hK', ek⟩ := rowWordAny mv only
  have dk : d0 < K + K' := by
    apply Classical.byContradiction; intro c
    have m := (combUses fr (V := q + X0 - (p + X0 - h + X1)) (c0 := 0) (c1 := 0) (c2 := d0-K-K')
      (c3 := 0) (c4 := c0) (by omega) (by omega) (by omega) (by omega) C.hc0
      (by simp only [Int.sub_mul, Int.zero_mul]; omega)).1
    by_cases W0 : q + X0 - (p + X0 - h + X1) = 0
    · exact C.R.noCoin fr.hx fr.hi (by omega)
    · have wp := S.pos m
      have u : S.Uses (q + X0) X1 := by
        unfold Uses; exact S.via (hv.1.2 _ m (by omega)) (by omega)
      rcases C.B0.only X1 fr.hx (.inl u) with e|e
      · exact d12 e
      · exact d14 e
  have m := (combUses fr (V := p + X1 - h) (c0 := 0) (c1 := 0) (c2 := K+K'-d0-1) (c3 := s0)
    (c4 := s1-c0) (by omega) (by omega) (by omega) C.hs0 (by omega)
    (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul]; omega)).1
  exact absurd (sA1 h fr.hi (by unfold Uses; exact m)) d02.symm

end

theorem Rig.sign2 {p q n0 n1 n2 n3 n4 z a b A B C D : Int} (R : S.Rig p q n0 n1 n2 n3 n4)
    (ha : S.Atom a) (hb : S.Atom b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (e1 : p + z = A*a + B*b) (e2 : q + z = C*a + D*b) :
    (C < A ∧ B < D) ∨ (A < C ∧ D < B) := by
  rcases (by omega : (C ≤ A ∧ D ≤ B) ∨ (A ≤ C ∧ B ≤ D) ∨ (C < A ∧ B < D) ∨ (A < C ∧ D < B))
    with h|h|h|h
  · exact (S.excludes R.hq.1 R.hp.1 (fun e => R.ne e.symm)
      (S.via (S.add (S.scaleMem ha.1 (n := A-C) (by omega)) (S.scaleMem hb.1 (n := B-D) (by omega)))
        (by simp only [Int.sub_mul]; omega))).elim
  · exact (S.excludes R.hp.1 R.hq.1 R.ne
      (S.via (S.add (S.scaleMem ha.1 (n := C-A) (by omega)) (S.scaleMem hb.1 (n := D-B) (by omega)))
        (by simp only [Int.sub_mul]; omega))).elim
  · exact .inl h
  · exact .inr h

/-- **E119R-D**: the shape of two triangles (d=2) is impossible. -/
theorem Rig.shapeD {p q X0 X1 h Y0 Y1 : Int} (R : S.Rig p q X0 X1 h Y0 Y1)
    (A0 : S.Row p X0 X1 h) (A1 : S.Row p X1 X0 h) (B0 : S.Row q X0 h Y1) (B1 : S.Row q X1 h Y0)
    (C0 : S.Row p Y0 X0 Y1) (C1 : S.Row p Y1 X1 Y0) (Rr : S.Row p h Y0 Y1) (Tt : S.Row q h Y0 Y1)
    (G0 : S.Row q Y0 X0 X1) (G1 : S.Row q Y1 X0 X1) : False := by
  have row : ∀ r y, S.P r → S.Atom y → S.mem (r + y) := fun r y hr hy => hr.1.2 y hy.1 hy.2.1
  have fr := R.frame
  obtain ⟨a0,b0,ha0,hb0,eA0⟩ := rowWordAny (row _ _ R.hp fr.ha) (fun z hz u => A0.only z hz (.inl u))
  obtain ⟨a1,b1,ha1,hb1,eA1⟩ := rowWordAny (row _ _ R.hp fr.hx) (fun z hz u => A1.only z hz (.inl u))
  obtain ⟨d0,c0,hd0,hc0,eB0⟩ := rowWordAny (row _ _ R.hq fr.ha) (fun z hz u => B0.only z hz (.inl u))
  obtain ⟨d1,c1,hd1,hc1,eB1⟩ := rowWordAny (row _ _ R.hq fr.hx) (fun z hz u => B1.only z hz (.inl u))
  obtain ⟨e0,f0,he0,hf0,eC0⟩ := rowWordAny (row _ _ R.hp fr.hj) (fun z hz u => C0.only z hz (.inl u))
  obtain ⟨e1,f1,he1,hf1,eC1⟩ := rowWordAny (row _ _ R.hp fr.hk) (fun z hz u => C1.only z hz (.inl u))
  obtain ⟨r0,r1,hr0,hr1,eRr⟩ := rowWordAny (row _ _ R.hp fr.hi) (fun z hz u => Rr.only z hz (.inl u))
  obtain ⟨s0,s1,hs0,hs1,eTt⟩ := rowWordAny (row _ _ R.hq fr.hi) (fun z hz u => Tt.only z hz (.inl u))
  obtain ⟨g0,k0,hg0,hk0,eG0⟩ := rowWordAny (row _ _ R.hq fr.hj) (fun z hz u => G0.only z hz (.inl u))
  obtain ⟨g1,k1,hg1,hk1,eG1⟩ := rowWordAny (row _ _ R.hq fr.hk) (fun z hz u => G1.only z hz (.inl u))
  have C : S.DCfg p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1 g0 g1 k0 k1 :=
    ⟨R, A0, A1, B0, B1, C0, C1, Rr, Tt, G0, G1, ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1, he0, he1,
      hf0, hf1, hr0, hr1, hs0, hs1, hg0, hg1, hk0, hk1, eA0, eA1, eB0, eB1, eC0, eC1, eRr, eTt,
      eG0, eG1⟩
  rcases R.sign2 fr.hj fr.hk hr0 hr1 hs0 hs1 eRr eTt with ⟨o,o'⟩|⟨o,o'⟩
  · exact C.final o o'
  · exact C.swap.final o' o

end
end P20.NS
