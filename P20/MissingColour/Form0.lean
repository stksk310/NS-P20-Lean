module

public import P20.Reduction.GapFive

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable (S : NS) {a x i j k p q : Int}
theorem arith0 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : Nat)
    (h1 : 0<v1)
    (h3 : 0<v3)
    (h5 : 0<v5)
    (h7 : 0<v7)
    (h9 : 0<v9)
    (h11 : 0<v11)
    (h13 : 0<v13)
    (h15 : 0<v15)
    (h17 : 0<v17)
    (h19 : 0<v19)
    (cut0 : ((v6 : Int) + (v18 : Int) + (1) < (v16 : Int)) ∨ ((v7 : Int) + (-2) < (v17 : Int)))
    (cut1 : ((v7 : Int) + (-1) < (v15 : Int)) ∨ ((v13 : Int) + (-1) < (v14 : Int)))
    (cut2 : ((v3 : Int) + (-1) < (v14 : Int)) ∨ ((v17 : Int) + (-1) < (v15 : Int)))
    (cut3 : ((v10 : Int) + (0) < (v19 : Int)) ∨ ((v16 : Int) + (-1) < (v18 : Int)))
    (cut4 : ((v5 : Int) + (v17 : Int) + (0) < (v7 : Int)) ∨ ((v16 : Int) + (-1) < (v6 : Int)))
    (cut5 : ((v8 : Int) + (v16 : Int) + (1) < (v6 : Int)) ∨ ((v17 : Int) + (-2) < (v7 : Int)))
    (cut6 : ((v11 : Int) + (-1) < (v12 : Int)) ∨ ((v14 : Int) + (0) < (v13 : Int)))
    (cut7 : ((v12 : Int) + (0) < (v11 : Int)) ∨ ((v19 : Int) + (-1) < (v10 : Int)))
    (cut8 : ((v6 : Int) + (-1) < (v16 : Int)) ∨ ((v7 : Int) + (v15 : Int) + (0) < (v17 : Int)))
    (cut9 : ((v8 : Int) + (0) < (v16 : Int)) ∨ ((v15 : Int) + (-1) < (v17 : Int)))
    (cut10 : ((v3 : Int) + (-1) < (v4 : Int)) ∨ ((v7 : Int) + (-1) < (v5 : Int)))
    (cut11 : ((v2 : Int) + (0) < (v1 : Int)) ∨ ((v9 : Int) + (-1) < (v0 : Int)))
    (cut12 : ((v0 : Int) + (0) < (v9 : Int)) ∨ ((v16 : Int) + (-1) < (v8 : Int)))
    (cut13 : ((v1 : Int) + (-1) < (v2 : Int)) ∨ ((v14 : Int) + (0) < (v3 : Int)))
    (cut14 : ((v0 : Int) + (0) < (v9 : Int)) ∨ ((v6 : Int) + (-1) < (v8 : Int)))
    (cut15 : ((v1 : Int) + (-1) < (v2 : Int)) ∨ ((v4 : Int) + (0) < (v3 : Int)))
    (cut16 : ((v16 : Int) + (0) < (v6 : Int)) ∨ ((v17 : Int) + (0) < (v7 : Int)))
    (cut17 : ((v6 : Int) + (0) < (v16 : Int)) ∨ ((v7 : Int) + (0) < (v17 : Int)))
    : False := by omega

theorem eliminate0 (g : S.Frame a x i j k) (hp : S.PF p) (hq : S.PF q)
    (dif : p≠q)
    (b0 : S.Both x i (p+a))
    (b1 : S.Both i j (p+x))
    (b2 : S.Both j k (p+i))
    (b3 : S.Both a k (p+j))
    (b4 : S.Both a x (p+k))
    (b5 : S.Both x i (q+a))
    (b6 : S.Both i j (q+x))
    (b7 : S.Both j k (q+i))
    (b8 : S.Both a k (q+j))
    (b9 : S.Both a x (q+k))
    : False := by
  obtain ⟨v0,v1,_,_,h1,_,e0,_⟩ := S.pickBoth g.hx g.hi b0
  have row0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=v0) (I:=v1) (J:=0) (K:=0) (p:=p) (by simpa [word5] using e0)
  obtain ⟨v2,v3,_,_,h3,_,e1,_⟩ := S.pickBoth g.hi g.hj b1
  have row1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=v2) (J:=v3) (K:=0) (p:=p) (by simpa [word5] using e1)
  obtain ⟨v4,v5,_,_,h5,_,e2,_⟩ := S.pickBoth g.hj g.hk b2
  have row2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=v4) (K:=v5) (p:=p) (by simpa [word5] using e2)
  obtain ⟨v6,v7,_,_,h7,_,e3,_⟩ := S.pickBoth g.ha g.hk b3
  have row3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v6) (X:=0) (I:=0) (K:=v7) (p:=p) (by simpa [word5] using e3)
  obtain ⟨v8,v9,_,_,h9,_,e4,_⟩ := S.pickBoth g.ha g.hx b4
  have row4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v8) (X:=v9) (I:=0) (J:=0) (p:=p) (by simpa [word5] using e4)
  obtain ⟨v10,v11,_,_,h11,_,e5,_⟩ := S.pickBoth g.hx g.hi b5
  have row5 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=v10) (I:=v11) (J:=0) (K:=0) (p:=q) (by simpa [word5] using e5)
  obtain ⟨v12,v13,_,_,h13,_,e6,_⟩ := S.pickBoth g.hi g.hj b6
  have row6 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=v12) (J:=v13) (K:=0) (p:=q) (by simpa [word5] using e6)
  obtain ⟨v14,v15,_,_,h15,_,e7,_⟩ := S.pickBoth g.hj g.hk b7
  have row7 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=v14) (K:=v15) (p:=q) (by simpa [word5] using e7)
  obtain ⟨v16,v17,_,_,h17,_,e8,_⟩ := S.pickBoth g.ha g.hk b8
  have row8 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v16) (X:=0) (I:=0) (K:=v17) (p:=q) (by simpa [word5] using e8)
  obtain ⟨v18,v19,_,_,h19,_,e9,_⟩ := S.pickBoth g.ha g.hx b9
  have row9 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v18) (X:=v19) (I:=0) (J:=0) (p:=q) (by simpa [word5] using e9)
  simp only [Int.natCast_zero] at row0 row1 row2 row3 row4 row5 row6 row7 row8 row9
  have cut0 : ((v6 : Int) + (v18 : Int) + (1) < (v16 : Int)) ∨ ((v7 : Int) + (-2) < (v17 : Int)) := by
    have no0 := S.notThere b0 g.hk (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no0
    have s := S.negative g no0 ((((⟨v6,0,0,-1,v7⟩ : Vec).plus (⟨v18,v19,0,0,-1⟩ : Vec)).minus (⟨v16,0,0,-1,v17⟩ : Vec)).plus ⟨1,0,0,0,-1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row3,row8,row9]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut1 : ((v7 : Int) + (-1) < (v15 : Int)) ∨ ((v13 : Int) + (-1) < (v14 : Int)) := by
    clear cut0
    have no1 := S.notThere b1 g.hk (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no1
    have s := S.negative g no1 ((((⟨v6,0,0,-1,v7⟩ : Vec).plus (⟨0,-1,v12,v13,0⟩ : Vec)).minus (⟨0,0,-1,v14,v15⟩ : Vec)).plus ⟨0,1,0,0,-1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row3,row6,row7]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut2 : ((v3 : Int) + (-1) < (v14 : Int)) ∨ ((v17 : Int) + (-1) < (v15 : Int)) := by
    clear cut0 cut1
    have no2 := S.notThere b1 g.hk (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no2
    have s := S.negative g no2 ((((⟨0,-1,v2,v3,0⟩ : Vec).plus (⟨v16,0,0,-1,v17⟩ : Vec)).minus (⟨0,0,-1,v14,v15⟩ : Vec)).plus ⟨0,1,0,0,-1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row1,row7,row8]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut3 : ((v10 : Int) + (0) < (v19 : Int)) ∨ ((v16 : Int) + (-1) < (v18 : Int)) := by
    clear cut0 cut1 cut2
    have no3 := S.notThere b8 g.hi (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no3
    have s := S.negative g no3 ((((⟨-1,v10,v11,0,0⟩ : Vec).plus (⟨v16,0,0,-1,v17⟩ : Vec)).minus (⟨v18,v19,0,0,-1⟩ : Vec)).plus ⟨0,0,-1,1,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row5,row8,row9]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut4 : ((v5 : Int) + (v17 : Int) + (0) < (v7 : Int)) ∨ ((v16 : Int) + (-1) < (v6 : Int)) := by
    clear cut0 cut1 cut2 cut3
    have no4 := S.notThere b7 g.ha (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no4
    have s := S.negative g no4 ((((⟨0,0,-1,v4,v5⟩ : Vec).plus (⟨v16,0,0,-1,v17⟩ : Vec)).minus (⟨v6,0,0,-1,v7⟩ : Vec)).plus ⟨-1,0,1,0,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row2,row3,row8]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut5 : ((v8 : Int) + (v16 : Int) + (1) < (v6 : Int)) ∨ ((v17 : Int) + (-2) < (v7 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4
    have no5 := S.notThere b5 g.hk (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no5
    have s := S.negative g no5 ((((⟨v8,v9,0,0,-1⟩ : Vec).plus (⟨v16,0,0,-1,v17⟩ : Vec)).minus (⟨v6,0,0,-1,v7⟩ : Vec)).plus ⟨1,0,0,0,-1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row3,row4,row8]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut6 : ((v11 : Int) + (-1) < (v12 : Int)) ∨ ((v14 : Int) + (0) < (v13 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5
    have no6 := S.notThere b5 g.hk (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no6
    have s := S.negative g no6 ((((⟨-1,v10,v11,0,0⟩ : Vec).plus (⟨0,0,-1,v14,v15⟩ : Vec)).minus (⟨0,-1,v12,v13,0⟩ : Vec)).plus ⟨1,0,0,0,-1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row5,row6,row7]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut7 : ((v12 : Int) + (0) < (v11 : Int)) ∨ ((v19 : Int) + (-1) < (v10 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6
    have no7 := S.notThere b9 g.hj (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no7
    have s := S.negative g no7 ((((⟨0,-1,v12,v13,0⟩ : Vec).plus (⟨v18,v19,0,0,-1⟩ : Vec)).minus (⟨-1,v10,v11,0,0⟩ : Vec)).plus ⟨0,0,0,-1,1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row5,row6,row9]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut8 : ((v6 : Int) + (-1) < (v16 : Int)) ∨ ((v7 : Int) + (v15 : Int) + (0) < (v17 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7
    have no8 := S.notThere b2 g.ha (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no8
    have s := S.negative g no8 ((((⟨v6,0,0,-1,v7⟩ : Vec).plus (⟨0,0,-1,v14,v15⟩ : Vec)).minus (⟨v16,0,0,-1,v17⟩ : Vec)).plus ⟨-1,0,1,0,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row3,row7,row8]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut9 : ((v8 : Int) + (0) < (v16 : Int)) ∨ ((v15 : Int) + (-1) < (v17 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8
    have no9 := S.notThere b2 g.hx (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no9
    have s := S.negative g no9 ((((⟨v8,v9,0,0,-1⟩ : Vec).plus (⟨0,0,-1,v14,v15⟩ : Vec)).minus (⟨v16,0,0,-1,v17⟩ : Vec)).plus ⟨0,-1,1,0,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row4,row7,row8]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut10 : ((v3 : Int) + (-1) < (v4 : Int)) ∨ ((v7 : Int) + (-1) < (v5 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9
    have no10 := S.notThere b1 g.hk (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no10
    have s := S.negative g no10 ((((⟨0,-1,v2,v3,0⟩ : Vec).plus (⟨v6,0,0,-1,v7⟩ : Vec)).minus (⟨0,0,-1,v4,v5⟩ : Vec)).plus ⟨0,1,0,0,-1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row1,row2,row3]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut11 : ((v2 : Int) + (0) < (v1 : Int)) ∨ ((v9 : Int) + (-1) < (v0 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10
    have no11 := S.notThere b4 g.hj (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no11
    have s := S.negative g no11 ((((⟨0,-1,v2,v3,0⟩ : Vec).plus (⟨v8,v9,0,0,-1⟩ : Vec)).minus (⟨-1,v0,v1,0,0⟩ : Vec)).plus ⟨0,0,0,-1,1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row1,row4]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut12 : ((v0 : Int) + (0) < (v9 : Int)) ∨ ((v16 : Int) + (-1) < (v8 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11
    have no12 := S.notThere b8 g.hi (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no12
    have s := S.negative g no12 ((((⟨-1,v0,v1,0,0⟩ : Vec).plus (⟨v16,0,0,-1,v17⟩ : Vec)).minus (⟨v8,v9,0,0,-1⟩ : Vec)).plus ⟨0,0,-1,1,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row4,row8]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut13 : ((v1 : Int) + (-1) < (v2 : Int)) ∨ ((v14 : Int) + (0) < (v3 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12
    have no13 := S.notThere b5 g.hk (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no13
    have s := S.negative g no13 ((((⟨-1,v0,v1,0,0⟩ : Vec).plus (⟨0,0,-1,v14,v15⟩ : Vec)).minus (⟨0,-1,v2,v3,0⟩ : Vec)).plus ⟨1,0,0,0,-1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row1,row7]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut14 : ((v0 : Int) + (0) < (v9 : Int)) ∨ ((v6 : Int) + (-1) < (v8 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
    have no14 := S.notThere b3 g.hi (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no14
    have s := S.negative g no14 ((((⟨-1,v0,v1,0,0⟩ : Vec).plus (⟨v6,0,0,-1,v7⟩ : Vec)).minus (⟨v8,v9,0,0,-1⟩ : Vec)).plus ⟨0,0,-1,1,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row3,row4]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut15 : ((v1 : Int) + (-1) < (v2 : Int)) ∨ ((v4 : Int) + (0) < (v3 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13 cut14
    have no15 := S.notThere b0 g.hk (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no15
    have s := S.negative g no15 ((((⟨-1,v0,v1,0,0⟩ : Vec).plus (⟨0,0,-1,v4,v5⟩ : Vec)).minus (⟨0,-1,v2,v3,0⟩ : Vec)).plus ⟨1,0,0,0,-1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row1,row2]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut16 : ((v16 : Int) + (0) < (v6 : Int)) ∨ ((v17 : Int) + (0) < (v7 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13 cut14 cut15
    have s := S.negative g (S.excludes hp hq dif) ((⟨v16,0,0,-1,v17⟩ : Vec).minus (⟨v6,0,0,-1,v7⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row3,row8]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut17 : ((v6 : Int) + (0) < (v16 : Int)) ∨ ((v7 : Int) + (0) < (v17 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13 cut14 cut15 cut16
    have s := S.negative g (S.excludes hq hp (Ne.symm dif)) ((⟨v6,0,0,-1,v7⟩ : Vec).minus (⟨v16,0,0,-1,v17⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row3,row8]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  exact arith0 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 h1 h3 h5 h7 h9 h11 h13 h15 h17 h19 cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13 cut14 cut15 cut16 cut17
end P20.NS
