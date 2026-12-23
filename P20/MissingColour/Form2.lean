module

public import P20.Reduction.GapFive

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable (S : NS) {a x i j k p q : Int}
theorem arith2 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : Nat)
    (h0 : 0<v0)
    (h2 : 0<v2)
    (h4 : 0<v4)
    (h6 : 0<v6)
    (h8 : 0<v8)
    (h10 : 0<v10)
    (h13 : 0<v13)
    (h15 : 0<v15)
    (h16 : 0<v16)
    (h19 : 0<v19)
    (cut0 : ((v2 : Int) + (-1) < (v9 : Int)) ∨ ((v4 : Int) + (0) < (v8 : Int)))
    (cut1 : ((v7 : Int) + (-1) < (v5 : Int)) ∨ ((v8 : Int) + (0) < (v4 : Int)))
    (cut2 : ((v0 : Int) + (0) < (v6 : Int)) ∨ ((v5 : Int) + (0) < (v7 : Int)))
    (cut3 : ((v3 : Int) + (-1) < (v1 : Int)) ∨ ((v6 : Int) + (0) < (v0 : Int)))
    (cut4 : ((v6 : Int) + (v10 : Int) + (0) < (v0 : Int)) ∨ ((v11 : Int) + (-1) < (v1 : Int)))
    (cut5 : ((v1 : Int) + (0) < (v3 : Int)) ∨ ((v9 : Int) + (0) < (v2 : Int)))
    (cut6 : ((v3 : Int) + (0) < (v1 : Int)) ∨ ((v6 : Int) + (-1) < (v0 : Int)))
    (cut7 : ((v3 : Int) + (v11 : Int) + (0) < (v1 : Int)) ∨ ((v10 : Int) + (-1) < (v0 : Int)))
    (cut8 : ((v7 : Int) + (0) < (v5 : Int)) ∨ ((v14 : Int) + (0) < (v4 : Int)))
    (cut9 : ((v2 : Int) + (0) < (v9 : Int)) ∨ ((v18 : Int) + (0) < (v8 : Int)))
    (cut10 : ((v4 : Int) + (-1) < (v14 : Int)) ∨ ((v11 : Int) + (0) < (v15 : Int)))
    (cut11 : ((v8 : Int) + (-1) < (v18 : Int)) ∨ ((v10 : Int) + (0) < (v19 : Int)))
    (cut12 : ((v0 : Int) + (0) < (v10 : Int)) ∨ ((v1 : Int) + (v15 : Int) + (-1) < (v11 : Int)))
    (cut13 : ((v0 : Int) + (v19 : Int) + (-1) < (v10 : Int)) ∨ ((v1 : Int) + (0) < (v11 : Int)))
    : False := by omega

theorem eliminate2 (g : S.Frame a x i j k) (hp : S.PF p) (hq : S.PF q)
    (gap : ¬S.mem (p+q))
    (b0 : S.Both x j (p+a))
    (b1 : S.Both i j (p+x))
    (b2 : S.Both a k (p+i))
    (b3 : S.Both x k (p+j))
    (b4 : S.Both a i (p+k))
    (b5 : S.Both x j (q+a))
    (b6 : S.Both i k (q+x))
    (b7 : S.Both a j (q+i))
    (b8 : S.Both i k (q+j))
    (b9 : S.Both a x (q+k))
    : False := by
  obtain ⟨_,_,v0,v1,_,h0,_,e0,_⟩ := S.pickBoth g.hx g.hj b0
  have row0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=v0) (I:=0) (J:=v1) (K:=0) (p:=p) (by simpa [word5] using e0)
  obtain ⟨_,_,v2,v3,_,h2,_,e1,_⟩ := S.pickBoth g.hi g.hj b1
  have row1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=v2) (J:=v3) (K:=0) (p:=p) (by simpa [word5] using e1)
  obtain ⟨_,_,v4,v5,_,h4,_,e2,_⟩ := S.pickBoth g.ha g.hk b2
  have row2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v4) (X:=0) (J:=0) (K:=v5) (p:=p) (by simpa [word5] using e2)
  obtain ⟨_,_,v6,v7,_,h6,_,e3,_⟩ := S.pickBoth g.hx g.hk b3
  have row3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=v6) (I:=0) (K:=v7) (p:=p) (by simpa [word5] using e3)
  obtain ⟨_,_,v8,v9,_,h8,_,e4,_⟩ := S.pickBoth g.ha g.hi b4
  have row4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v8) (X:=0) (I:=v9) (J:=0) (p:=p) (by simpa [word5] using e4)
  obtain ⟨_,_,v10,v11,_,h10,_,e5,_⟩ := S.pickBoth g.hx g.hj b5
  have row5 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=v10) (I:=0) (J:=v11) (K:=0) (p:=q) (by simpa [word5] using e5)
  obtain ⟨v12,v13,_,_,h13,_,e6,_⟩ := S.pickBoth g.hi g.hk b6
  have row6 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=v12) (J:=0) (K:=v13) (p:=q) (by simpa [word5] using e6)
  obtain ⟨v14,v15,_,_,h15,_,e7,_⟩ := S.pickBoth g.ha g.hj b7
  have row7 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v14) (X:=0) (J:=v15) (K:=0) (p:=q) (by simpa [word5] using e7)
  obtain ⟨_,_,v16,v17,_,h16,_,e8,_⟩ := S.pickBoth g.hi g.hk b8
  have row8 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=v16) (K:=v17) (p:=q) (by simpa [word5] using e8)
  obtain ⟨v18,v19,_,_,h19,_,e9,_⟩ := S.pickBoth g.ha g.hx b9
  have row9 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v18) (X:=v19) (I:=0) (J:=0) (p:=q) (by simpa [word5] using e9)
  simp only [Int.natCast_zero] at row0 row1 row2 row3 row4 row5 row6 row7 row8 row9
  have cut0 : ((v2 : Int) + (-1) < (v9 : Int)) ∨ ((v4 : Int) + (0) < (v8 : Int)) := by
    have no0 := S.notThere b1 g.hk (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no0
    have s := S.negative g no0 ((((⟨0,-1,v2,v3,0⟩ : Vec).plus (⟨v4,0,-1,0,v5⟩ : Vec)).minus (⟨v8,0,v9,0,-1⟩ : Vec)).plus ⟨0,1,0,0,-1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row1,row2,row4]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut1 : ((v7 : Int) + (-1) < (v5 : Int)) ∨ ((v8 : Int) + (0) < (v4 : Int)) := by
    clear cut0
    have no1 := S.notThere b3 g.hi (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no1
    have s := S.negative g no1 ((((⟨0,v6,0,-1,v7⟩ : Vec).plus (⟨v8,0,v9,0,-1⟩ : Vec)).minus (⟨v4,0,-1,0,v5⟩ : Vec)).plus ⟨0,0,-1,1,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row2,row3,row4]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut2 : ((v0 : Int) + (0) < (v6 : Int)) ∨ ((v5 : Int) + (0) < (v7 : Int)) := by
    clear cut0 cut1
    have no2 := S.notThere b2 g.hj (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no2
    have s := S.negative g no2 ((((⟨-1,v0,0,v1,0⟩ : Vec).plus (⟨v4,0,-1,0,v5⟩ : Vec)).minus (⟨0,v6,0,-1,v7⟩ : Vec)).plus ⟨0,0,1,-1,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row2,row3]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut3 : ((v3 : Int) + (-1) < (v1 : Int)) ∨ ((v6 : Int) + (0) < (v0 : Int)) := by
    clear cut0 cut1 cut2
    have no3 := S.notThere b1 g.ha (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no3
    have s := S.negative g no3 ((((⟨0,-1,v2,v3,0⟩ : Vec).plus (⟨0,v6,0,-1,v7⟩ : Vec)).minus (⟨-1,v0,0,v1,0⟩ : Vec)).plus ⟨-1,1,0,0,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row1,row3]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut4 : ((v6 : Int) + (v10 : Int) + (0) < (v0 : Int)) ∨ ((v11 : Int) + (-1) < (v1 : Int)) := by
    clear cut0 cut1 cut2 cut3
    have s := S.negative g hq.1 (((⟨0,v6,0,-1,v7⟩ : Vec).plus (⟨-1,v10,0,v11,0⟩ : Vec)).minus (⟨-1,v0,0,v1,0⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row3,row5]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut5 : ((v1 : Int) + (0) < (v3 : Int)) ∨ ((v9 : Int) + (0) < (v2 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4
    have no5 := S.notThere b4 g.hx (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no5
    have s := S.negative g no5 ((((⟨-1,v0,0,v1,0⟩ : Vec).plus (⟨v8,0,v9,0,-1⟩ : Vec)).minus (⟨0,-1,v2,v3,0⟩ : Vec)).plus ⟨0,-1,0,0,1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row1,row4]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut6 : ((v3 : Int) + (0) < (v1 : Int)) ∨ ((v6 : Int) + (-1) < (v0 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5
    have no6 := S.notThere b3 g.ha (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no6
    have s := S.negative g no6 ((((⟨0,-1,v2,v3,0⟩ : Vec).plus (⟨0,v6,0,-1,v7⟩ : Vec)).minus (⟨-1,v0,0,v1,0⟩ : Vec)).plus ⟨-1,0,0,1,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row1,row3]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut7 : ((v3 : Int) + (v11 : Int) + (0) < (v1 : Int)) ∨ ((v10 : Int) + (-1) < (v0 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6
    have s := S.negative g hq.1 (((⟨0,-1,v2,v3,0⟩ : Vec).plus (⟨-1,v10,0,v11,0⟩ : Vec)).minus (⟨-1,v0,0,v1,0⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row1,row5]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut8 : ((v7 : Int) + (0) < (v5 : Int)) ∨ ((v14 : Int) + (0) < (v4 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7
    have s := S.negative g hq.1 (((⟨0,v6,0,-1,v7⟩ : Vec).plus (⟨v14,0,-1,v15,0⟩ : Vec)).minus (⟨v4,0,-1,0,v5⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row2,row3,row7]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut9 : ((v2 : Int) + (0) < (v9 : Int)) ∨ ((v18 : Int) + (0) < (v8 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8
    have s := S.negative g hq.1 (((⟨0,-1,v2,v3,0⟩ : Vec).plus (⟨v18,v19,0,0,-1⟩ : Vec)).minus (⟨v8,0,v9,0,-1⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row1,row4,row9]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut10 : ((v4 : Int) + (-1) < (v14 : Int)) ∨ ((v11 : Int) + (0) < (v15 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9
    have s := S.negative g hp.1 (((⟨v4,0,-1,0,v5⟩ : Vec).plus (⟨-1,v10,0,v11,0⟩ : Vec)).minus (⟨v14,0,-1,v15,0⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row2,row5,row7]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut11 : ((v8 : Int) + (-1) < (v18 : Int)) ∨ ((v10 : Int) + (0) < (v19 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10
    have s := S.negative g hp.1 (((⟨v8,0,v9,0,-1⟩ : Vec).plus (⟨-1,v10,0,v11,0⟩ : Vec)).minus (⟨v18,v19,0,0,-1⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row4,row5,row9]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut12 : ((v0 : Int) + (0) < (v10 : Int)) ∨ ((v1 : Int) + (v15 : Int) + (-1) < (v11 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11
    have s := S.negative g gap ((((⟨-1,v0,0,v1,0⟩ : Vec).plus (⟨v14,0,-1,v15,0⟩ : Vec)).plus (⟨0,0,v16,-1,v17⟩ : Vec)).minus (⟨-1,v10,0,v11,0⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row5,row7,row8]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut13 : ((v0 : Int) + (v19 : Int) + (-1) < (v10 : Int)) ∨ ((v1 : Int) + (0) < (v11 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12
    have s := S.negative g gap ((((⟨-1,v0,0,v1,0⟩ : Vec).plus (⟨0,-1,v12,0,v13⟩ : Vec)).plus (⟨v18,v19,0,0,-1⟩ : Vec)).minus (⟨-1,v10,0,v11,0⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row0,row5,row6,row9]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  exact arith2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 h0 h2 h4 h6 h8 h10 h13 h15 h16 h19 cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
end P20.NS
