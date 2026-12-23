module

public import P20.Reduction.GapFive

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable (S : NS) {a x i j k p q : Int}
theorem arith3 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : Nat)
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
    (cut0 : ((v5 : Int) + (-1) < (v7 : Int)) ∨ ((v17 : Int) + (-1) < (v6 : Int)))
    (cut1 : ((v3 : Int) + (-1) < (v13 : Int)) ∨ ((v17 : Int) + (0) < (v12 : Int)))
    (cut2 : ((v14 : Int) + (-1) < (v19 : Int)) ∨ ((v16 : Int) + (0) < (v18 : Int)))
    (cut3 : ((v12 : Int) + (-1) < (v17 : Int)) ∨ ((v18 : Int) + (0) < (v16 : Int)))
    (cut4 : ((v8 : Int) + (1) < (v19 : Int)) ∨ ((v16 : Int) + (0) < (v18 : Int)))
    (cut5 : ((v6 : Int) + (0) < (v17 : Int)) ∨ ((v18 : Int) + (-1) < (v16 : Int)))
    (cut6 : ((v5 : Int) + (-1) < (v15 : Int)) ∨ ((v19 : Int) + (0) < (v14 : Int)))
    (cut7 : ((v4 : Int) + (-1) < (v2 : Int)) ∨ ((v13 : Int) + (0) < (v3 : Int)))
    (cut8 : ((v4 : Int) + (0) < (v2 : Int)) ∨ ((v9 : Int) + (-1) < (v3 : Int)))
    (cut9 : ((v3 : Int) + (0) < (v9 : Int)) ∨ ((v19 : Int) + (-1) < (v8 : Int)))
    (cut10 : ((v2 : Int) + (-1) < (v4 : Int)) ∨ ((v15 : Int) + (0) < (v5 : Int)))
    (cut11 : ((v2 : Int) + (0) < (v4 : Int)) ∨ ((v7 : Int) + (0) < (v5 : Int)))
    : False := by omega

theorem eliminate3 (g : S.Frame a x i j k) (hp : S.PF p) (hq : S.PF q)
    (b0 : S.Both x i (p+a))
    (b1 : S.Both a j (p+x))
    (b2 : S.Both a k (p+i))
    (b3 : S.Both i k (p+j))
    (b4 : S.Both x j (p+k))
    (b5 : S.Both j k (q+a))
    (b6 : S.Both i j (q+x))
    (b7 : S.Both x k (q+i))
    (b8 : S.Both a i (q+j))
    (b9 : S.Both a x (q+k))
    : False := by
  obtain ⟨v0,v1,_,_,h1,_,e0,_⟩ := S.pickBoth g.hx g.hi b0
  have row0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=v0) (I:=v1) (J:=0) (K:=0) (p:=p) (by simpa [word5] using e0)
  obtain ⟨v2,v3,_,_,h3,_,e1,_⟩ := S.pickBoth g.ha g.hj b1
  have row1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v2) (I:=0) (J:=v3) (K:=0) (p:=p) (by simpa [word5] using e1)
  obtain ⟨v4,v5,_,_,h5,_,e2,_⟩ := S.pickBoth g.ha g.hk b2
  have row2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v4) (X:=0) (J:=0) (K:=v5) (p:=p) (by simpa [word5] using e2)
  obtain ⟨v6,v7,_,_,h7,_,e3,_⟩ := S.pickBoth g.hi g.hk b3
  have row3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=v6) (K:=v7) (p:=p) (by simpa [word5] using e3)
  obtain ⟨v8,v9,_,_,h9,_,e4,_⟩ := S.pickBoth g.hx g.hj b4
  have row4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=v8) (I:=0) (J:=v9) (p:=p) (by simpa [word5] using e4)
  obtain ⟨v10,v11,_,_,h11,_,e5,_⟩ := S.pickBoth g.hj g.hk b5
  have row5 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=v10) (K:=v11) (p:=q) (by simpa [word5] using e5)
  obtain ⟨v12,v13,_,_,h13,_,e6,_⟩ := S.pickBoth g.hi g.hj b6
  have row6 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=v12) (J:=v13) (K:=0) (p:=q) (by simpa [word5] using e6)
  obtain ⟨v14,v15,_,_,h15,_,e7,_⟩ := S.pickBoth g.hx g.hk b7
  have row7 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=v14) (J:=0) (K:=v15) (p:=q) (by simpa [word5] using e7)
  obtain ⟨v16,v17,_,_,h17,_,e8,_⟩ := S.pickBoth g.ha g.hi b8
  have row8 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v16) (X:=0) (I:=v17) (K:=0) (p:=q) (by simpa [word5] using e8)
  obtain ⟨v18,v19,_,_,h19,_,e9,_⟩ := S.pickBoth g.ha g.hx b9
  have row9 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=v18) (X:=v19) (I:=0) (J:=0) (p:=q) (by simpa [word5] using e9)
  simp only [Int.natCast_zero] at row0 row1 row2 row3 row4 row5 row6 row7 row8 row9
  have cut0 : ((v5 : Int) + (-1) < (v7 : Int)) ∨ ((v17 : Int) + (-1) < (v6 : Int)) := by
    have no0 := S.notThere b6 g.hk (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no0
    have s := S.negative g no0 ((((⟨v4,0,-1,0,v5⟩ : Vec).plus (⟨v16,0,v17,-1,0⟩ : Vec)).minus (⟨0,0,v6,-1,v7⟩ : Vec)).plus ⟨0,1,0,0,-1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row2,row3,row8]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut1 : ((v3 : Int) + (-1) < (v13 : Int)) ∨ ((v17 : Int) + (0) < (v12 : Int)) := by
    clear cut0
    have s := S.negative g hp.1 (((⟨v2,-1,0,v3,0⟩ : Vec).plus (⟨v16,0,v17,-1,0⟩ : Vec)).minus (⟨0,-1,v12,v13,0⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row1,row6,row8]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut2 : ((v14 : Int) + (-1) < (v19 : Int)) ∨ ((v16 : Int) + (0) < (v18 : Int)) := by
    clear cut0 cut1
    have no2 := S.notThere b8 g.hx (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no2
    have s := S.negative g no2 ((((⟨0,v14,-1,0,v15⟩ : Vec).plus (⟨v16,0,v17,-1,0⟩ : Vec)).minus (⟨v18,v19,0,0,-1⟩ : Vec)).plus ⟨0,-1,0,1,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row7,row8,row9]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut3 : ((v12 : Int) + (-1) < (v17 : Int)) ∨ ((v18 : Int) + (0) < (v16 : Int)) := by
    clear cut0 cut1 cut2
    have no3 := S.notThere b9 g.hi (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no3
    have s := S.negative g no3 ((((⟨0,-1,v12,v13,0⟩ : Vec).plus (⟨v18,v19,0,0,-1⟩ : Vec)).minus (⟨v16,0,v17,-1,0⟩ : Vec)).plus ⟨0,0,-1,0,1⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row6,row8,row9]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut4 : ((v8 : Int) + (1) < (v19 : Int)) ∨ ((v16 : Int) + (0) < (v18 : Int)) := by
    clear cut0 cut1 cut2 cut3
    have no4 := S.notThere b1 g.hi (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no4
    have s := S.negative g no4 ((((⟨0,v8,0,v9,-1⟩ : Vec).plus (⟨v16,0,v17,-1,0⟩ : Vec)).minus (⟨v18,v19,0,0,-1⟩ : Vec)).plus ⟨0,1,-1,0,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row4,row8,row9]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut5 : ((v6 : Int) + (0) < (v17 : Int)) ∨ ((v18 : Int) + (-1) < (v16 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4
    have no5 := S.notThere b3 g.ha (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no5
    have s := S.negative g no5 ((((⟨0,0,v6,-1,v7⟩ : Vec).plus (⟨v18,v19,0,0,-1⟩ : Vec)).minus (⟨v16,0,v17,-1,0⟩ : Vec)).plus ⟨-1,0,0,1,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row3,row8,row9]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut6 : ((v5 : Int) + (-1) < (v15 : Int)) ∨ ((v19 : Int) + (0) < (v14 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5
    have s := S.negative g hp.1 (((⟨v4,0,-1,0,v5⟩ : Vec).plus (⟨v18,v19,0,0,-1⟩ : Vec)).minus (⟨0,v14,-1,0,v15⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row2,row7,row9]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut7 : ((v4 : Int) + (-1) < (v2 : Int)) ∨ ((v13 : Int) + (0) < (v3 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6
    have no7 := S.notThere b7 g.ha (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no7
    have s := S.negative g no7 ((((⟨v4,0,-1,0,v5⟩ : Vec).plus (⟨0,-1,v12,v13,0⟩ : Vec)).minus (⟨v2,-1,0,v3,0⟩ : Vec)).plus ⟨-1,0,1,0,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row1,row2,row6]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut8 : ((v4 : Int) + (0) < (v2 : Int)) ∨ ((v9 : Int) + (-1) < (v3 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7
    have no8 := S.notThere b2 g.hj (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no8
    have s := S.negative g no8 ((((⟨v4,0,-1,0,v5⟩ : Vec).plus (⟨0,v8,0,v9,-1⟩ : Vec)).minus (⟨v2,-1,0,v3,0⟩ : Vec)).plus ⟨0,0,1,-1,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row1,row2,row4]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut9 : ((v3 : Int) + (0) < (v9 : Int)) ∨ ((v19 : Int) + (-1) < (v8 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8
    have s := S.negative g hq.1 (((⟨v2,-1,0,v3,0⟩ : Vec).plus (⟨v18,v19,0,0,-1⟩ : Vec)).minus (⟨0,v8,0,v9,-1⟩ : Vec)) (by
      simp only [dotPlus,dotMinus]
      rw [row1,row4,row9]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut10 : ((v2 : Int) + (-1) < (v4 : Int)) ∨ ((v15 : Int) + (0) < (v5 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9
    have no10 := S.notThere b6 g.ha (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no10
    have s := S.negative g no10 ((((⟨v2,-1,0,v3,0⟩ : Vec).plus (⟨0,v14,-1,0,v15⟩ : Vec)).minus (⟨v4,0,-1,0,v5⟩ : Vec)).plus ⟨-1,1,0,0,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row1,row2,row7]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  have cut11 : ((v2 : Int) + (0) < (v4 : Int)) ∨ ((v7 : Int) + (0) < (v5 : Int)) := by
    clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10
    have no11 := S.notThere b1 g.hi (by have := g.nd; simp at this ⊢; grind)
    unfold Uses at no11
    have s := S.negative g no11 ((((⟨v2,-1,0,v3,0⟩ : Vec).plus (⟨0,0,v6,-1,v7⟩ : Vec)).minus (⟨v4,0,-1,0,v5⟩ : Vec)).plus ⟨0,1,-1,0,0⟩) (by
      simp only [dotPlus,dotMinus]
      rw [row1,row2,row3]
      simp only [dot,Int.zero_mul,Int.one_mul,Int.neg_mul]
      all_goals omega)
    simp only [Vec.Neg,Vec.plus,Vec.minus] at s
    omega
  exact arith3 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 h1 h3 h5 h7 h9 h11 h13 h15 h17 h19 cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11
end P20.NS
