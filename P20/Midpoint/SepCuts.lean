module

public import P20.Midpoint.Words

@[expose] public section

namespace P20.NS
-- A uniform interface is used for the reflection pair and the three gaps.
set_option linter.unusedVariables false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable (S : NS)

theorem cuts2sepx {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n2j n3a n3j n4a n4j n5a n5k n6a n6k n9x n9i n9j n9k n10a n10i n10j n10k n11j n12i n17a n17x n17k n18a n18x n18i n18j : Nat}
    (p0x : 2≤n0x) (p1i : 2≤n1i) (p2j : 2≤n2j) (p3a : 1≤n3a) (p4j : 1≤n4j) (p5a : 1≤n5a) (p6k : 1≤n6k) (p11j : 2≤n11j) (p12i : 2≤n12i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,0,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,0,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,n3j,0⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,0⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,n5k⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e9 : dot a x i j k ⟨-1,n9x,n9i,n9j,n9k⟩=r)
    (e10 : dot a x i j k ⟨n10a,-1,n10i,n10j,n10k⟩=r)
    (e11 : dot a x i j k ⟨0,0,-1,n11j,0⟩=r)
    (e12 : dot a x i j k ⟨0,0,n12i,-1,0⟩=r)
    (e17 : dot a x i j k ⟨n17a,n17x,0,-1,n17k⟩=s)
    (e18 : dot a x i j k ⟨n18a,n18x,n18i,n18j,-1⟩=s)
    (no0ai : ¬ S.Uses (f+a) i)
    (no0ik : ¬ S.Uses (f+i) k)
    (no0xk : ¬ S.Uses (f+x) k)
    (no1ia : ¬ S.Uses (r+i) a)
    (no1ik : ¬ S.Uses (r+i) k)
    : False := by
  have c0 := S.negative3 g e0 e1 e11 e17 (by omega) S.gap
  have c1 := S.negative3 g e1 e2 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c2 := S.negative3 g e1 e3 e9 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c3 := S.negative3 g e1 e3 e10 (z:=⟨-1,0,1,0,0⟩) (t:=i-a) (by simp [dot] <;> omega) (by omega) no1ia
  have c4 := S.negative3 g e2 e1 e3 e4 (by omega) S.gap
  have c5 := S.negative3 g e2 e1 e11 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c6 := S.negative3 g e3 e0 e2 e5 (by omega) S.gap
  have c7 := S.negative3 g e3 e2 e6 (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) no0xk
  have c8 := S.negative3 g e4 e0 e2 e3 (by omega) S.gap
  have c9 := S.negative3 g e5 e3 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c10 := S.negative3 g e5 e4 e12 e17 (by omega) S.gap
  have c11 := S.negative3 g e6 e0 e1 e5 (by omega) S.gap
  have c12 := S.negative3 g e6 e3 e5 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c13 := S.negative3 g e6 e3 e9 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no1ik
  have c14 := S.negative3 g e11 e9 e2 (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by simp [dot] <;> omega) (by omega) no0ai
  have c15 := S.negative3 g e11 e10 e0 (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by simp [dot] <;> omega) (by omega) no0ai
  have c16 := S.negative3 g e11 e10 e0 e2 (by omega) S.gap
  have c17 := S.negative3 g e17 e18 e0 e5 (by omega) S.gap
  have c18 := S.negative3 g e5 e6 e9 e17 (by omega) S.gap
  have c19 := S.negative3 g e9 e10 e0 e1 (by omega) S.gap
  have c20 := S.negative3 g e10 e11 e1 e5 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6 e9 e10 e11 e12 e17 e18
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (((c2.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := (((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := (c6.resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := (c7.resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := (c8.resolve_right (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  have v9 := ((((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
  have v10 := ((((c10.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c11
  have v11 := (c11.resolve_right (by omega))
  clear c11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c12
  have v12 := ((((c12.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c13
  have v13 := ((((c13.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c14
  have v14 := ((c14.resolve_left (by omega)).resolve_right (by omega))
  clear c14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c15
  have v15 := ((((c15.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c16
  have v16 := (c16.resolve_right (by omega))
  clear c16
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c17
  have v17 := (c17.resolve_right (by omega))
  clear c17
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c18
  have v18 := ((((c18.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c18
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c19
  have v19 := ((((c19.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c19
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c20
  omega

theorem cuts2sepi {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n3a n4j n5a n5k n6a n6k n7a n7i n8a n8i n9j n11a n11x n11j n11k n12a n13a n13x n13i n13j n14x n14i n14k n15a n15i n15j n15k : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p3a : 2≤n3a) (p4j : 2≤n4j) (p5a : 1≤n5a) (p6k : 1≤n6k) (p7a : 1≤n7a) (p8i : 1≤n8i) (p9j : 2≤n9j) (p12a : 2≤n12a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,0,0⟩=f)
    (e4 : dot a x i j k ⟨0,0,-1,n4j,0⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,n5k⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e7 : dot a x i j k ⟨n7a,0,n7i,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,0,n8i,0,-1⟩=f)
    (e9 : dot a x i j k ⟨-1,0,0,n9j,0⟩=r)
    (e11 : dot a x i j k ⟨n11a,n11x,-1,n11j,n11k⟩=r)
    (e12 : dot a x i j k ⟨n12a,0,0,-1,0⟩=r)
    (e13 : dot a x i j k ⟨n13a,n13x,n13i,n13j,-1⟩=r)
    (e14 : dot a x i j k ⟨-1,n14x,n14i,0,n14k⟩=s)
    (e15 : dot a x i j k ⟨n15a,-1,n15i,n15j,n15k⟩=s)
    (no0ai : ¬ S.Uses (f+a) i)
    (no0ik : ¬ S.Uses (f+i) k)
    (no0ix : ¬ S.Uses (f+i) x)
    (no0kx : ¬ S.Uses (f+k) x)
    (no0xk : ¬ S.Uses (f+x) k)
    (no1jx : ¬ S.Uses (r+j) x)
    : False := by
  have c0 := S.negative3 g e0 e1 e11 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c1 := S.negative3 g e0 e6 e13 (z:=⟨0,-1,0,1,0⟩) (t:=j-x) (by simp [dot] <;> omega) (by omega) no1jx
  have c2 := S.negative3 g e3 e0 e12 (z:=⟨0,-1,0,1,0⟩) (t:=j-x) (by simp [dot] <;> omega) (by omega) no1jx
  have c3 := S.negative3 g e3 e4 e5 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c4 := S.negative3 g e3 e4 e6 e7 (by omega) S.gap
  have c5 := S.negative3 g e3 e4 e6 e8 (by omega) S.gap
  have c6 := S.negative3 g e4 e0 e1 (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by simp [dot] <;> omega) (by omega) no0ai
  have c7 := S.negative3 g e5 e0 e1 e3 (by omega) S.gap
  have c8 := S.negative3 g e7 e0 e3 e8 (by omega) S.gap
  have c9 := S.negative3 g e7 e3 e13 e14 (by omega) S.gap
  have c10 := S.negative3 g e8 e0 e1 e3 (by omega) S.gap
  have c11 := S.negative3 g e8 e0 e1 e7 (by omega) S.gap
  have c12 := S.negative3 g e9 e11 e0 (z:=⟨0,-1,1,0,0⟩) (t:=i-x) (by simp [dot] <;> omega) (by omega) no0ix
  have c13 := S.negative3 g e9 e13 e0 (z:=⟨0,-1,0,0,1⟩) (t:=k-x) (by simp [dot] <;> omega) (by omega) no0kx
  have c14 := S.negative3 g e12 e9 e5 e7 (by omega) S.gap
  have c15 := S.negative3 g e12 e11 e5 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c16 := S.negative3 g e13 e9 e0 e7 (by omega) S.gap
  have c17 := S.negative3 g e1 e0 e7 (z:=⟨0,-1,0,0,1⟩) (t:=k-x) (by simp [dot] <;> omega) (by omega) no0kx
  have c18 := S.negative3 g e1 e4 e5 e7 (by omega) S.gap
  have c19 := S.negative3 g e7 e1 e5 (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) no0xk
  have c20 := S.negative3 g e7 e1 e12 e14 (by omega) S.gap
  have c21 := S.negative3 g e7 e8 e13 e14 (by omega) S.gap
  have c22 := S.negative3 g e11 e9 e0 e3 (by omega) S.gap
  have c23 := S.negative3 g e12 e11 e3 e7 (by omega) S.gap
  have c24 := S.negative3 g e14 e15 e0 (z:=⟨0,-1,1,0,0⟩) (t:=i-x) (by simp [dot] <;> omega) (by omega) no0ix
  clear e0 e1 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := ((c1.resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (c2.resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := (c3.resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (c4.resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := (c5.resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := ((((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := (((c8.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  have v9 := (((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
  have v10 := (((c10.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c11
  have v11 := (c11.resolve_right (by omega))
  clear c11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c12
  have v12 := ((((c12.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c13
  have v13 := ((((c13.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c14
  have v14 := (c14.resolve_right (by omega))
  clear c14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c15
  have v15 := (c15.resolve_right (by omega))
  clear c15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c16
  have v16 := (c16.resolve_right (by omega))
  clear c16
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c17
  have v17 := ((((c17.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c17
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c18
  have v18 := (((c18.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c18
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c19
  have v19 := (c19.resolve_right (by omega))
  clear c19
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c20
  have v20 := ((c20.resolve_left (by omega)).resolve_right (by omega))
  clear c20
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c21
  have v21 := ((((c21.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c21
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c22
  have v22 := ((((c22.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c22
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c23
  have v23 := (((c23.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c23
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c24
  omega

theorem cuts2sepj {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2i n2j n3a n3j n4a n4j n5a n6k n8a n8i n9k n11a n11x n11j n11k n13a : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p2j : 1≤n2j) (p3a : 1≤n3a) (p4j : 1≤n4j) (p5a : 2≤n5a) (p6k : 2≤n6k) (p8i : 1≤n8i) (p9k : 2≤n9k) (p13a : 2≤n13a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,n3j,0⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,0⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,0⟩=f)
    (e6 : dot a x i j k ⟨0,0,0,-1,n6k⟩=f)
    (e8 : dot a x i j k ⟨n8a,0,n8i,0,-1⟩=f)
    (e9 : dot a x i j k ⟨-1,0,0,0,n9k⟩=r)
    (e11 : dot a x i j k ⟨n11a,n11x,-1,n11j,n11k⟩=r)
    (e13 : dot a x i j k ⟨n13a,0,0,0,-1⟩=r)
    (no0ik : ¬ S.Uses (f+i) k)
    (no0ix : ¬ S.Uses (f+i) x)
    (no1kj : ¬ S.Uses (r+k) j)
    (no1kx : ¬ S.Uses (r+k) x)
    : False := by
  have c0 := S.negative3 g e5 e0 e13 (z:=⟨0,-1,0,0,1⟩) (t:=k-x) (by simp [dot] <;> omega) (by omega) no1kx
  have c1 := S.negative3 g e5 e3 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c2 := S.negative3 g e5 e8 e11 (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by simp [dot] <;> omega) (by omega) no1kj
  have c3 := S.negative3 g e6 e5 e9 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c4 := S.negative3 g e9 e11 e0 (z:=⟨0,-1,1,0,0⟩) (t:=i-x) (by simp [dot] <;> omega) (by omega) no0ix
  have c5 := S.negative3 g e9 e11 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c6 := S.negative3 g e11 e9 e4 e5 (by omega) S.gap
  have c7 := S.negative3 g e13 e11 e2 e5 (by omega) S.gap
  have c8 := S.negative3 g e2 e0 e1 e3 (by omega) S.gap
  have c9 := S.negative3 g e3 e0 e2 e5 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6 e8 e9 e11 e13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (c2.resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((c6.resolve_left (by omega)).resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := (((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := ((((c8.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  omega

theorem cuts2sepk {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2i n2j n3a n3j n4a n4j n5a n5k n6a n6k n7a n8i n9i n10a n10i n10j n10k n11a n12a n12x n12i n12k n14x n14j n14k n15a n15i n15j n15k n16x n16j n16k n17a n17x n17i n17k : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p2j : 1≤n2j) (p3a : 1≤n3a) (p4j : 1≤n4j) (p5a : 1≤n5a) (p6k : 1≤n6k) (p7a : 2≤n7a) (p8i : 2≤n8i) (p9i : 2≤n9i) (p11a : 2≤n11a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,n3j,0⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,0⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,n5k⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e7 : dot a x i j k ⟨n7a,0,0,0,-1⟩=f)
    (e8 : dot a x i j k ⟨0,0,n8i,0,-1⟩=f)
    (e9 : dot a x i j k ⟨-1,0,n9i,0,0⟩=r)
    (e10 : dot a x i j k ⟨n10a,-1,n10i,n10j,n10k⟩=r)
    (e11 : dot a x i j k ⟨n11a,0,-1,0,0⟩=r)
    (e12 : dot a x i j k ⟨n12a,n12x,n12i,-1,n12k⟩=r)
    (e14 : dot a x i j k ⟨-1,n14x,0,n14j,n14k⟩=s)
    (e15 : dot a x i j k ⟨n15a,-1,n15i,n15j,n15k⟩=s)
    (e16 : dot a x i j k ⟨0,n16x,-1,n16j,n16k⟩=s)
    (e17 : dot a x i j k ⟨n17a,n17x,n17i,-1,n17k⟩=s)
    (no0ai : ¬ S.Uses (f+a) i)
    (no0ak : ¬ S.Uses (f+a) k)
    (no0ix : ¬ S.Uses (f+i) x)
    (no0jx : ¬ S.Uses (f+j) x)
    (no0kx : ¬ S.Uses (f+k) x)
    (no0xk : ¬ S.Uses (f+x) k)
    (no1aj : ¬ S.Uses (r+a) j)
    (no1ax : ¬ S.Uses (r+a) x)
    (no1ik : ¬ S.Uses (r+i) k)
    : False := by
  have c0 := S.negative3 g e0 e1 e9 e16 (by omega) S.gap
  have c1 := S.negative3 g e0 e2 e12 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c2 := S.negative3 g e7 e2 e5 (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) no0xk
  have c3 := S.negative3 g e7 e4 e9 e17 (by omega) S.gap
  have c4 := S.negative3 g e8 e0 e1 (z:=⟨1,0,0,0,-1⟩) (t:=a-k) (by simp [dot] <;> omega) (by omega) no0ak
  have c5 := S.negative3 g e8 e0 e11 e15 (by omega) S.gap
  have c6 := S.negative3 g e8 e3 e9 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no1ik
  have c7 := S.negative3 g e9 e10 e0 (z:=⟨0,-1,1,0,0⟩) (t:=i-x) (by simp [dot] <;> omega) (by omega) no0ix
  have c8 := S.negative3 g e9 e10 e0 e8 (by omega) S.gap
  have c9 := S.negative3 g e9 e12 e0 (z:=⟨0,-1,0,1,0⟩) (t:=j-x) (by simp [dot] <;> omega) (by omega) no0jx
  have c10 := S.negative3 g e9 e12 e4 e8 (by omega) S.gap
  have c11 := S.negative3 g e11 e9 e3 (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by simp [dot] <;> omega) (by omega) no0ai
  have c12 := S.negative3 g e11 e10 e0 (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by simp [dot] <;> omega) (by omega) no0ai
  have c13 := S.negative3 g e11 e12 e4 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c14 := S.negative3 g e12 e9 e0 e3 (by omega) S.gap
  have c15 := S.negative3 g e12 e9 e11 e17 (by omega) S.gap
  have c16 := S.negative3 g e1 e3 e8 (z:=⟨0,-1,0,0,1⟩) (t:=k-x) (by simp [dot] <;> omega) (by omega) no0kx
  have c17 := S.negative3 g e1 e4 e8 (z:=⟨0,-1,0,0,1⟩) (t:=k-x) (by simp [dot] <;> omega) (by omega) no0kx
  have c18 := S.negative3 g e3 e1 e6 (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) no0xk
  have c19 := S.negative3 g e3 e1 e11 e14 (by omega) S.gap
  have c20 := S.negative3 g e3 e1 e12 (z:=⟨1,-1,0,0,0⟩) (t:=a-x) (by simp [dot] <;> omega) (by omega) no1ax
  have c21 := S.negative3 g e3 e1 e12 (z:=⟨1,0,0,-1,0⟩) (t:=a-j) (by simp [dot] <;> omega) (by omega) no1aj
  have c22 := S.negative3 g e5 e0 e6 e7 (by omega) S.gap
  have c23 := S.negative3 g e6 e0 e1 e5 (by omega) S.gap
  have c24 := S.negative3 g e6 e5 e12 e14 (by omega) S.gap
  have c25 := S.negative3 g e6 e5 e12 e15 (by omega) S.gap
  have c26 := S.negative3 g e8 e1 e12 e17 (by omega) S.gap
  have c27 := S.negative3 g e10 e9 e11 e16 (by omega) S.gap
  have c28 := S.negative3 g e12 e11 e0 e1 (by omega) S.gap
  have c29 := S.negative3 g e14 e15 e0 (z:=⟨0,-1,0,0,1⟩) (t:=k-x) (by simp [dot] <;> omega) (by omega) no0kx
  have c30 := S.negative3 g e14 e16 e0 (z:=⟨0,-1,1,0,0⟩) (t:=i-x) (by simp [dot] <;> omega) (by omega) no0ix
  have c31 := S.negative3 g e14 e17 e0 (z:=⟨0,-1,0,1,0⟩) (t:=j-x) (by simp [dot] <;> omega) (by omega) no0jx
  have c32 := S.negative3 g e15 e14 e7 e8 (by omega) S.gap
  have c33 := S.negative3 g e16 e14 e0 e3 (by omega) S.gap
  have c34 := S.negative3 g e17 e14 e3 e8 (by omega) S.gap
  have c35 := S.negative3 g e17 e14 e12 e15 (by omega) S.gap
  have c36 := S.negative3 g e1 e0 e10 e17 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e14 e15 e16 e17
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := ((c1.resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (c2.resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := (c3.resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := (((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := (((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := (((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := ((((c8.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  have v9 := (((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
  have v10 := ((((c10.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c11
  have v11 := (c11.resolve_right (by omega))
  clear c11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c12
  have v12 := (c12.resolve_right (by omega))
  clear c12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c13
  have v13 := (c13.resolve_right (by omega))
  clear c13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c14
  have v14 := (c14.resolve_right (by omega))
  clear c14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c15
  have v15 := ((c15.resolve_left (by omega)).resolve_right (by omega))
  clear c15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c16
  have v16 := ((((c16.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c16
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c17
  have v17 := ((((c17.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c17
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c18
  have v18 := (c18.resolve_right (by omega))
  clear c18
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c19
  have v19 := ((c19.resolve_left (by omega)).resolve_right (by omega))
  clear c19
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c20
  have v20 := ((c20.resolve_left (by omega)).resolve_right (by omega))
  clear c20
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c21
  have v21 := ((((c21.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c21
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c22
  have v22 := ((((c22.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c22
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c23
  have v23 := (c23.resolve_right (by omega))
  clear c23
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c24
  have v24 := ((((c24.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c24
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c25
  have v25 := ((((c25.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c25
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c26
  have v26 := (((c26.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c26
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c27
  have v27 := ((((c27.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c27
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c28
  have v28 := (((c28.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c28
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c29
  have v29 := ((((c29.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c29
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c30
  have v30 := ((((c30.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c30
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c31
  have v31 := ((((c31.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c31
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c32
  have v32 := (c32.resolve_right (by omega))
  clear c32
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c33
  have v33 := ((((c33.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c33
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c34
  have v34 := (c34.resolve_right (by omega))
  clear c34
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c35
  have v35 := (((c35.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c35
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c36
  omega

theorem cuts3sepx {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n2j n3a n3j n4a n4j n5a n5k n6a n6k n8a n8x n8i : Nat}
    (p0x : 2≤n0x) (p1i : 2≤n1i) (p2j : 2≤n2j) (p3a : 1≤n3a) (p4j : 1≤n4j) (p5a : 1≤n5a) (p6k : 1≤n6k) (p8x : 1≤n8x)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,0,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,0,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,n3j,0⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,0⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,n5k⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,n8i,0,-1⟩=f)
    (no0ik : ¬ S.Uses (f+i) k)
    : False := by
  have c0 := S.negative3 g e0 e2 e6 e8 (by omega) S.gap
  have c1 := S.negative3 g e1 e2 e6 e8 (by omega) S.gap
  have c2 := S.negative3 g e2 e0 e1 e3 (by omega) S.gap
  have c3 := S.negative3 g e3 e0 e2 e5 (by omega) S.gap
  have c4 := S.negative3 g e3 e2 e6 e8 (by omega) S.gap
  have c5 := S.negative3 g e5 e3 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c6 := S.negative3 g e8 e0 e1 e3 (by omega) S.gap
  have c7 := S.negative3 g e8 e0 e3 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c8 := S.negative3 g e0 e4 e5 e8 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6 e8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := ((((c2.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := (c3.resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (c4.resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((c6.resolve_left (by omega)).resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := (((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  omega

theorem cuts3sepi {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2i n2j n3a n4j n6a n6k n8a n8x n8i n10j n11a n11i n11j n11k : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p2j : 1≤n2j) (p3a : 2≤n3a) (p4j : 2≤n4j) (p6k : 1≤n6k) (p8x : 1≤n8x) (p10j : 2≤n10j)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,0,0⟩=f)
    (e4 : dot a x i j k ⟨0,0,-1,n4j,0⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,n8i,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,0,0,n10j,0⟩=r)
    (e11 : dot a x i j k ⟨n11a,-1,n11i,n11j,n11k⟩=r)
    (no0ik : ¬ S.Uses (f+i) k)
    (no1ax : ¬ S.Uses (r+a) x)
    : False := by
  have c0 := S.negative3 g e0 e2 e6 e8 (by omega) S.gap
  have c1 := S.negative3 g e3 e0 e11 (z:=⟨1,-1,0,0,0⟩) (t:=a-x) (by simp [dot] <;> omega) (by omega) no1ax
  have c2 := S.negative3 g e3 e2 e6 e8 (by omega) S.gap
  have c3 := S.negative3 g e4 e3 e10 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c4 := S.negative3 g e8 e0 e3 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c5 := S.negative3 g e10 e11 e0 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c6 := S.negative3 g e10 e11 e0 e4 (by omega) S.gap
  have c7 := S.negative3 g e10 e11 e4 e8 (by omega) S.gap
  have c8 := S.negative3 g e11 e10 e1 e3 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e6 e8 e10 e11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (c2.resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := (((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := ((((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  omega

theorem cuts3sepj {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2i n2j n3a n3j n4a n4j n5a n6k n9a n9x n9i n10k n12a n12x n12j n12k n14a : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p2j : 1≤n2j) (p3a : 1≤n3a) (p4j : 1≤n4j) (p5a : 2≤n5a) (p6k : 2≤n6k) (p9i : 1≤n9i) (p10k : 2≤n10k) (p14a : 2≤n14a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,n3j,0⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,0⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,0⟩=f)
    (e6 : dot a x i j k ⟨0,0,0,-1,n6k⟩=f)
    (e9 : dot a x i j k ⟨n9a,n9x,n9i,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,0,0,0,n10k⟩=r)
    (e12 : dot a x i j k ⟨n12a,n12x,-1,n12j,n12k⟩=r)
    (e14 : dot a x i j k ⟨n14a,0,0,0,-1⟩=r)
    (no0ik : ¬ S.Uses (f+i) k)
    (no0ix : ¬ S.Uses (f+i) x)
    (no1kj : ¬ S.Uses (r+k) j)
    (no1kx : ¬ S.Uses (r+k) x)
    : False := by
  have c0 := S.negative3 g e5 e0 e14 (z:=⟨0,-1,0,0,1⟩) (t:=k-x) (by simp [dot] <;> omega) (by omega) no1kx
  have c1 := S.negative3 g e5 e3 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c2 := S.negative3 g e5 e9 e12 (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by simp [dot] <;> omega) (by omega) no1kj
  have c3 := S.negative3 g e6 e5 e10 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c4 := S.negative3 g e10 e12 e0 (z:=⟨0,-1,1,0,0⟩) (t:=i-x) (by simp [dot] <;> omega) (by omega) no0ix
  have c5 := S.negative3 g e10 e12 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c6 := S.negative3 g e12 e10 e4 e5 (by omega) S.gap
  have c7 := S.negative3 g e14 e12 e2 e5 (by omega) S.gap
  have c8 := S.negative3 g e2 e0 e1 e3 (by omega) S.gap
  have c9 := S.negative3 g e3 e0 e2 e5 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6 e9 e10 e12 e14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (c2.resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((c6.resolve_left (by omega)).resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := (((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := ((((c8.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  omega

theorem cuts5sepx {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n2j n3a n3j n3k n5a n5j n5k n8a n8x n9a n9x n12j n14a n14x n14i n14j : Nat}
    (p0x : 2≤n0x) (p1i : 2≤n1i) (p2j : 2≤n2j) (p3a : 1≤n3a) (p5k : 1≤n5k) (p8a : 1≤n8a) (p9x : 1≤n9x) (p12j : 2≤n12j)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,0,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,0,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,n3j,n3k⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,-1,n5j,n5k⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,0,0,-1⟩=f)
    (e9 : dot a x i j k ⟨n9a,n9x,0,0,-1⟩=f)
    (e12 : dot a x i j k ⟨0,0,-1,n12j,0⟩=r)
    (e14 : dot a x i j k ⟨n14a,n14x,n14i,n14j,-1⟩=r)
    (no0ki : ¬ S.Uses (f+k) i)
    (no0kj : ¬ S.Uses (f+k) j)
    (no1ix : ¬ S.Uses (r+i) x)
    : False := by
  have c0 := S.negative3 g e0 e1 e5 e8 (by omega) S.gap
  have c1 := S.negative3 g e0 e1 e5 e9 (by omega) S.gap
  have c2 := S.negative3 g e1 e5 e14 (z:=⟨0,-1,1,0,0⟩) (t:=i-x) (by simp [dot] <;> omega) (by omega) no1ix
  have c3 := S.negative3 g e2 e1 e12 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c4 := S.negative3 g e8 e0 e14 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c5 := S.negative3 g e9 e0 e8 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c6 := S.negative3 g e12 e14 e2 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  have c7 := S.negative3 g e12 e14 e3 (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by simp [dot] <;> omega) (by omega) no0kj
  have c8 := S.negative3 g e14 e12 e1 e9 (by omega) S.gap
  clear e0 e1 e2 e3 e5 e8 e9 e12 e14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := ((c1.resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (((c2.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (c4.resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := (c5.resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((c6.resolve_left (by omega)).resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := ((((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  omega

theorem cuts5sepj {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n2i n2j n6a n7k n8a n8x n10k : Nat}
    (p0x : 2≤n0x) (p2j : 1≤n2j) (p6a : 2≤n6a) (p7k : 2≤n7k) (p8a : 1≤n8a) (p10k : 2≤n10k)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,0⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,0⟩=f)
    (e7 : dot a x i j k ⟨0,0,0,-1,n7k⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,0,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,0,0,0,n10k⟩=r)
    : False := by
  have c0 := S.negative3 g e0 e8 e10 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c1 := S.negative3 g e6 e7 e8 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c2 := S.negative3 g e8 e0 e2 e6 (by omega) S.gap
  clear e0 e2 e6 e7 e8 e10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

theorem cuts6sepia {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n4a n5j n7a n7k n8a n8i n10i n11a n11i n11j n11k : Nat}
    (p0x : 2≤n0x) (p4a : 2≤n4a) (p5j : 2≤n5j) (p7k : 1≤n7k) (p8a : 1≤n8a) (p10i : 2≤n10i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,0,0⟩=f)
    (e5 : dot a x i j k ⟨0,0,-1,n5j,0⟩=f)
    (e7 : dot a x i j k ⟨n7a,0,0,-1,n7k⟩=f)
    (e8 : dot a x i j k ⟨n8a,0,n8i,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,0,n10i,0,0⟩=r)
    (e11 : dot a x i j k ⟨n11a,-1,n11i,n11j,n11k⟩=r)
    (no0ix : ¬ S.Uses (f+i) x)
    (no1ax : ¬ S.Uses (r+a) x)
    : False := by
  have c0 := S.negative3 g e4 e0 e11 (z:=⟨1,-1,0,0,0⟩) (t:=a-x) (by simp [dot] <;> omega) (by omega) no1ax
  have c1 := S.negative3 g e4 e5 e7 e8 (by omega) S.gap
  have c2 := S.negative3 g e5 e0 e11 (z:=⟨1,-1,0,0,0⟩) (t:=a-x) (by simp [dot] <;> omega) (by omega) no1ax
  have c3 := S.negative3 g e8 e4 e10 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c4 := S.negative3 g e10 e11 e0 (z:=⟨0,-1,1,0,0⟩) (t:=i-x) (by simp [dot] <;> omega) (by omega) no0ix
  have c5 := S.negative3 g e10 e11 e0 e8 (by omega) S.gap
  have c6 := S.negative3 g e11 e10 e4 e5 (by omega) S.gap
  clear e0 e4 e5 e7 e8 e10 e11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := ((((c2.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := (((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  omega

theorem cuts6sepix {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n3i n3j n3k n4a n5j n7a n7k n8a n8i n10x n10i n10j n10k n11i : Nat}
    (p3k : 1≤n3k) (p4a : 2≤n4a) (p5j : 2≤n5j) (p7k : 1≤n7k) (p8a : 1≤n8a) (p11i : 2≤n11i)
    (e3 : dot a x i j k ⟨0,-1,n3i,n3j,n3k⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,0,0⟩=f)
    (e5 : dot a x i j k ⟨0,0,-1,n5j,0⟩=f)
    (e7 : dot a x i j k ⟨n7a,0,0,-1,n7k⟩=f)
    (e8 : dot a x i j k ⟨n8a,0,n8i,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,n10x,n10i,n10j,n10k⟩=r)
    (e11 : dot a x i j k ⟨0,-1,n11i,0,0⟩=r)
    (no1xa : ¬ S.Uses (r+x) a)
    : False := by
  have c0 := S.negative3 g e4 e5 e7 e8 (by omega) S.gap
  have c1 := S.negative3 g e8 e4 e11 (z:=⟨-1,1,0,0,0⟩) (t:=x-a) (by simp [dot] <;> omega) (by omega) no1xa
  have c2 := S.negative3 g e11 e10 e3 e8 (by omega) S.gap
  clear e3 e4 e5 e7 e8 e10 e11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

theorem cuts6sepij {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n1k n4a n5j n6a n6k n7a n7k n8a n8i n10x n10i n10j n10k n13i : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p4a : 2≤n4a) (p5j : 2≤n5j) (p6a : 1≤n6a) (p7k : 1≤n7k) (p8a : 1≤n8a) (p13i : 2≤n13i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,n1k⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,0,0⟩=f)
    (e5 : dot a x i j k ⟨0,0,-1,n5j,0⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e7 : dot a x i j k ⟨n7a,0,0,-1,n7k⟩=f)
    (e8 : dot a x i j k ⟨n8a,0,n8i,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,n10x,n10i,n10j,n10k⟩=r)
    (e13 : dot a x i j k ⟨0,0,n13i,-1,0⟩=r)
    (no1ja : ¬ S.Uses (r+j) a)
    : False := by
  have c0 := S.negative3 g e4 e5 e6 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c1 := S.negative3 g e4 e5 e7 e8 (by omega) S.gap
  have c2 := S.negative3 g e6 e0 e1 e4 (by omega) S.gap
  have c3 := S.negative3 g e8 e4 e13 (z:=⟨-1,0,0,1,0⟩) (t:=j-a) (by simp [dot] <;> omega) (by omega) no1ja
  have c4 := S.negative3 g e13 e10 e6 e8 (by omega) S.gap
  clear e0 e1 e4 e5 e6 e7 e8 e10 e13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := ((((c2.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := (((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  omega

theorem cuts6sepik {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n3i n3j n3k n4a n8a n8i n10x n10i n10j n10k n14i : Nat}
    (p0x : 2≤n0x) (p3k : 1≤n3k) (p4a : 2≤n4a) (p8a : 1≤n8a) (p14i : 2≤n14i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e3 : dot a x i j k ⟨0,-1,n3i,n3j,n3k⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,0,0⟩=f)
    (e8 : dot a x i j k ⟨n8a,0,n8i,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,n10x,n10i,n10j,n10k⟩=r)
    (e14 : dot a x i j k ⟨0,0,n14i,0,-1⟩=r)
    : False := by
  have c0 := S.negative3 g e4 e0 e3 e8 (by omega) S.gap
  have c1 := S.negative3 g e8 e4 e14 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c2 := S.negative3 g e14 e10 e8 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  clear e0 e3 e4 e8 e10 e14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

theorem cuts6sepja {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n2i n2j n2k n4a n4j n6a n7k n8a n8i n10j n11a n11i n11j n11k : Nat}
    (p0x : 2≤n0x) (p2j : 1≤n2j) (p4a : 1≤n4a) (p6a : 2≤n6a) (p7k : 2≤n7k) (p8a : 1≤n8a) (p10j : 2≤n10j)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,n2k⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,0⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,0⟩=f)
    (e7 : dot a x i j k ⟨0,0,0,-1,n7k⟩=f)
    (e8 : dot a x i j k ⟨n8a,0,n8i,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,0,0,n10j,0⟩=r)
    (e11 : dot a x i j k ⟨n11a,-1,n11i,n11j,n11k⟩=r)
    (no0aj : ¬ S.Uses (f+a) j)
    (no0ik : ¬ S.Uses (f+i) k)
    : False := by
  have c0 := S.negative3 g e6 e4 e7 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c1 := S.negative3 g e6 e7 e8 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c2 := S.negative3 g e7 e0 e2 (z:=⟨1,0,0,-1,0⟩) (t:=a-j) (by simp [dot] <;> omega) (by omega) no0aj
  have c3 := S.negative3 g e8 e0 e2 e6 (by omega) S.gap
  have c4 := S.negative3 g e10 e11 e0 e2 (by omega) S.gap
  have c5 := S.negative3 g e2 e4 e7 e8 (by omega) S.gap
  have c6 := S.negative3 g e4 e6 e10 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  clear e0 e2 e4 e6 e7 e8 e10 e11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := ((((c2.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := (((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  omega

theorem cuts6sepjx {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n1i n1j n1k n4a n4j n6a n7k n10x n10i n10j n10k n11j : Nat}
    (p1i : 1≤n1i) (p4a : 1≤n4a) (p6a : 2≤n6a) (p7k : 2≤n7k) (p11j : 2≤n11j)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,n1k⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,0⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,0⟩=f)
    (e7 : dot a x i j k ⟨0,0,0,-1,n7k⟩=f)
    (e10 : dot a x i j k ⟨-1,n10x,n10i,n10j,n10k⟩=r)
    (e11 : dot a x i j k ⟨0,-1,0,n11j,0⟩=r)
    (no0ik : ¬ S.Uses (f+i) k)
    (no1xa : ¬ S.Uses (r+x) a)
    : False := by
  have c0 := S.negative3 g e6 e4 e7 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c1 := S.negative3 g e11 e10 e1 e4 (by omega) S.gap
  have c2 := S.negative3 g e4 e6 e11 (z:=⟨-1,1,0,0,0⟩) (t:=x-a) (by simp [dot] <;> omega) (by omega) no1xa
  clear e1 e4 e6 e7 e10 e11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := ((((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

theorem cuts6sepji {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n1k n4a n4j n6a n10x n10i n10j n10k n12j : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p4a : 1≤n4a) (p6a : 2≤n6a) (p12j : 2≤n12j)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,n1k⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,0⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,0⟩=f)
    (e10 : dot a x i j k ⟨-1,n10x,n10i,n10j,n10k⟩=r)
    (e12 : dot a x i j k ⟨0,0,-1,n12j,0⟩=r)
    : False := by
  have c0 := S.negative3 g e6 e0 e1 e4 (by omega) S.gap
  have c1 := S.negative3 g e12 e10 e4 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c2 := S.negative3 g e4 e6 e12 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  clear e0 e1 e4 e6 e10 e12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := ((((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

theorem cuts6sepjk {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n4a n4j n6a n7k n10x n10i n10j n10k n14j : Nat}
    (p4a : 1≤n4a) (p6a : 2≤n6a) (p7k : 2≤n7k) (p14j : 2≤n14j)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,0⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,0⟩=f)
    (e7 : dot a x i j k ⟨0,0,0,-1,n7k⟩=f)
    (e10 : dot a x i j k ⟨-1,n10x,n10i,n10j,n10k⟩=r)
    (e14 : dot a x i j k ⟨0,0,0,n14j,-1⟩=r)
    (no0ik : ¬ S.Uses (f+i) k)
    (no1ka : ¬ S.Uses (r+k) a)
    : False := by
  have c0 := S.negative3 g e6 e4 e7 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c1 := S.negative3 g e14 e10 e4 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c2 := S.negative3 g e4 e6 e14 (z:=⟨-1,0,0,0,1⟩) (t:=k-a) (by simp [dot] <;> omega) (by omega) no1ka
  clear e4 e6 e7 e10 e14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := ((((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

theorem cuts6sepka {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n5a n5j n6a n6k n8a n9i n10k n11a n11i n11j n11k : Nat}
    (p0x : 2≤n0x) (p5j : 1≤n5j) (p6a : 1≤n6a) (p8a : 2≤n8a) (p9i : 2≤n9i) (p10k : 2≤n10k)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,-1,n5j,0⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e8 : dot a x i j k ⟨n8a,0,0,0,-1⟩=f)
    (e9 : dot a x i j k ⟨0,0,n9i,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,0,0,0,n10k⟩=r)
    (e11 : dot a x i j k ⟨n11a,-1,n11i,n11j,n11k⟩=r)
    (no0ik : ¬ S.Uses (f+i) k)
    (no0kx : ¬ S.Uses (f+k) x)
    (no1ax : ¬ S.Uses (r+a) x)
    : False := by
  have c0 := S.negative3 g e8 e0 e11 (z:=⟨1,-1,0,0,0⟩) (t:=a-x) (by simp [dot] <;> omega) (by omega) no1ax
  have c1 := S.negative3 g e8 e5 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c2 := S.negative3 g e9 e0 e11 (z:=⟨1,-1,0,0,0⟩) (t:=a-x) (by simp [dot] <;> omega) (by omega) no1ax
  have c3 := S.negative3 g e10 e11 e0 (z:=⟨0,-1,0,0,1⟩) (t:=k-x) (by simp [dot] <;> omega) (by omega) no0kx
  have c4 := S.negative3 g e11 e10 e8 e9 (by omega) S.gap
  have c5 := S.negative3 g e6 e8 e10 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c6 := S.negative3 g e10 e11 e0 e6 (by omega) S.gap
  clear e0 e5 e6 e8 e9 e10 e11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (((c2.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  omega

theorem cuts6sepkx {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n2i n2j n2k n5a n5j n6a n6k n8a n10x n10i n10j n10k n11k : Nat}
    (p2j : 1≤n2j) (p5j : 1≤n5j) (p6a : 1≤n6a) (p8a : 2≤n8a) (p11k : 2≤n11k)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,n2k⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,-1,n5j,0⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e8 : dot a x i j k ⟨n8a,0,0,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,n10x,n10i,n10j,n10k⟩=r)
    (e11 : dot a x i j k ⟨0,-1,0,0,n11k⟩=r)
    (no0ik : ¬ S.Uses (f+i) k)
    (no1xa : ¬ S.Uses (r+x) a)
    : False := by
  have c0 := S.negative3 g e8 e5 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c1 := S.negative3 g e11 e10 e2 e6 (by omega) S.gap
  have c2 := S.negative3 g e6 e8 e11 (z:=⟨-1,1,0,0,0⟩) (t:=x-a) (by simp [dot] <;> omega) (by omega) no1xa
  clear e2 e5 e6 e8 e10 e11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := ((((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

theorem cuts6sepki {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n5a n5j n6a n6k n8a n10x n10i n10j n10k n12k : Nat}
    (p5j : 1≤n5j) (p6a : 1≤n6a) (p8a : 2≤n8a) (p12k : 2≤n12k)
    (e5 : dot a x i j k ⟨n5a,0,-1,n5j,0⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e8 : dot a x i j k ⟨n8a,0,0,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,n10x,n10i,n10j,n10k⟩=r)
    (e12 : dot a x i j k ⟨0,0,-1,0,n12k⟩=r)
    (no0ik : ¬ S.Uses (f+i) k)
    (no1ia : ¬ S.Uses (r+i) a)
    : False := by
  have c0 := S.negative3 g e8 e5 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c1 := S.negative3 g e12 e10 e5 e6 (by omega) S.gap
  have c2 := S.negative3 g e6 e8 e12 (z:=⟨-1,0,1,0,0⟩) (t:=i-a) (by simp [dot] <;> omega) (by omega) no1ia
  clear e5 e6 e8 e10 e12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := ((((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

theorem cuts6sepkj {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n2i n2j n2k n6a n6k n8a n10x n10i n10j n10k n13k : Nat}
    (p0x : 2≤n0x) (p2j : 1≤n2j) (p6a : 1≤n6a) (p8a : 2≤n8a) (p13k : 2≤n13k)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,n2k⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e8 : dot a x i j k ⟨n8a,0,0,0,-1⟩=f)
    (e10 : dot a x i j k ⟨-1,n10x,n10i,n10j,n10k⟩=r)
    (e13 : dot a x i j k ⟨0,0,0,-1,n13k⟩=r)
    : False := by
  have c0 := S.negative3 g e8 e0 e2 e6 (by omega) S.gap
  have c1 := S.negative3 g e13 e10 e6 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c2 := S.negative3 g e6 e8 e13 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  clear e0 e2 e6 e8 e10 e13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := (c0.resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := ((((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

end P20.NS
