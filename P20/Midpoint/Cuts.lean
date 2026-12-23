module

public import P20.Midpoint.Words

@[expose] public section

namespace P20.NS
-- A uniform interface is used for the reflection pair and the three gaps.
set_option linter.unusedVariables false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable (S : NS)

theorem cuts3Cx {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4x n4i n5a n5i n6x n6i n6j n6k n7k : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4x : 1≤n4x) (p4i : 1≤n4i) (p5a : 1≤n5a) (p7k : 2≤n7k)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨0,n4x,n4i,0,-1⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,n5i,0,-1⟩=f)
    (e6 : dot a x i j k ⟨-1,n6x,n6i,n6j,n6k⟩=r)
    (e7 : dot a x i j k ⟨0,-1,0,0,n7k⟩=r)
    (no1xa : ¬ S.Uses (r+x) a)
    : False := by
  have c0 := S.negative3 g e0 e2 e3 e4 (by omega) S.gap
  have c1 := S.negative3 g e4 e0 e1 e5 (by omega) S.gap
  have c2 := S.negative3 g e5 e1 e3 e4 (by omega) S.gap
  have c3 := S.negative3 g e7 e6 e1 e3 (by omega) S.gap
  have c4 := S.negative3 g e3 e5 e7 (z:=⟨-1,1,0,0,0⟩) (t:=x-a) (by simp [dot] <;> omega) (by omega) no1xa
  clear e0 e1 e2 e3 e4 e5 e6 e7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (c2.resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  omega

theorem cuts3Ci {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4x n4i n5a n5i n6x n6i n6j n6k n8k : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4x : 1≤n4x) (p4i : 1≤n4i) (p5a : 1≤n5a) (p8k : 2≤n8k)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨0,n4x,n4i,0,-1⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,n5i,0,-1⟩=f)
    (e6 : dot a x i j k ⟨-1,n6x,n6i,n6j,n6k⟩=r)
    (e8 : dot a x i j k ⟨0,0,-1,0,n8k⟩=r)
    (no1ia : ¬ S.Uses (r+i) a)
    : False := by
  have c0 := S.negative3 g e0 e2 e3 e4 (by omega) S.gap
  have c1 := S.negative3 g e4 e0 e1 e5 (by omega) S.gap
  have c2 := S.negative3 g e5 e1 e3 e4 (by omega) S.gap
  have c3 := S.negative3 g e8 e6 e2 e3 (by omega) S.gap
  have c4 := S.negative3 g e3 e5 e8 (z:=⟨-1,0,1,0,0⟩) (t:=i-a) (by simp [dot] <;> omega) (by omega) no1ia
  clear e0 e1 e2 e3 e4 e5 e6 e8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (c2.resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  omega

theorem cuts3Cj {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4x n4i n5a n5i n6x n6i n6j n6k n9k : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4x : 1≤n4x) (p4i : 1≤n4i) (p5a : 1≤n5a) (p9k : 2≤n9k)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨0,n4x,n4i,0,-1⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,n5i,0,-1⟩=f)
    (e6 : dot a x i j k ⟨-1,n6x,n6i,n6j,n6k⟩=r)
    (e9 : dot a x i j k ⟨0,0,0,-1,n9k⟩=r)
    : False := by
  have c0 := S.negative3 g e0 e2 e3 e4 (by omega) S.gap
  have c1 := S.negative3 g e4 e0 e1 e5 (by omega) S.gap
  have c2 := S.negative3 g e5 e1 e3 e4 (by omega) S.gap
  have c3 := S.negative3 g e9 e6 e3 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c4 := S.negative3 g e3 e5 e9 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  clear e0 e1 e2 e3 e4 e5 e6 e9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (c2.resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  omega

theorem cuts3C2kx {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4x n4i n5a n5i n6k n7a n7i n7j n7k n8a n8x n8j n8k n11x n11i n11j n11k n12a n12i n12j n12k n15x n15i n15j : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4x : 1≤n4x) (p4i : 1≤n4i) (p5a : 1≤n5a) (p6k : 2≤n6k) (p15x : 1≤n15x)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨0,n4x,n4i,0,-1⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,n5i,0,-1⟩=f)
    (e6 : dot a x i j k ⟨-1,0,0,0,n6k⟩=r)
    (e7 : dot a x i j k ⟨n7a,-1,n7i,n7j,n7k⟩=r)
    (e8 : dot a x i j k ⟨n8a,n8x,-1,n8j,n8k⟩=r)
    (e11 : dot a x i j k ⟨-1,n11x,n11i,n11j,n11k⟩=s)
    (e12 : dot a x i j k ⟨n12a,-1,n12i,n12j,n12k⟩=s)
    (e15 : dot a x i j k ⟨0,n15x,n15i,n15j,-1⟩=s)
    (no0ix : ¬ S.Uses (f+i) x)
    (no1ax : ¬ S.Uses (r+a) x)
    : False := by
  have c0 := S.negative3 g e0 e1 e8 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c1 := S.negative3 g e0 e4 e6 e15 (by omega) S.gap
  have c2 := S.negative3 g e4 e0 e1 e5 (by omega) S.gap
  have c3 := S.negative3 g e4 e0 e7 (z:=⟨1,-1,0,0,0⟩) (t:=a-x) (by simp [dot] <;> omega) (by omega) no1ax
  have c4 := S.negative3 g e5 e1 e3 e4 (by omega) S.gap
  have c5 := S.negative3 g e5 e2 e2 e4 (by omega) S.gap
  have c6 := S.negative3 g e5 e4 e7 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c7 := S.negative3 g e5 e4 e8 (z:=⟨1,-1,0,0,0⟩) (t:=a-x) (by simp [dot] <;> omega) (by omega) no1ax
  have c8 := S.negative3 g e6 e7 e0 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c9 := S.negative3 g e6 e8 e0 (z:=⟨0,-1,1,0,0⟩) (t:=i-x) (by simp [dot] <;> omega) (by omega) no0ix
  have c10 := S.negative3 g e8 e6 e0 e5 (by omega) S.gap
  have c11 := S.negative3 g e1 e2 e3 e4 (by omega) S.gap
  have c12 := S.negative3 g e2 e5 e6 e11 (by omega) S.gap
  have c13 := S.negative3 g e3 e5 e6 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c14 := S.negative3 g e6 e7 e0 e3 (by omega) S.gap
  have c15 := S.negative3 g e6 e8 e1 e3 (by omega) S.gap
  have c16 := S.negative3 g e7 e6 e4 e5 (by omega) S.gap
  have c17 := S.negative3 g e7 e8 e3 e4 (by omega) S.gap
  have c18 := S.negative3 g e8 e7 e0 e1 (by omega) S.gap
  have c19 := S.negative3 g e1 e3 e8 e11 (by omega) S.gap
  have c20 := S.negative3 g e2 e5 e8 e11 (by omega) S.gap
  have c21 := S.negative3 g e6 e7 e7 e11 (by omega) S.gap
  have c22 := S.negative3 g e11 e12 e0 e1 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e11 e12 e15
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
  have v3 := (((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (c4.resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := (c5.resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := (c6.resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := (c7.resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := ((((c8.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  have v9 := ((((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
  have v10 := ((((c10.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c11
  have v11 := ((((c11.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c12
  have v12 := ((((c12.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c13
  have v13 := ((((c13.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c14
  have v14 := ((((c14.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c15
  have v15 := ((c15.resolve_left (by omega)).resolve_right (by omega))
  clear c15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c16
  have v16 := ((((c16.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c16
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c17
  have v17 := (c17.resolve_right (by omega))
  clear c17
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c18
  have v18 := ((((c18.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c18
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c19
  have v19 := (((c19.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c19
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c20
  have v20 := ((((c20.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c20
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c21
  have v21 := ((c21.resolve_left (by omega)).resolve_right (by omega))
  clear c21
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c22
  omega

theorem cuts3C2kj {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4x n4i n5a n5i n6k n7a n7i n7j n7k n9a n9x n9i n9k n10a n10x n10i n10j n11x n11i n11j n11k n15x n15i n15j : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4x : 1≤n4x) (p4i : 1≤n4i) (p5a : 1≤n5a) (p6k : 2≤n6k) (p15j : 1≤n15j)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨0,n4x,n4i,0,-1⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,n5i,0,-1⟩=f)
    (e6 : dot a x i j k ⟨-1,0,0,0,n6k⟩=r)
    (e7 : dot a x i j k ⟨n7a,-1,n7i,n7j,n7k⟩=r)
    (e9 : dot a x i j k ⟨n9a,n9x,n9i,-1,n9k⟩=r)
    (e10 : dot a x i j k ⟨n10a,n10x,n10i,n10j,-1⟩=r)
    (e11 : dot a x i j k ⟨-1,n11x,n11i,n11j,n11k⟩=s)
    (e15 : dot a x i j k ⟨0,n15x,n15i,n15j,-1⟩=s)
    (no0jx : ¬ S.Uses (f+j) x)
    (no0kj : ¬ S.Uses (f+k) j)
    (no1ax : ¬ S.Uses (r+a) x)
    : False := by
  have c0 := S.negative3 g e0 e2 e3 e4 (by omega) S.gap
  have c1 := S.negative3 g e4 e0 e1 e5 (by omega) S.gap
  have c2 := S.negative3 g e4 e0 e10 (z:=⟨1,-1,0,0,0⟩) (t:=a-x) (by simp [dot] <;> omega) (by omega) no1ax
  have c3 := S.negative3 g e5 e2 e3 e4 (by omega) S.gap
  have c4 := S.negative3 g e5 e4 e7 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c5 := S.negative3 g e6 e7 e0 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c6 := S.negative3 g e6 e9 e0 (z:=⟨0,-1,0,1,0⟩) (t:=j-x) (by simp [dot] <;> omega) (by omega) no0jx
  have c7 := S.negative3 g e1 e2 e3 e4 (by omega) S.gap
  have c8 := S.negative3 g e2 e5 e6 e15 (by omega) S.gap
  have c9 := S.negative3 g e3 e5 e6 e11 (by omega) S.gap
  have c10 := S.negative3 g e6 e7 e0 e3 (by omega) S.gap
  have c11 := S.negative3 g e6 e9 e1 e3 (by omega) S.gap
  have c12 := S.negative3 g e6 e9 e2 e3 (by omega) S.gap
  have c13 := S.negative3 g e6 e10 e3 (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by simp [dot] <;> omega) (by omega) no0kj
  have c14 := S.negative3 g e7 e6 e1 e5 (by omega) S.gap
  have c15 := S.negative3 g e9 e6 e3 e5 (by omega) S.gap
  have c16 := S.negative3 g e9 e6 e10 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c17 := S.negative3 g e10 e9 e1 e4 (by omega) S.gap
  have c18 := S.negative3 g e1 e2 e7 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c19 := S.negative3 g e2 e1 e9 e11 (by omega) S.gap
  have c20 := S.negative3 g e4 e2 e10 e11 (by omega) S.gap
  have c21 := S.negative3 g e5 e4 e9 e11 (by omega) S.gap
  have c22 := S.negative3 g e11 e15 e3 e4 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6 e7 e9 e10 e11 e15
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
  have v3 := (c3.resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (c4.resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := ((((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := ((((c8.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  have v9 := ((((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
  have v10 := ((((c10.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c11
  have v11 := ((c11.resolve_left (by omega)).resolve_right (by omega))
  clear c11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c12
  have v12 := (((c12.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c13
  have v13 := ((((c13.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c14
  have v14 := (((c14.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c15
  have v15 := (c15.resolve_right (by omega))
  clear c15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c16
  have v16 := (c16.resolve_right (by omega))
  clear c16
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c17
  have v17 := ((c17.resolve_left (by omega)).resolve_right (by omega))
  clear c17
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c18
  have v18 := ((((c18.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c18
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c19
  have v19 := ((c19.resolve_left (by omega)).resolve_right (by omega))
  clear c19
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c20
  have v20 := (((c20.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c20
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c21
  have v21 := ((((c21.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c21
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c22
  omega

theorem cuts3C1ia {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n3a n3k n4x n4i n8a n8x n8j n12a n12i n12j n12k n15i : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4x : 1≤n4x) (p4i : 1≤n4i) (p8a : 1≤n8a) (p15i : 2≤n15i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨0,n4x,n4i,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,-1,n8j,0⟩=r)
    (e12 : dot a x i j k ⟨n12a,-1,n12i,n12j,n12k⟩=s)
    (e15 : dot a x i j k ⟨0,0,n15i,0,-1⟩=s)
    : False := by
  have c0 := S.negative3 g e0 e1 e3 e4 (by omega) S.gap
  have c1 := S.negative3 g e4 e0 e8 e15 (by omega) S.gap
  have c2 := S.negative3 g e15 e12 e4 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  clear e0 e1 e3 e4 e8 e12 e15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

theorem cuts3C1ix {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4x n4i n6k n8a n8x n8j n11x n11i n11j n11k n15i : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4x : 1≤n4x) (p4i : 1≤n4i) (p6k : 2≤n6k) (p8x : 1≤n8x) (p15i : 2≤n15i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨0,n4x,n4i,0,-1⟩=f)
    (e6 : dot a x i j k ⟨-1,0,0,0,n6k⟩=r)
    (e8 : dot a x i j k ⟨n8a,n8x,-1,n8j,0⟩=r)
    (e11 : dot a x i j k ⟨-1,n11x,n11i,n11j,n11k⟩=s)
    (e15 : dot a x i j k ⟨0,0,n15i,0,-1⟩=s)
    (no0aj : ¬ S.Uses (f+a) j)
    (no0xk : ¬ S.Uses (f+x) k)
    (no1ik : ¬ S.Uses (r+i) k)
    : False := by
  have c0 := S.negative3 g e0 e2 e3 e4 (by omega) S.gap
  have c1 := S.negative3 g e4 e0 e1 (z:=⟨1,0,0,-1,0⟩) (t:=a-j) (by simp [dot] <;> omega) (by omega) no0aj
  have c2 := S.negative3 g e6 e8 e1 e3 (by omega) S.gap
  have c3 := S.negative3 g e15 e11 e2 e4 (by omega) S.gap
  have c4 := S.negative3 g e1 e2 e6 e15 (by omega) S.gap
  have c5 := S.negative3 g e2 e1 e3 (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) no0xk
  have c6 := S.negative3 g e3 e2 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no1ik
  clear e0 e1 e2 e3 e4 e6 e8 e11 e15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (((c1.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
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
  have v5 := (c5.resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  omega

theorem cuts3C2ix {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4x n4i n6k n7a n7i n7j n7k n11x n11i n11j n11k n13a n13x n13j n13k n15i : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4x : 1≤n4x) (p4i : 1≤n4i) (p6k : 2≤n6k) (p13x : 1≤n13x) (p15i : 2≤n15i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨0,n4x,n4i,0,-1⟩=f)
    (e6 : dot a x i j k ⟨-1,0,0,0,n6k⟩=r)
    (e7 : dot a x i j k ⟨n7a,-1,n7i,n7j,n7k⟩=r)
    (e11 : dot a x i j k ⟨-1,n11x,n11i,n11j,n11k⟩=s)
    (e13 : dot a x i j k ⟨n13a,n13x,-1,n13j,n13k⟩=s)
    (e15 : dot a x i j k ⟨0,0,n15i,0,-1⟩=s)
    (no0aj : ¬ S.Uses (f+a) j)
    (no0xk : ¬ S.Uses (f+x) k)
    (no1ax : ¬ S.Uses (r+a) x)
    (no1ik : ¬ S.Uses (r+i) k)
    : False := by
  have c0 := S.negative3 g e0 e4 e6 e13 (by omega) S.gap
  have c1 := S.negative3 g e4 e0 e1 (z:=⟨1,0,0,-1,0⟩) (t:=a-j) (by simp [dot] <;> omega) (by omega) no0aj
  have c2 := S.negative3 g e4 e0 e7 (z:=⟨1,-1,0,0,0⟩) (t:=a-x) (by simp [dot] <;> omega) (by omega) no1ax
  have c3 := S.negative3 g e6 e7 e0 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c4 := S.negative3 g e15 e11 e2 e4 (by omega) S.gap
  have c5 := S.negative3 g e1 e2 e6 e15 (by omega) S.gap
  have c6 := S.negative3 g e2 e1 e3 (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) no0xk
  have c7 := S.negative3 g e3 e2 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no1ik
  have c8 := S.negative3 g e4 e0 e7 e15 (by omega) S.gap
  have c9 := S.negative3 g e6 e7 e0 e3 (by omega) S.gap
  have c10 := S.negative3 g e7 e6 e2 e4 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e6 e7 e11 e13 e15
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
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := (c6.resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := ((((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := (c8.resolve_right (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  have v9 := ((((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
  omega

theorem cuts3C2ij {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4x n4i n5a n5i n6k n8j n9a n9x n9i n9k n11x n11i n11j n11k n13a n13x n13j n13k n15i : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4x : 1≤n4x) (p4i : 1≤n4i) (p5a : 1≤n5a) (p6k : 2≤n6k) (p8j : 2≤n8j) (p13j : 1≤n13j) (p15i : 2≤n15i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨0,n4x,n4i,0,-1⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,n5i,0,-1⟩=f)
    (e6 : dot a x i j k ⟨-1,0,0,0,n6k⟩=r)
    (e8 : dot a x i j k ⟨0,0,-1,n8j,0⟩=r)
    (e9 : dot a x i j k ⟨n9a,n9x,n9i,-1,n9k⟩=r)
    (e11 : dot a x i j k ⟨-1,n11x,n11i,n11j,n11k⟩=s)
    (e13 : dot a x i j k ⟨n13a,n13x,-1,n13j,n13k⟩=s)
    (e15 : dot a x i j k ⟨0,0,n15i,0,-1⟩=s)
    (no0xk : ¬ S.Uses (f+x) k)
    (no1ia : ¬ S.Uses (r+i) a)
    (no1ik : ¬ S.Uses (r+i) k)
    : False := by
  have c0 := S.negative3 g e0 e1 e9 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c1 := S.negative3 g e0 e2 e3 e4 (by omega) S.gap
  have c2 := S.negative3 g e4 e0 e1 e5 (by omega) S.gap
  have c3 := S.negative3 g e5 e1 e2 e4 (by omega) S.gap
  have c4 := S.negative3 g e6 e8 e9 (z:=⟨-1,0,1,0,0⟩) (t:=i-a) (by simp [dot] <;> omega) (by omega) no1ia
  have c5 := S.negative3 g e15 e11 e2 e4 (by omega) S.gap
  have c6 := S.negative3 g e1 e2 e6 e15 (by omega) S.gap
  have c7 := S.negative3 g e2 e1 e3 (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) no0xk
  have c8 := S.negative3 g e2 e5 e6 e13 (by omega) S.gap
  have c9 := S.negative3 g e3 e2 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no1ik
  have c10 := S.negative3 g e5 e2 e9 e15 (by omega) S.gap
  have c11 := S.negative3 g e6 e9 e2 e3 (by omega) S.gap
  have c12 := S.negative3 g e9 e6 e0 e5 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6 e8 e9 e11 e13 e15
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
  have v3 := (c3.resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := (((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := (c7.resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := ((((c8.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  have v9 := ((((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
  have v10 := (c10.resolve_right (by omega))
  clear c10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c11
  have v11 := (((c11.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c12
  omega

theorem cuts3C2ik {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4x n4i n5a n5i n6k n7a n7i n7j n7k n8j n9a n9x n9i n9k n11x n11i n11j n11k n13a n13x n13j n13k n15i : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4x : 1≤n4x) (p4i : 1≤n4i) (p5a : 1≤n5a) (p6k : 2≤n6k) (p8j : 2≤n8j) (p13k : 1≤n13k) (p15i : 2≤n15i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨0,n4x,n4i,0,-1⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,n5i,0,-1⟩=f)
    (e6 : dot a x i j k ⟨-1,0,0,0,n6k⟩=r)
    (e7 : dot a x i j k ⟨n7a,-1,n7i,n7j,n7k⟩=r)
    (e8 : dot a x i j k ⟨0,0,-1,n8j,0⟩=r)
    (e9 : dot a x i j k ⟨n9a,n9x,n9i,-1,n9k⟩=r)
    (e11 : dot a x i j k ⟨-1,n11x,n11i,n11j,n11k⟩=s)
    (e13 : dot a x i j k ⟨n13a,n13x,-1,n13j,n13k⟩=s)
    (e15 : dot a x i j k ⟨0,0,n15i,0,-1⟩=s)
    (no0ik : ¬ S.Uses (f+i) k)
    (no0xk : ¬ S.Uses (f+x) k)
    (no1ai : ¬ S.Uses (r+a) i)
    (no1ia : ¬ S.Uses (r+i) a)
    (no1ik : ¬ S.Uses (r+i) k)
    : False := by
  have c0 := S.negative3 g e0 e2 e3 e4 (by omega) S.gap
  have c1 := S.negative3 g e4 e0 e1 e5 (by omega) S.gap
  have c2 := S.negative3 g e4 e0 e7 (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by simp [dot] <;> omega) (by omega) no1ai
  have c3 := S.negative3 g e5 e0 e2 e4 (by omega) S.gap
  have c4 := S.negative3 g e6 e7 e0 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c5 := S.negative3 g e6 e8 e3 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c6 := S.negative3 g e6 e8 e9 (z:=⟨-1,0,1,0,0⟩) (t:=i-a) (by simp [dot] <;> omega) (by omega) no1ia
  have c7 := S.negative3 g e8 e7 e0 e2 (by omega) S.gap
  have c8 := S.negative3 g e15 e11 e2 e4 (by omega) S.gap
  have c9 := S.negative3 g e1 e3 e8 e15 (by omega) S.gap
  have c10 := S.negative3 g e2 e1 e3 (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) no0xk
  have c11 := S.negative3 g e2 e5 e8 e13 (by omega) S.gap
  have c12 := S.negative3 g e3 e2 e6 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no1ik
  have c13 := S.negative3 g e4 e0 e7 e15 (by omega) S.gap
  have c14 := S.negative3 g e4 e1 e9 e15 (by omega) S.gap
  have c15 := S.negative3 g e5 e2 e9 (z:=⟨-1,0,1,0,0⟩) (t:=i-a) (by simp [dot] <;> omega) (by omega) no1ia
  have c16 := S.negative3 g e7 e9 e1 e3 (by omega) S.gap
  have c17 := S.negative3 g e9 e6 e0 e5 (by omega) S.gap
  have c18 := S.negative3 g e9 e6 e2 e4 (by omega) S.gap
  have c19 := S.negative3 g e9 e6 e4 e5 (by omega) S.gap
  have c20 := S.negative3 g e3 e0 e9 e13 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e13 e15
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
  have v3 := (c3.resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := ((((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := (((c8.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  have v9 := ((((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
  have v10 := (c10.resolve_right (by omega))
  clear c10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c11
  have v11 := (((c11.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c12
  have v12 := ((((c12.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c13
  have v13 := (c13.resolve_right (by omega))
  clear c13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c14
  have v14 := ((c14.resolve_left (by omega)).resolve_right (by omega))
  clear c14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c15
  have v15 := (c15.resolve_right (by omega))
  clear c15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c16
  have v16 := (((c16.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c16
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c17
  have v17 := (((c17.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c17
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c18
  have v18 := (c18.resolve_right (by omega))
  clear c18
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c19
  have v19 := ((((c19.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c19
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c20
  omega

theorem cuts3Bia {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4a n4x n5i n6a n6i n6j n6k : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4a : 1≤n4a) (p4x : 1≤n4x) (p5i : 2≤n5i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨n4a,n4x,0,0,-1⟩=f)
    (e5 : dot a x i j k ⟨-1,0,n5i,0,0⟩=r)
    (e6 : dot a x i j k ⟨n6a,-1,n6i,n6j,n6k⟩=r)
    (no0ik : ¬ S.Uses (f+i) k)
    : False := by
  have c0 := S.negative3 g e0 e1 e3 e4 (by omega) S.gap
  have c1 := S.negative3 g e4 e0 e2 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c2 := S.negative3 g e5 e6 e0 e1 (by omega) S.gap
  have c3 := S.negative3 g e1 e2 e5 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c4 := S.negative3 g e2 e1 e3 e4 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (((c2.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  omega

theorem cuts3Bix {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4a n4x n5x n5i n5j n5k n6i : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4a : 1≤n4a) (p4x : 1≤n4x) (p6i : 2≤n6i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨n4a,n4x,0,0,-1⟩=f)
    (e5 : dot a x i j k ⟨-1,n5x,n5i,n5j,n5k⟩=r)
    (e6 : dot a x i j k ⟨0,-1,n6i,0,0⟩=r)
    (no0aj : ¬ S.Uses (f+a) j)
    (no0ik : ¬ S.Uses (f+i) k)
    : False := by
  have c0 := S.negative3 g e0 e1 e3 e4 (by omega) S.gap
  have c1 := S.negative3 g e4 e0 e2 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c2 := S.negative3 g e6 e5 e1 (z:=⟨1,0,0,-1,0⟩) (t:=a-j) (by simp [dot] <;> omega) (by omega) no0aj
  have c3 := S.negative3 g e1 e2 e6 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c4 := S.negative3 g e2 e1 e3 e4 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (((c2.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  omega

theorem cuts3Bij {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4a n4x n5x n5i n5j n5k n6a n6i n6j n6k n8i n9a n9x n9i n9j : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4a : 1≤n4a) (p4x : 1≤n4x) (p8i : 2≤n8i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨n4a,n4x,0,0,-1⟩=f)
    (e5 : dot a x i j k ⟨-1,n5x,n5i,n5j,n5k⟩=r)
    (e6 : dot a x i j k ⟨n6a,-1,n6i,n6j,n6k⟩=r)
    (e8 : dot a x i j k ⟨0,0,n8i,-1,0⟩=r)
    (e9 : dot a x i j k ⟨n9a,n9x,n9i,n9j,-1⟩=r)
    (no0ai : ¬ S.Uses (f+a) i)
    (no0aj : ¬ S.Uses (f+a) j)
    (no0ik : ¬ S.Uses (f+i) k)
    (no0kj : ¬ S.Uses (f+k) j)
    (no1ja : ¬ S.Uses (r+j) a)
    : False := by
  have c0 := S.negative3 g e0 e1 e3 e4 (by omega) S.gap
  have c1 := S.negative3 g e4 e0 e2 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c2 := S.negative3 g e4 e0 e9 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c3 := S.negative3 g e8 e5 e2 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c4 := S.negative3 g e8 e6 e0 (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by simp [dot] <;> omega) (by omega) no0ai
  have c5 := S.negative3 g e8 e9 e0 e3 (by omega) S.gap
  have c6 := S.negative3 g e2 e1 e3 e4 (by omega) S.gap
  have c7 := S.negative3 g e1 e2 e8 (z:=⟨-1,0,0,1,0⟩) (t:=j-a) (by simp [dot] <;> omega) (by omega) no1ja
  have c8 := S.negative3 g e8 e5 e1 (z:=⟨1,0,0,-1,0⟩) (t:=a-j) (by simp [dot] <;> omega) (by omega) no0aj
  have c9 := S.negative3 g e8 e5 e1 e4 (by omega) S.gap
  have c10 := S.negative3 g e8 e6 e0 e1 (by omega) S.gap
  have c11 := S.negative3 g e8 e9 e1 (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by simp [dot] <;> omega) (by omega) no0kj
  have c12 := S.negative3 g e9 e8 e2 e4 (by omega) S.gap
  have c13 := S.negative3 g e2 e3 e9 (z:=⟨-1,0,0,1,0⟩) (t:=j-a) (by simp [dot] <;> omega) (by omega) no1ja
  have c14 := S.negative3 g e3 e4 e6 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c15 := S.negative3 g e5 e6 e0 e1 (by omega) S.gap
  have c16 := S.negative3 g e6 e5 e1 e3 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e6 e8 e9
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
  have v3 := (((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := (((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := (((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := ((c8.resolve_left (by omega)).resolve_right (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  have v9 := ((((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
  have v10 := (c10.resolve_right (by omega))
  clear c10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c11
  have v11 := ((c11.resolve_left (by omega)).resolve_right (by omega))
  clear c11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c12
  have v12 := ((((c12.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c13
  have v13 := (c13.resolve_right (by omega))
  clear c13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c14
  have v14 := ((((c14.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c15
  have v15 := ((((c15.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c16
  omega

theorem cuts3Bik {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2a n2j n3a n3k n4a n4x n5x n5i n5j n5k n9i : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p2a : 1≤n2a) (p2j : 1≤n2j) (p3a : 1≤n3a) (p3k : 1≤n3k) (p4a : 1≤n4a) (p4x : 1≤n4x) (p9i : 2≤n9i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨n2a,0,-1,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,0,-1,n3k⟩=f)
    (e4 : dot a x i j k ⟨n4a,n4x,0,0,-1⟩=f)
    (e5 : dot a x i j k ⟨-1,n5x,n5i,n5j,n5k⟩=r)
    (e9 : dot a x i j k ⟨0,0,n9i,0,-1⟩=r)
    (no1ka : ¬ S.Uses (r+k) a)
    : False := by
  have c0 := S.negative3 g e0 e4 e5 (z:=⟨-1,0,0,0,1⟩) (t:=k-a) (by simp [dot] <;> omega) (by omega) no1ka
  have c1 := S.negative3 g e4 e0 e1 e2 (by omega) S.gap
  have c2 := S.negative3 g e9 e5 e1 e4 (by omega) S.gap
  have c3 := S.negative3 g e1 e2 e9 (z:=⟨-1,0,0,0,1⟩) (t:=k-a) (by simp [dot] <;> omega) (by omega) no1ka
  have c4 := S.negative3 g e2 e1 e3 e4 (by omega) S.gap
  clear e0 e1 e2 e3 e4 e5 e9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := (((c2.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  omega

theorem cuts1ax {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2i n2j n3a n3j n5a n5k n6a n6k n7a n7x n8a n8x n9x n9i n9j n9k n10a n12a n12x n12i n12k : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p2j : 1≤n2j) (p3a : 1≤n3a) (p5a : 1≤n5a) (p6k : 1≤n6k) (p7a : 1≤n7a) (p8x : 1≤n8x) (p10a : 2≤n10a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,n3j,0⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,n5k⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e7 : dot a x i j k ⟨n7a,n7x,0,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,0,0,-1⟩=f)
    (e9 : dot a x i j k ⟨-1,n9x,n9i,n9j,n9k⟩=r)
    (e10 : dot a x i j k ⟨n10a,-1,0,0,0⟩=r)
    (e12 : dot a x i j k ⟨n12a,n12x,n12i,-1,n12k⟩=r)
    (no0ak : ¬ S.Uses (f+a) k)
    (no0ik : ¬ S.Uses (f+i) k)
    (no0ki : ¬ S.Uses (f+k) i)
    (no0xa : ¬ S.Uses (f+x) a)
    (no1xi : ¬ S.Uses (r+x) i)
    (no1xk : ¬ S.Uses (r+x) k)
    : False := by
  have c0 := S.negative3 g e0 e1 e7 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  have c1 := S.negative3 g e0 e1 e8 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  have c2 := S.negative3 g e0 e1 e9 (z:=⟨0,1,-1,0,0⟩) (t:=x-i) (by simp [dot] <;> omega) (by omega) no1xi
  have c3 := S.negative3 g e0 e2 e12 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c4 := S.negative3 g e7 e0 e3 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no0ik
  have c5 := S.negative3 g e7 e0 e10 (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) no1xk
  have c6 := S.negative3 g e8 e0 e7 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c7 := S.negative3 g e10 e9 e2 e5 (by omega) S.gap
  have c8 := S.negative3 g e10 e9 e7 (z:=⟨1,0,0,0,-1⟩) (t:=a-k) (by simp [dot] <;> omega) (by omega) no0ak
  have c9 := S.negative3 g e10 e12 e2 e7 (by omega) S.gap
  have c10 := S.negative3 g e3 e1 e8 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  have c11 := S.negative3 g e3 e2 e6 e8 (by omega) S.gap
  have c12 := S.negative3 g e5 e1 e6 e8 (by omega) S.gap
  have c13 := S.negative3 g e7 e1 e3 e8 (by omega) S.gap
  have c14 := S.negative3 g e10 e9 e5 e7 (by omega) S.gap
  have c15 := S.negative3 g e10 e12 e1 e3 (by omega) S.gap
  have c16 := S.negative3 g e12 e10 e0 (z:=⟨-1,1,0,0,0⟩) (t:=x-a) (by simp [dot] <;> omega) (by omega) no0xa
  have c17 := S.negative3 g e1 e3 e9 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c18 := S.negative3 g e1 e3 e12 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c19 := S.negative3 g e2 e0 e1 e3 (by omega) S.gap
  have c20 := S.negative3 g e9 e12 e0 e2 (by omega) S.gap
  have c21 := S.negative3 g e9 e12 e2 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  have c22 := S.negative3 g e12 e9 e1 e7 (by omega) S.gap
  clear e0 e1 e2 e3 e5 e6 e7 e8 e9 e10 e12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := ((c1.resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := ((c2.resolve_left (by omega)).resolve_right (by omega))
  clear c2
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
  have v3 := ((c3.resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (c4.resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := (c5.resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := (c6.resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := (c7.resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := ((((c8.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  have v9 := ((((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
  have v10 := ((((c10.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c11
  have v11 := ((((c11.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c12
  have v12 := ((((c12.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c13
  have v13 := ((c13.resolve_left (by omega)).resolve_right (by omega))
  clear c13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c14
  have v14 := ((((c14.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c15
  have v15 := (c15.resolve_right (by omega))
  clear c15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c16
  have v16 := (((c16.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c16
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c17
  have v17 := (((c17.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c17
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c18
  have v18 := (((c18.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c18
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c19
  have v19 := (((c19.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c19
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c20
  have v20 := ((((c20.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c20
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c21
  have v21 := ((c21.resolve_left (by omega)).resolve_right (by omega))
  clear c21
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c22
  omega

theorem cuts1ai {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n7a n7x n8a n8x n10a n10i n10j n10k n11a : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p7a : 1≤n7a) (p8x : 1≤n8x) (p11a : 2≤n11a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e7 : dot a x i j k ⟨n7a,n7x,0,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,0,0,-1⟩=f)
    (e10 : dot a x i j k ⟨n10a,-1,n10i,n10j,n10k⟩=r)
    (e11 : dot a x i j k ⟨n11a,0,-1,0,0⟩=r)
    (no0ki : ¬ S.Uses (f+k) i)
    (no1ik : ¬ S.Uses (r+i) k)
    : False := by
  have c0 := S.negative3 g e0 e1 e7 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  have c1 := S.negative3 g e0 e1 e8 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  have c2 := S.negative3 g e7 e0 e11 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no1ik
  have c3 := S.negative3 g e8 e0 e7 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c4 := S.negative3 g e11 e10 e8 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  clear e0 e1 e7 e8 e10 e11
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
  omega

theorem cuts1aj {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n6a n6k n7a n7x n8a n8x n10a n10i n10j n10k n12a : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p6k : 1≤n6k) (p7a : 1≤n7a) (p8x : 1≤n8x) (p12a : 2≤n12a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e6 : dot a x i j k ⟨n6a,0,0,-1,n6k⟩=f)
    (e7 : dot a x i j k ⟨n7a,n7x,0,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,0,0,-1⟩=f)
    (e10 : dot a x i j k ⟨n10a,-1,n10i,n10j,n10k⟩=r)
    (e12 : dot a x i j k ⟨n12a,0,0,-1,0⟩=r)
    (no0ki : ¬ S.Uses (f+k) i)
    (no1jk : ¬ S.Uses (r+j) k)
    : False := by
  have c0 := S.negative3 g e0 e1 e7 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  have c1 := S.negative3 g e0 e1 e8 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  have c2 := S.negative3 g e7 e0 e12 (z:=⟨0,0,0,1,-1⟩) (t:=j-k) (by simp [dot] <;> omega) (by omega) no1jk
  have c3 := S.negative3 g e8 e0 e7 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c4 := S.negative3 g e12 e10 e6 e8 (by omega) S.gap
  clear e0 e1 e6 e7 e8 e10 e12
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
  omega

theorem cuts1ak {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n7a n7x n8a n8x n10a n10i n10j n10k n13a : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p7a : 1≤n7a) (p8x : 1≤n8x) (p13a : 2≤n13a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e7 : dot a x i j k ⟨n7a,n7x,0,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,0,0,-1⟩=f)
    (e10 : dot a x i j k ⟨n10a,-1,n10i,n10j,n10k⟩=r)
    (e13 : dot a x i j k ⟨n13a,0,0,0,-1⟩=r)
    (no0ki : ¬ S.Uses (f+k) i)
    : False := by
  have c0 := S.negative3 g e0 e1 e7 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  have c1 := S.negative3 g e0 e1 e8 (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by simp [dot] <;> omega) (by omega) no0ki
  have c2 := S.negative3 g e7 e0 e13 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c3 := S.negative3 g e8 e0 e7 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c4 := S.negative3 g e13 e10 e8 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  clear e0 e1 e7 e8 e10 e13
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
  omega

theorem cuts4ia {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2i n2j n3a n3k n5a n5k n7a n7x n8a n8x n9i n10a n10i n10j n10k : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p2j : 1≤n2j) (p3a : 1≤n3a) (p5a : 1≤n5a) (p7a : 1≤n7a) (p8x : 1≤n8x) (p9i : 2≤n9i) (l7x : n7x<n0x) (l8x : n8x<n0x) (l10i : n10i<n9i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,0,n3k⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,n5k⟩=f)
    (e7 : dot a x i j k ⟨n7a,n7x,0,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,0,0,-1⟩=f)
    (e9 : dot a x i j k ⟨-1,0,n9i,0,0⟩=r)
    (e10 : dot a x i j k ⟨n10a,-1,n10i,n10j,n10k⟩=r)
    (no1aj : ¬ S.Uses (r+a) j)
    : False := by
  have c0 := S.negative3 g e7 e0 e1 e3 (by omega) S.gap
  have c1 := S.negative3 g e7 e0 e2 e5 (by omega) S.gap
  have c2 := S.negative3 g e8 e0 e0 e7 (by omega) S.gap
  have c3 := S.negative3 g e9 e10 e0 e1 (by omega) S.gap
  have c4 := S.negative3 g e1 e2 e9 (z:=⟨1,0,0,-1,0⟩) (t:=a-j) (by simp [dot] <;> omega) (by omega) no1aj
  have c5 := S.negative3 g e3 e1 e5 e8 (by omega) S.gap
  have c6 := S.negative3 g e5 e1 e3 e8 (by omega) S.gap
  have c7 := S.negative3 g e5 e3 e9 (z:=⟨1,0,0,-1,0⟩) (t:=a-j) (by simp [dot] <;> omega) (by omega) no1aj
  have c8 := S.negative3 g e3 e0 e1 e5 (by omega) S.gap
  clear e0 e1 e2 e3 e5 e7 e8 e9 e10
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
  have v3 := (((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := (c7.resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  omega

theorem cuts4ix {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2i n2j n3a n3k n5a n5k n7a n7x n8a n8x n9x n9i n9j n9k n10i : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p2j : 1≤n2j) (p3a : 1≤n3a) (p5a : 1≤n5a) (p7a : 1≤n7a) (p8x : 1≤n8x) (p10i : 2≤n10i) (l7x : n7x<n0x) (l8x : n8x<n0x) (l9i : n9i<n10i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,0,n3k⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,n5k⟩=f)
    (e7 : dot a x i j k ⟨n7a,n7x,0,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,0,0,-1⟩=f)
    (e9 : dot a x i j k ⟨-1,n9x,n9i,n9j,n9k⟩=r)
    (e10 : dot a x i j k ⟨0,-1,n10i,0,0⟩=r)
    (no0ai : ¬ S.Uses (f+a) i)
    (no1xj : ¬ S.Uses (r+x) j)
    : False := by
  have c0 := S.negative3 g e7 e0 e1 e3 (by omega) S.gap
  have c1 := S.negative3 g e7 e0 e2 e5 (by omega) S.gap
  have c2 := S.negative3 g e8 e0 e0 e7 (by omega) S.gap
  have c3 := S.negative3 g e10 e9 e1 (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by simp [dot] <;> omega) (by omega) no0ai
  have c4 := S.negative3 g e1 e2 e10 (z:=⟨0,1,0,-1,0⟩) (t:=x-j) (by simp [dot] <;> omega) (by omega) no1xj
  have c5 := S.negative3 g e3 e1 e5 e8 (by omega) S.gap
  have c6 := S.negative3 g e5 e1 e3 e8 (by omega) S.gap
  have c7 := S.negative3 g e5 e3 e10 (z:=⟨0,1,0,-1,0⟩) (t:=x-j) (by simp [dot] <;> omega) (by omega) no1xj
  have c8 := S.negative3 g e3 e0 e1 e5 (by omega) S.gap
  clear e0 e1 e2 e3 e5 e7 e8 e9 e10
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
  have v3 := (((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := (c7.resolve_right (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  omega

theorem cuts4ij {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2i n2j n3a n3k n5a n5k n7a n7x n8a n8x n12i : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p2j : 1≤n2j) (p3a : 1≤n3a) (p5a : 1≤n5a) (p7a : 1≤n7a) (p8x : 1≤n8x) (p12i : 2≤n12i) (l7x : n7x<n0x) (l8x : n8x<n0x)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,0,n3k⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,n5k⟩=f)
    (e7 : dot a x i j k ⟨n7a,n7x,0,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,0,0,-1⟩=f)
    (e12 : dot a x i j k ⟨0,0,n12i,-1,0⟩=r)
    : False := by
  have c0 := S.negative3 g e7 e0 e1 e3 (by omega) S.gap
  have c1 := S.negative3 g e7 e0 e2 e5 (by omega) S.gap
  have c2 := S.negative3 g e8 e0 e0 e7 (by omega) S.gap
  have c3 := S.negative3 g e3 e2 e5 e8 (by omega) S.gap
  have c4 := S.negative3 g e5 e1 e3 e8 (by omega) S.gap
  have c5 := S.negative3 g e5 e3 e12 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c6 := S.negative3 g e3 e0 e2 e5 (by omega) S.gap
  clear e0 e1 e2 e3 e5 e7 e8 e12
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
  have v5 := (c5.resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  omega

theorem cuts4ik {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n2i n2j n3a n3k n5a n5k n7a n7x n8a n8x n9x n9i n9j n9k n13i : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p2j : 1≤n2j) (p3a : 1≤n3a) (p5a : 1≤n5a) (p7a : 1≤n7a) (p8x : 1≤n8x) (p13i : 2≤n13i) (l7x : n7x<n0x) (l8x : n8x<n0x) (l9i : n9i<n13i)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e2 : dot a x i j k ⟨0,-1,n2i,n2j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,0,n3k⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,n5k⟩=f)
    (e7 : dot a x i j k ⟨n7a,n7x,0,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,n8x,0,0,-1⟩=f)
    (e9 : dot a x i j k ⟨-1,n9x,n9i,n9j,n9k⟩=r)
    (e13 : dot a x i j k ⟨0,0,n13i,0,-1⟩=r)
    (no0ai : ¬ S.Uses (f+a) i)
    (no1kj : ¬ S.Uses (r+k) j)
    : False := by
  have c0 := S.negative3 g e7 e0 e1 e3 (by omega) S.gap
  have c1 := S.negative3 g e7 e0 e2 e5 (by omega) S.gap
  have c2 := S.negative3 g e8 e0 e0 e7 (by omega) S.gap
  have c3 := S.negative3 g e8 e0 e1 (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by simp [dot] <;> omega) (by omega) no0ai
  have c4 := S.negative3 g e13 e9 e1 e8 (by omega) S.gap
  have c5 := S.negative3 g e1 e2 e13 (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by simp [dot] <;> omega) (by omega) no1kj
  have c6 := S.negative3 g e3 e1 e5 e8 (by omega) S.gap
  have c7 := S.negative3 g e5 e1 e3 e8 (by omega) S.gap
  have c8 := S.negative3 g e5 e3 e13 (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by simp [dot] <;> omega) (by omega) no1kj
  have c9 := S.negative3 g e3 e0 e1 e5 (by omega) S.gap
  clear e0 e1 e2 e3 e5 e7 e8 e9 e13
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
  have v3 := (c3.resolve_right (by omega))
  clear c3
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
  have v4 := (((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c4
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
  have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c5
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
  have v6 := ((((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := ((((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := (c8.resolve_right (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  omega

theorem cuts5ax {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n3a n3j n3k n4a n4j n4k n5a n5k n6a n6x n7x n7i n7j n7k n8a n9a n9x n9j n9k n10a n10x n10i n10k : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p3j : 1≤n3j) (p4k : 1≤n4k) (p5a : 1≤n5a) (p5k : 1≤n5k) (p6a : 1≤n6a) (p6x : 1≤n6x) (p8a : 2≤n8a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e3 : dot a x i j k ⟨n3a,0,-1,n3j,n3k⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,n4k⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,n5k⟩=f)
    (e6 : dot a x i j k ⟨n6a,n6x,0,0,-1⟩=f)
    (e7 : dot a x i j k ⟨-1,n7x,n7i,n7j,n7k⟩=r)
    (e8 : dot a x i j k ⟨n8a,-1,0,0,0⟩=r)
    (e9 : dot a x i j k ⟨n9a,n9x,-1,n9j,n9k⟩=r)
    (e10 : dot a x i j k ⟨n10a,n10x,n10i,-1,n10k⟩=r)
    (no1xi : ¬ S.Uses (r+x) i)
    (no1xj : ¬ S.Uses (r+x) j)
    (no1xk : ¬ S.Uses (r+x) k)
    : False := by
  have c0 := S.negative3 g e0 e1 e4 e6 (by omega) S.gap
  have c1 := S.negative3 g e0 e1 e9 (z:=⟨0,1,0,-1,0⟩) (t:=x-j) (by simp [dot] <;> omega) (by omega) no1xj
  have c2 := S.negative3 g e0 e1 e10 (z:=⟨0,1,-1,0,0⟩) (t:=x-i) (by simp [dot] <;> omega) (by omega) no1xi
  have c3 := S.negative3 g e6 e0 e8 (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) no1xk
  have c4 := S.negative3 g e8 e7 e1 e4 (by omega) S.gap
  have c5 := S.negative3 g e8 e7 e1 e5 (by omega) S.gap
  have c6 := S.negative3 g e8 e9 e1 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c7 := S.negative3 g e8 e9 e1 e6 (by omega) S.gap
  have c8 := S.negative3 g e8 e10 e1 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c9 := S.negative3 g e8 e10 e1 e6 (by omega) S.gap
  have c10 := S.negative3 g e9 e8 e0 e3 (by omega) S.gap
  have c11 := S.negative3 g e10 e8 e0 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  have c12 := S.negative3 g e5 e1 e4 e6 (by omega) S.gap
  have c13 := S.negative3 g e8 e10 e3 e6 (by omega) S.gap
  have c14 := S.negative3 g e8 e10 e4 e6 (by omega) S.gap
  have c15 := S.negative3 g e3 e1 e9 (z:=⟨0,1,-1,0,0⟩) (t:=x-i) (by simp [dot] <;> omega) (by omega) no1xi
  have c16 := S.negative3 g e4 e0 e3 e5 (by omega) S.gap
  have c17 := S.negative3 g e4 e1 e5 e6 (by omega) S.gap
  have c18 := S.negative3 g e5 e0 e1 e4 (by omega) S.gap
  clear e0 e1 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := ((c1.resolve_left (by omega)).resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  have v2 := ((c2.resolve_left (by omega)).resolve_right (by omega))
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
  have v6 := (c6.resolve_right (by omega))
  clear c6
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
  have v7 := ((((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c7
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
  have v8 := (c8.resolve_right (by omega))
  clear c8
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
  have v9 := ((((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
  have v10 := ((((c10.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c11
  have v11 := (((c11.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c12
  have v12 := ((((c12.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c12
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c13
  have v13 := ((((c13.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c13
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c14
  have v14 := ((((c14.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
  clear c14
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c15
  have v15 := (c15.resolve_right (by omega))
  clear c15
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c16
  have v16 := (c16.resolve_right (by omega))
  clear c16
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c17
  have v17 := ((((c17.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
  clear c17
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c18
  omega

theorem cuts5ai {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n4a n4j n4k n6a n6x n8a n8i n8j n8k n9a : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p4k : 1≤n4k) (p6a : 1≤n6a) (p6x : 1≤n6x) (p9a : 2≤n9a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,n4k⟩=f)
    (e6 : dot a x i j k ⟨n6a,n6x,0,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,-1,n8i,n8j,n8k⟩=r)
    (e9 : dot a x i j k ⟨n9a,0,-1,0,0⟩=r)
    (no1ik : ¬ S.Uses (r+i) k)
    : False := by
  have c0 := S.negative3 g e0 e1 e4 e6 (by omega) S.gap
  have c1 := S.negative3 g e6 e0 e9 (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by simp [dot] <;> omega) (by omega) no1ik
  have c2 := S.negative3 g e9 e8 e4 e6 (by omega) S.gap
  clear e0 e1 e4 e6 e8 e9
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

theorem cuts5aj {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n4a n4j n4k n5a n5k n6a n6x n7x n7i n7j n7k n10a : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p4k : 1≤n4k) (p5a : 1≤n5a) (p5k : 1≤n5k) (p6a : 1≤n6a) (p6x : 1≤n6x) (p10a : 2≤n10a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,n4k⟩=f)
    (e5 : dot a x i j k ⟨n5a,0,0,-1,n5k⟩=f)
    (e6 : dot a x i j k ⟨n6a,n6x,0,0,-1⟩=f)
    (e7 : dot a x i j k ⟨-1,n7x,n7i,n7j,n7k⟩=r)
    (e10 : dot a x i j k ⟨n10a,0,0,-1,0⟩=r)
    (no1jk : ¬ S.Uses (r+j) k)
    : False := by
  have c0 := S.negative3 g e0 e1 e4 e6 (by omega) S.gap
  have c1 := S.negative3 g e6 e0 e10 (z:=⟨0,0,0,1,-1⟩) (t:=j-k) (by simp [dot] <;> omega) (by omega) no1jk
  have c2 := S.negative3 g e10 e7 e5 e6 (by omega) S.gap
  clear e0 e1 e4 e5 e6 e7 e10
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

theorem cuts5ak {a x i j k f r s : Int} (g : S.Frame a x i j k)
    (mid : f+f=S.F) (pair : r+s=S.F) (hf : S.PF f) (hr : S.PF r) (hs : S.PF s)
    {n0x n1i n1j n4a n4j n4k n6a n6x n8a n8i n8j n8k n11a : Nat}
    (p0x : 2≤n0x) (p1i : 1≤n1i) (p1j : 1≤n1j) (p4k : 1≤n4k) (p6a : 1≤n6a) (p6x : 1≤n6x) (p11a : 2≤n11a)
    (e0 : dot a x i j k ⟨-1,n0x,0,0,0⟩=f)
    (e1 : dot a x i j k ⟨0,-1,n1i,n1j,0⟩=f)
    (e4 : dot a x i j k ⟨n4a,0,-1,n4j,n4k⟩=f)
    (e6 : dot a x i j k ⟨n6a,n6x,0,0,-1⟩=f)
    (e8 : dot a x i j k ⟨n8a,-1,n8i,n8j,n8k⟩=r)
    (e11 : dot a x i j k ⟨n11a,0,0,0,-1⟩=r)
    : False := by
  have c0 := S.negative3 g e0 e1 e4 e6 (by omega) S.gap
  have c1 := S.negative3 g e6 e0 e11 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hr.1
  have c2 := S.negative3 g e11 e8 e6 (z:=⟨0,0,0,0,0⟩) (t:=0) (by simp [dot] <;> omega) (by omega) hf.1
  clear e0 e1 e4 e6 e8 e11
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
  have v0 := ((c0.resolve_left (by omega)).resolve_right (by omega))
  clear c0
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
  have v1 := (c1.resolve_right (by omega))
  clear c1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
  omega

end P20.NS
