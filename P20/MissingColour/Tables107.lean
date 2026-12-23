module

public import P20.MissingColour.Form0
public import P20.MissingColour.Form2
public import P20.MissingColour.Form3
public import P20.MissingColour.Enumerate

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
variable (S : NS) {l : List Int} {p q a x i j k : Int}
theorem template0 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (hp01 : S.arc p a x=1)
    (hp02 : S.arc p a i=1)
    (hp12 : S.arc p x i=1)
    (hp13 : S.arc p x j=1)
    (hp23 : S.arc p i j=1)
    (hp24 : S.arc p i k=1)
    (hp30 : S.arc p j a=1)
    (hp34 : S.arc p j k=1)
    (hp40 : S.arc p k a=1)
    (hp41 : S.arc p k x=1)
    (hq01 : S.arc q a x=1)
    (hq02 : S.arc q a i=1)
    (hq12 : S.arc q x i=1)
    (hq13 : S.arc q x j=1)
    (hq23 : S.arc q i j=1)
    (hq24 : S.arc q i k=1)
    (hq30 : S.arc q j a=1)
    (hq34 : S.arc q j k=1)
    (hq40 : S.arc q k a=1)
    (hq41 : S.arc q k x=1)
    : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have b0 := S.ofArcs t g.ha g.hx g.hi n12 hp01 hp02
  have b1 := S.ofArcs t g.hx g.hi g.hj n23 hp12 hp13
  have b2 := S.ofArcs t g.hi g.hj g.hk n34 hp23 hp24
  have b3 := S.ofArcs t g.hj g.ha g.hk n04 hp30 hp34
  have b4 := S.ofArcs t g.hk g.ha g.hx n01 hp40 hp41
  have b5 := S.ofArcs (S.revChart t) g.ha g.hx g.hi n12 hq01 hq02
  have b6 := S.ofArcs (S.revChart t) g.hx g.hi g.hj n23 hq12 hq13
  have b7 := S.ofArcs (S.revChart t) g.hi g.hj g.hk n34 hq23 hq24
  have b8 := S.ofArcs (S.revChart t) g.hj g.ha g.hk n04 hq30 hq34
  have b9 := S.ofArcs (S.revChart t) g.hk g.ha g.hx n01 hq40 hq41
  refine ⟨?_,a,x,i,j,k,g,b0,b1,b2,b3,b4⟩
  exact Classical.byContradiction (fun h => S.eliminate0 g t.hp t.hq h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)
theorem template2 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (hp01 : S.arc p a x=1)
    (hp03 : S.arc p a j=1)
    (hp12 : S.arc p x i=1)
    (hp13 : S.arc p x j=1)
    (hp20 : S.arc p i a=1)
    (hp24 : S.arc p i k=1)
    (hp31 : S.arc p j x=1)
    (hp34 : S.arc p j k=1)
    (hp40 : S.arc p k a=1)
    (hp42 : S.arc p k i=1)
    (hq01 : S.arc q a x=1)
    (hq03 : S.arc q a j=1)
    (hq12 : S.arc q x i=1)
    (hq14 : S.arc q x k=1)
    (hq20 : S.arc q i a=1)
    (hq23 : S.arc q i j=1)
    (hq32 : S.arc q j i=1)
    (hq34 : S.arc q j k=1)
    (hq40 : S.arc q k a=1)
    (hq41 : S.arc q k x=1)
    : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have b0 := S.ofArcs t g.ha g.hx g.hj n13 hp01 hp03
  have b1 := S.ofArcs t g.hx g.hi g.hj n23 hp12 hp13
  have b2 := S.ofArcs t g.hi g.ha g.hk n04 hp20 hp24
  have b3 := S.ofArcs t g.hj g.hx g.hk n14 hp31 hp34
  have b4 := S.ofArcs t g.hk g.ha g.hi n02 hp40 hp42
  have b5 := S.ofArcs (S.revChart t) g.ha g.hx g.hj n13 hq01 hq03
  have b6 := S.ofArcs (S.revChart t) g.hx g.hi g.hk n24 hq12 hq14
  have b7 := S.ofArcs (S.revChart t) g.hi g.ha g.hj n03 hq20 hq23
  have b8 := S.ofArcs (S.revChart t) g.hj g.hi g.hk n24 hq32 hq34
  have b9 := S.ofArcs (S.revChart t) g.hk g.ha g.hx n01 hq40 hq41
  exact (S.eliminate2 g t.hp t.hq t.gap b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).elim
theorem template3 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (hp01 : S.arc p a x=1)
    (hp02 : S.arc p a i=1)
    (hp10 : S.arc p x a=1)
    (hp13 : S.arc p x j=1)
    (hp20 : S.arc p i a=1)
    (hp24 : S.arc p i k=1)
    (hp32 : S.arc p j i=1)
    (hp34 : S.arc p j k=1)
    (hp41 : S.arc p k x=1)
    (hp43 : S.arc p k j=1)
    (hq03 : S.arc q a j=1)
    (hq04 : S.arc q a k=1)
    (hq12 : S.arc q x i=1)
    (hq13 : S.arc q x j=1)
    (hq21 : S.arc q i x=1)
    (hq24 : S.arc q i k=1)
    (hq30 : S.arc q j a=1)
    (hq32 : S.arc q j i=1)
    (hq40 : S.arc q k a=1)
    (hq41 : S.arc q k x=1)
    : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have b0 := S.ofArcs t g.ha g.hx g.hi n12 hp01 hp02
  have b1 := S.ofArcs t g.hx g.ha g.hj n03 hp10 hp13
  have b2 := S.ofArcs t g.hi g.ha g.hk n04 hp20 hp24
  have b3 := S.ofArcs t g.hj g.hi g.hk n24 hp32 hp34
  have b4 := S.ofArcs t g.hk g.hx g.hj n13 hp41 hp43
  have b5 := S.ofArcs (S.revChart t) g.ha g.hj g.hk n34 hq03 hq04
  have b6 := S.ofArcs (S.revChart t) g.hx g.hi g.hj n23 hq12 hq13
  have b7 := S.ofArcs (S.revChart t) g.hi g.hx g.hk n14 hq21 hq24
  have b8 := S.ofArcs (S.revChart t) g.hj g.ha g.hi n02 hq30 hq32
  have b9 := S.ofArcs (S.revChart t) g.hk g.ha g.hx n01 hq40 hq41
  exact (S.eliminate3 g t.hp t.hq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).elim
theorem leaf107_0 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=1 ∧ S.arc p x j=1 ∧ S.arc p x k=0 ∧ S.arc p i a=1 ∧ S.arc p i x=0 ∧ S.arc p i j=0 ∧ S.arc p i k=1 ∧ S.arc p j a=1 ∧ S.arc p j x=0 ∧ S.arc p j i=0 ∧ S.arc p j k=1 ∧ S.arc p k a=0 ∧ S.arc p k x=1 ∧ S.arc p k i=0 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame x i k j a := by
    refine ⟨g.hx,g.hi,g.hk,g.hj,g.ha,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 (S.revChart t) f
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.hx g.hk n14,r14]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hi g.hj n23,r23]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hk g.ha (Ne.symm n04),r40]; rfl)
    r12
    r13
    r24
    r20
    r41
    r43
    r34
    r30
    r01
    r02
  exact ⟨e.1.symm,by rw [← e.1]; exact e.2⟩
theorem leaf107_1 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=1 ∧ S.arc p x j=1 ∧ S.arc p x k=0 ∧ S.arc p i a=1 ∧ S.arc p i x=0 ∧ S.arc p i j=0 ∧ S.arc p i k=1 ∧ S.arc p j a=0 ∧ S.arc p j x=1 ∧ S.arc p j i=0 ∧ S.arc p j k=1 ∧ S.arc p k a=1 ∧ S.arc p k x=0 ∧ S.arc p k i=0 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame j a i x k := by
    refine ⟨g.hj,g.ha,g.hi,g.hx,g.hk,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template3 (S.revChart t) f
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hi g.hj n23,r23]; rfl)
    (by rw [S.arcOpp t g.hj g.ha (Ne.symm n03),r30]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hx g.hk n14,r14]; rfl)
    r31
    r34
    r02
    r01
    r20
    r24
    r13
    r12
    r43
    r40
  exact ⟨e.1.symm,by rw [← e.1]; exact e.2⟩
theorem leaf107_2 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=1 ∧ S.arc p x j=1 ∧ S.arc p x k=0 ∧ S.arc p i a=0 ∧ S.arc p i x=1 ∧ S.arc p i j=0 ∧ S.arc p i k=1 ∧ S.arc p j a=1 ∧ S.arc p j x=0 ∧ S.arc p j i=0 ∧ S.arc p j k=1 ∧ S.arc p k a=1 ∧ S.arc p k x=0 ∧ S.arc p k i=0 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame a x j i k := by
    refine ⟨g.ha,g.hx,g.hj,g.hi,g.hk,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 t f
    r01
    r02
    r13
    r12
    r30
    r34
    r21
    r24
    r40
    r43
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hi g.ha (Ne.symm n02),r20]; rfl)
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hi g.hj n23,r23]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hx g.hk n14,r14]; rfl)
  exact e
theorem leaf107_3 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=1 ∧ S.arc p x j=1 ∧ S.arc p x k=0 ∧ S.arc p i a=0 ∧ S.arc p i x=0 ∧ S.arc p i j=1 ∧ S.arc p i k=1 ∧ S.arc p j a=1 ∧ S.arc p j x=0 ∧ S.arc p j i=0 ∧ S.arc p j k=1 ∧ S.arc p k a=1 ∧ S.arc p k x=1 ∧ S.arc p k i=0 ∧ S.arc p k j=0) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame a x i j k := by
    refine ⟨g.ha,g.hx,g.hi,g.hj,g.hk,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template0 t f
    r01
    r02
    r12
    r13
    r23
    r24
    r30
    r34
    r40
    r41
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hi g.ha (Ne.symm n02),r20]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hk g.hj (Ne.symm n34),r43]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hx g.hk n14,r14]; rfl)
  exact e
theorem leaf107_4 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=1 ∧ S.arc p x j=0 ∧ S.arc p x k=1 ∧ S.arc p i a=1 ∧ S.arc p i x=0 ∧ S.arc p i j=1 ∧ S.arc p i k=0 ∧ S.arc p j a=1 ∧ S.arc p j x=0 ∧ S.arc p j i=0 ∧ S.arc p j k=1 ∧ S.arc p k a=0 ∧ S.arc p k x=1 ∧ S.arc p k i=0 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame k a i x j := by
    refine ⟨g.hk,g.ha,g.hi,g.hx,g.hj,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template3 (S.revChart t) f
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hi g.hk n24,r24]; rfl)
    (by rw [S.arcOpp t g.hk g.ha (Ne.symm n04),r40]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hx g.hj n13,r13]; rfl)
    r41
    r43
    r02
    r01
    r20
    r23
    r14
    r12
    r34
    r30
  exact ⟨e.1.symm,by rw [← e.1]; exact e.2⟩
theorem leaf107_5 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=1 ∧ S.arc p x j=0 ∧ S.arc p x k=1 ∧ S.arc p i a=1 ∧ S.arc p i x=0 ∧ S.arc p i j=1 ∧ S.arc p i k=0 ∧ S.arc p j a=0 ∧ S.arc p j x=1 ∧ S.arc p j i=0 ∧ S.arc p j k=1 ∧ S.arc p k a=1 ∧ S.arc p k x=0 ∧ S.arc p k i=0 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame x i j k a := by
    refine ⟨g.hx,g.hi,g.hj,g.hk,g.ha,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 (S.revChart t) f
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.hx g.hj n13,r13]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hi g.hk n24,r24]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hj g.ha (Ne.symm n03),r30]; rfl)
    r12
    r14
    r23
    r20
    r31
    r34
    r43
    r40
    r01
    r02
  exact ⟨e.1.symm,by rw [← e.1]; exact e.2⟩
theorem leaf107_6 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=1 ∧ S.arc p x j=0 ∧ S.arc p x k=1 ∧ S.arc p i a=0 ∧ S.arc p i x=1 ∧ S.arc p i j=1 ∧ S.arc p i k=0 ∧ S.arc p j a=1 ∧ S.arc p j x=0 ∧ S.arc p j i=0 ∧ S.arc p j k=1 ∧ S.arc p k a=1 ∧ S.arc p k x=0 ∧ S.arc p k i=0 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame a x k i j := by
    refine ⟨g.ha,g.hx,g.hk,g.hi,g.hj,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 t f
    r01
    r02
    r14
    r12
    r40
    r43
    r21
    r23
    r30
    r34
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hi g.ha (Ne.symm n02),r20]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hi g.hk n24,r24]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hx g.hj n13,r13]; rfl)
  exact e
theorem leaf107_7 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=1 ∧ S.arc p x j=0 ∧ S.arc p x k=1 ∧ S.arc p i a=0 ∧ S.arc p i x=0 ∧ S.arc p i j=1 ∧ S.arc p i k=1 ∧ S.arc p j a=1 ∧ S.arc p j x=1 ∧ S.arc p j i=0 ∧ S.arc p j k=0 ∧ S.arc p k a=1 ∧ S.arc p k x=0 ∧ S.arc p k i=0 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame a x i k j := by
    refine ⟨g.ha,g.hx,g.hi,g.hk,g.hj,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template0 t f
    r01
    r02
    r12
    r14
    r24
    r23
    r40
    r43
    r30
    r31
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hi g.ha (Ne.symm n02),r20]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hj g.hk n34,r34]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hx g.hj n13,r13]; rfl)
  exact e
theorem leaf107_8 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=1 ∧ S.arc p i x=1 ∧ S.arc p i j=0 ∧ S.arc p i k=0 ∧ S.arc p j a=1 ∧ S.arc p j x=0 ∧ S.arc p j i=0 ∧ S.arc p j k=1 ∧ S.arc p k a=0 ∧ S.arc p k x=0 ∧ S.arc p k i=1 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame x j a k i := by
    refine ⟨g.hx,g.hj,g.ha,g.hk,g.hi,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 t f
    r13
    r14
    r30
    r34
    r01
    r02
    r43
    r42
    r21
    r20
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hi g.hj n23,r23]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hk g.ha (Ne.symm n04),r40]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hi g.hk n24,r24]; rfl)
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
  exact e
theorem leaf107_9 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=1 ∧ S.arc p i x=1 ∧ S.arc p i j=0 ∧ S.arc p i k=0 ∧ S.arc p j a=0 ∧ S.arc p j x=0 ∧ S.arc p j i=1 ∧ S.arc p j k=1 ∧ S.arc p k a=1 ∧ S.arc p k x=0 ∧ S.arc p k i=0 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame x j i k a := by
    refine ⟨g.hx,g.hj,g.hi,g.hk,g.ha,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 t f
    r13
    r14
    r32
    r34
    r21
    r20
    r43
    r40
    r01
    r02
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.hi g.hj n23,r23]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.hi g.hk n24,r24]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hj g.ha (Ne.symm n03),r30]; rfl)
  exact e
theorem leaf107_10 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=1 ∧ S.arc p i x=0 ∧ S.arc p i j=1 ∧ S.arc p i k=0 ∧ S.arc p j a=1 ∧ S.arc p j x=0 ∧ S.arc p j i=0 ∧ S.arc p j k=1 ∧ S.arc p k a=0 ∧ S.arc p k x=1 ∧ S.arc p k i=1 ∧ S.arc p k j=0) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame j a x k i := by
    refine ⟨g.hj,g.ha,g.hx,g.hk,g.hi,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 (S.revChart t) f
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hk g.hj (Ne.symm n34),r43]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hk g.ha (Ne.symm n04),r40]; rfl)
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hi g.hk n24,r24]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    r30
    r34
    r01
    r02
    r13
    r14
    r41
    r42
    r23
    r20
  exact ⟨e.1.symm,by rw [← e.1]; exact e.2⟩
theorem leaf107_11 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=1 ∧ S.arc p i x=0 ∧ S.arc p i j=1 ∧ S.arc p i k=0 ∧ S.arc p j a=0 ∧ S.arc p j x=1 ∧ S.arc p j i=0 ∧ S.arc p j k=1 ∧ S.arc p k a=1 ∧ S.arc p k x=0 ∧ S.arc p k i=1 ∧ S.arc p k j=0) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame k a x i j := by
    refine ⟨g.hk,g.ha,g.hx,g.hi,g.hj,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 t f
    r40
    r42
    r01
    r02
    r14
    r13
    r20
    r23
    r34
    r31
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hi g.hk n24,r24]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hj g.ha (Ne.symm n03),r30]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.hk g.hj (Ne.symm n34),r43]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
  exact e
theorem leaf107_12 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=1 ∧ S.arc p i x=0 ∧ S.arc p i j=1 ∧ S.arc p i k=0 ∧ S.arc p j a=0 ∧ S.arc p j x=0 ∧ S.arc p j i=1 ∧ S.arc p j k=1 ∧ S.arc p k a=1 ∧ S.arc p k x=1 ∧ S.arc p k i=0 ∧ S.arc p k j=0) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame i a j x k := by
    refine ⟨g.hi,g.ha,g.hj,g.hx,g.hk,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template3 t f
    r20
    r23
    r02
    r01
    r32
    r34
    r13
    r14
    r40
    r41
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.hj g.ha (Ne.symm n03),r30]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hk g.hj (Ne.symm n34),r43]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.hi g.hk n24,r24]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
  exact e
theorem leaf107_13 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=1 ∧ S.arc p i x=0 ∧ S.arc p i j=0 ∧ S.arc p i k=1 ∧ S.arc p j a=1 ∧ S.arc p j x=1 ∧ S.arc p j i=0 ∧ S.arc p j k=0 ∧ S.arc p k a=0 ∧ S.arc p k x=0 ∧ S.arc p k i=1 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame i a k x j := by
    refine ⟨g.hi,g.ha,g.hk,g.hx,g.hj,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template3 t f
    r20
    r24
    r02
    r01
    r42
    r43
    r14
    r13
    r30
    r31
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.hk g.ha (Ne.symm n04),r40]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hj g.hk n34,r34]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.hi g.hj n23,r23]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
  exact e
theorem leaf107_14 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=1 ∧ S.arc p i x=0 ∧ S.arc p i j=0 ∧ S.arc p i k=1 ∧ S.arc p j a=1 ∧ S.arc p j x=0 ∧ S.arc p j i=1 ∧ S.arc p j k=0 ∧ S.arc p k a=0 ∧ S.arc p k x=1 ∧ S.arc p k i=0 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame j a x i k := by
    refine ⟨g.hj,g.ha,g.hx,g.hi,g.hk,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 t f
    r30
    r32
    r01
    r02
    r13
    r14
    r20
    r24
    r43
    r41
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hi g.hj n23,r23]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hk g.ha (Ne.symm n04),r40]; rfl)
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.hj g.hk n34,r34]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
  exact e
theorem leaf107_15 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=1 ∧ S.arc p i x=0 ∧ S.arc p i j=0 ∧ S.arc p i k=1 ∧ S.arc p j a=0 ∧ S.arc p j x=1 ∧ S.arc p j i=1 ∧ S.arc p j k=0 ∧ S.arc p k a=1 ∧ S.arc p k x=0 ∧ S.arc p k i=0 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame k a x j i := by
    refine ⟨g.hk,g.ha,g.hx,g.hj,g.hi,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 (S.revChart t) f
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hj g.hk n34,r34]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hj g.ha (Ne.symm n03),r30]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hi g.hj n23,r23]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    r40
    r43
    r01
    r02
    r14
    r13
    r31
    r32
    r24
    r20
  exact ⟨e.1.symm,by rw [← e.1]; exact e.2⟩
theorem leaf107_16 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=0 ∧ S.arc p i x=1 ∧ S.arc p i j=1 ∧ S.arc p i k=0 ∧ S.arc p j a=1 ∧ S.arc p j x=0 ∧ S.arc p j i=0 ∧ S.arc p j k=1 ∧ S.arc p k a=1 ∧ S.arc p k x=0 ∧ S.arc p k i=1 ∧ S.arc p k j=0) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame a i x j k := by
    refine ⟨g.ha,g.hi,g.hx,g.hj,g.hk,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template0 t f
    r02
    r01
    r21
    r23
    r13
    r14
    r30
    r34
    r40
    r42
    (by rw [S.arcOpp t g.hi g.ha (Ne.symm n02),r20]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hk g.hj (Ne.symm n34),r43]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hi g.hk n24,r24]; rfl)
  exact e
theorem leaf107_17 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=0 ∧ S.arc p i x=1 ∧ S.arc p i j=0 ∧ S.arc p i k=1 ∧ S.arc p j a=1 ∧ S.arc p j x=0 ∧ S.arc p j i=1 ∧ S.arc p j k=0 ∧ S.arc p k a=1 ∧ S.arc p k x=0 ∧ S.arc p k i=0 ∧ S.arc p k j=1) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame a i x k j := by
    refine ⟨g.ha,g.hi,g.hx,g.hk,g.hj,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template0 t f
    r02
    r01
    r21
    r24
    r14
    r13
    r40
    r43
    r30
    r32
    (by rw [S.arcOpp t g.hi g.ha (Ne.symm n02),r20]; rfl)
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hj g.hk n34,r34]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hi g.hj n23,r23]; rfl)
  exact e
theorem leaf107_18 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=0 ∧ S.arc p i x=0 ∧ S.arc p i j=1 ∧ S.arc p i k=1 ∧ S.arc p j a=1 ∧ S.arc p j x=1 ∧ S.arc p j i=0 ∧ S.arc p j k=0 ∧ S.arc p k a=1 ∧ S.arc p k x=0 ∧ S.arc p k i=1 ∧ S.arc p k j=0) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame a x k i j := by
    refine ⟨g.ha,g.hx,g.hk,g.hi,g.hj,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 (S.revChart t) f
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hi g.ha (Ne.symm n02),r20]; rfl)
    (by rw [S.arcOpp t g.hk g.hx (Ne.symm n14),r41]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hj g.hk n34,r34]; rfl)
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    (by rw [S.arcOpp t g.hj g.hi (Ne.symm n23),r32]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hk g.hj (Ne.symm n34),r43]; rfl)
    r01
    r02
    r14
    r13
    r40
    r42
    r24
    r23
    r30
    r31
  exact ⟨e.1.symm,by rw [← e.1]; exact e.2⟩
theorem leaf107_19 (t : S.Chart l p q) (g : S.Frame a x i j k)
    (mask : S.arc p a x=1 ∧ S.arc p a i=1 ∧ S.arc p a j=0 ∧ S.arc p a k=0 ∧ S.arc p x a=0 ∧ S.arc p x i=0 ∧ S.arc p x j=1 ∧ S.arc p x k=1 ∧ S.arc p i a=0 ∧ S.arc p i x=0 ∧ S.arc p i j=1 ∧ S.arc p i k=1 ∧ S.arc p j a=1 ∧ S.arc p j x=0 ∧ S.arc p j i=1 ∧ S.arc p j k=0 ∧ S.arc p k a=1 ∧ S.arc p k x=1 ∧ S.arc p k i=0 ∧ S.arc p k j=0) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have f : S.Frame a x j i k := by
    refine ⟨g.ha,g.hx,g.hj,g.hi,g.hk,?_,by simp; grind⟩
    intro z hz; have h := g.gen z hz; grind
  obtain ⟨r01,r02,r03,r04,r10,r12,r13,r14,r20,r21,r23,r24,r30,r31,r32,r34,r40,r41,r42,r43⟩ := mask
  have e := S.template2 (S.revChart t) f
    (by rw [S.arcOpp t g.hx g.ha (Ne.symm n01),r10]; rfl)
    (by rw [S.arcOpp t g.hi g.ha (Ne.symm n02),r20]; rfl)
    (by rw [S.arcOpp t g.hj g.hx (Ne.symm n13),r31]; rfl)
    (by rw [S.arcOpp t g.hi g.hx (Ne.symm n12),r21]; rfl)
    (by rw [S.arcOpp t g.ha g.hj n03,r03]; rfl)
    (by rw [S.arcOpp t g.hk g.hj (Ne.symm n34),r43]; rfl)
    (by rw [S.arcOpp t g.hx g.hi n12,r12]; rfl)
    (by rw [S.arcOpp t g.hk g.hi (Ne.symm n24),r42]; rfl)
    (by rw [S.arcOpp t g.ha g.hk n04,r04]; rfl)
    (by rw [S.arcOpp t g.hj g.hk n34,r34]; rfl)
    r01
    r02
    r13
    r14
    r30
    r32
    r23
    r24
    r40
    r41
  exact ⟨e.1.symm,by rw [← e.1]; exact e.2⟩
theorem chartMid (t : S.Chart l p q) (g : S.Frame a x i j k) (u : S.arc p a x=1) (v : S.arc p a i=1) (w : S.arc p x a=0) : p=q ∧ S.CyclicMid p := by
  have nd := g.nd
  simp at nd
  obtain ⟨⟨n01,n02,n03,n04⟩,⟨n12,n13,n14⟩,⟨n23,n24⟩,n34⟩ := nd
  have o0 := S.frameCount t g g.ha
  rw [S.arcLoop t.hp] at o0
  have i0 := S.frameCount (S.revChart t) g g.ha
  rw [S.arcLoop t.hq,S.arcOpp t g.hx g.ha (Ne.symm n01),S.arcOpp t g.hi g.ha (Ne.symm n02),S.arcOpp t g.hj g.ha (Ne.symm n03),S.arcOpp t g.hk g.ha (Ne.symm n04)] at i0
  have o1 := S.frameCount t g g.hx
  rw [S.arcLoop t.hp] at o1
  have i1 := S.frameCount (S.revChart t) g g.hx
  rw [S.arcLoop t.hq,S.arcOpp t g.ha g.hx n01,S.arcOpp t g.hi g.hx (Ne.symm n12),S.arcOpp t g.hj g.hx (Ne.symm n13),S.arcOpp t g.hk g.hx (Ne.symm n14)] at i1
  have o2 := S.frameCount t g g.hi
  rw [S.arcLoop t.hp] at o2
  have i2 := S.frameCount (S.revChart t) g g.hi
  rw [S.arcLoop t.hq,S.arcOpp t g.ha g.hi n02,S.arcOpp t g.hx g.hi n12,S.arcOpp t g.hj g.hi (Ne.symm n23),S.arcOpp t g.hk g.hi (Ne.symm n24)] at i2
  have o3 := S.frameCount t g g.hj
  rw [S.arcLoop t.hp] at o3
  have i3 := S.frameCount (S.revChart t) g g.hj
  rw [S.arcLoop t.hq,S.arcOpp t g.ha g.hj n03,S.arcOpp t g.hx g.hj n13,S.arcOpp t g.hi g.hj n23,S.arcOpp t g.hk g.hj (Ne.symm n34)] at i3
  have o4 := S.frameCount t g g.hk
  rw [S.arcLoop t.hp] at o4
  have i4 := S.frameCount (S.revChart t) g g.hk
  rw [S.arcLoop t.hq,S.arcOpp t g.ha g.hk n04,S.arcOpp t g.hx g.hk n14,S.arcOpp t g.hi g.hk n24,S.arcOpp t g.hj g.hk n34] at i4
  apply enumerate107 (S.arc p a x) (S.arc p a i) (S.arc p a j) (S.arc p a k) (S.arc p x a) (S.arc p x i) (S.arc p x j) (S.arc p x k) (S.arc p i a) (S.arc p i x) (S.arc p i j) (S.arc p i k) (S.arc p j a) (S.arc p j x) (S.arc p j i) (S.arc p j k) (S.arc p k a) (S.arc p k x) (S.arc p k i) (S.arc p k j)
    ⟨S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _,S.arcBounds _ _ _⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) u v w
  exact ⟨S.leaf107_0 t g,S.leaf107_1 t g,S.leaf107_2 t g,S.leaf107_3 t g,S.leaf107_4 t g,S.leaf107_5 t g,S.leaf107_6 t g,S.leaf107_7 t g,S.leaf107_8 t g,S.leaf107_9 t g,S.leaf107_10 t g,S.leaf107_11 t g,S.leaf107_12 t g,S.leaf107_13 t g,S.leaf107_14 t g,S.leaf107_15 t g,S.leaf107_16 t g,S.leaf107_17 t g,S.leaf107_18 t g,S.leaf107_19 t g⟩
end P20.NS
