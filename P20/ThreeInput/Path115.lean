module

public import P20.ThreeInput.Tri115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u : Int}

theorem outerAtom115 (f : S.Triad113 a b c x d A) (side : (u=x ∧ r=d) ∨ (u=d ∧ r=x)) :
    S.Atom u ∧ S.Atom r := by
  rcases side with ⟨e1,e2⟩|⟨e1,e2⟩
  · rw [e1,e2];exact ⟨f.hj,f.hk⟩
  · rw [e1,e2];exact ⟨f.hk,f.hj⟩

/-- E86 count_edges §2 (3): the centre of a two-edge path carries a heavy return. -/
theorem pathHeavy115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) (hu : S.Atom u)
    (mh : h=a ∨ h=b ∨ h=c) (mi : i=a ∨ i=b ∨ i=c) (mj : j=a ∨ j=b ∨ j=c)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (thi : S.Together (A+u) h i) (thj : S.Together (A+u) h j)
    (nij : ¬S.Together (A+u) i j) : 3≤S.occ g (A-h+u) := by
  apply Classical.byContradiction
  intro lt
  have ai := S.rowAtom114 f mi
  have aj := S.rowAtom114 f mj
  have ah := S.rowAtom114 f mh
  have ui : S.Uses (A-h+u) i := S.via thi (by omega)
  have uj : S.Uses (A-h+u) j := S.via thj (by omega)
  have only := S.onlyTwo114 t (by omega) ai aj ui uj ij
  have noMix : ¬S.Uses (A-h+u-i) j := fun e => nij (S.via (S.add e ah.1) (by omega))
  -- each of i, j alone gives a pure word of A-h+u
  have pure (y w : Int) (hy : S.Atom y) (hw : S.Atom w) (yw : y≠w)
      (uy : S.Uses (A-h+u) y) (uw0 : S.Uses (A-h+u) w) (nm : ¬S.Uses (A-h+u-y) w)
      (on : ∀ z, S.Atom z → S.Uses (A-h+u) z → z=y ∨ z=w) :
      ∃ m : Nat, S.Critical y (m+1) ∧ A-h+u=mult y (m+1) := by
    have sg : S.Single (A-h+u-y) y := by
      intro z hz uz
      have := on z hz (S.usesMore uz (S.via hy.1 (by omega)))
      rcases this with e|e
      · exact e
      · rw [e] at uz;exact (nm uz).elim
    obtain ⟨L,eL⟩ := S.onlyMult uy sg
    obtain ⟨α,cr⟩ := S.criticalExists hy hw (Ne.symm yw)
    have αp := cr.1.1
    have uw : S.Uses (mult y (L+1)) w := S.via uw0 (by rw [nextMult];omega)
    have ge := S.critLe115 (m:=α-1) (by rw [show α-1+1=α by omega];exact cr) hw (Ne.symm yw) uw
    by_cases eq : α=L+1
    · subst eq
      exact ⟨L,cr,by rw [nextMult];omega⟩
    exfalso
    obtain ⟨_,ww,hw',nw⟩ := cr.1
    cases ww with
    | nil =>
      have e0 := hw'.2
      have := posMult hy.2.1 αp
      rw [List.sum_nil] at e0
      omega
    | cons b ww =>
      have hb := hw'.1 b (by simp)
      have by' : b≠y := fun e => nw (by simp [e])
      have ub : S.Uses (mult y α) b := (S.fullSupport hb).mpr ⟨_,hw',by simp⟩
      have dl := S.diffMult hy.1 (show α≤L by omega)
      have ub2 : S.Uses (A-h+u) b := S.usesMore ub (S.via (S.add dl hy.1) (by
        rw [nextMult] at *;omega))
      have bw : b=w := by
        rcases on b hb ub2 with e|e
        · exact (by' e).elim
        · exact e
      rw [bw] at ub
      exact nm (S.via (S.add ub dl) (by omega))
  obtain ⟨mi',ci,ei⟩ := pure i j ai aj ij ui uj noMix only
  obtain ⟨mj',cj,ej⟩ := pure j i aj ai (Ne.symm ij) uj ui
    (fun e => noMix (S.via e (by omega)))
    (fun z hz uz => (only z hz uz).symm)
  -- r = C_i - i - j: either a pseudo-Frobenius number or both columns are empty
  by_cases hr : S.P (A-h+u-i-j)
  · exact nij (S.via (hr.1.2 h ah.1 ah.2.1) (by omega))
  have empty (y w : Int) (hy : S.Atom y) (hw : S.Atom w) (yw : y≠w) {m : Nat}
      (cy : S.Critical y (m+1)) (ey : A-h+u=mult y (m+1))
      (on : ∀ z, S.Atom z → S.Uses (A-h+u) z → z=y ∨ z=w)
      (hr' : ¬S.P (A-h+u-y-w)) : ∀ q k, ¬S.Entry q k y := by
    intro q k e
    have v := S.colValue114 hy cy e
    have uk : S.Uses (A-h+u) k := S.via (e.1.1.2 y hy.1 hy.2.1) (by rw [nextMult] at ey;omega)
    rcases on k e.2.1 uk with e1|e1
    · rw [e1] at e v
      apply S.noLoop e.1.1 y
      by_cases m0 : m=0
      · rw [m0] at v;have := S.pfPositive e.1.1;have := hy.2.1
        simp [mult,line] at v;omega
      exact S.via (S.usesPow hy (show 0<m by omega)) (by omega)
    · rw [e1] at e v
      exact hr' (by rw [show A-h+u-y-w=q by rw [nextMult] at ey;omega];exact e.1)
  exact S.emptyTwo115 t vis nc f n ai aj ij (empty i j ai aj ij ci ei only hr)
    (empty j i aj ai (Ne.symm ij) cj ej (fun z hz uz => (only z hz uz).symm)
      (by rw [show A-h+u-j-i=A-h+u-i-j by omega];exact hr))

/-- No return of occupancy four in the colour of a triple row. -/
theorem heavyFour115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (hz : S.Atom z) (e : S.Entry p i z) (n : S.inp g (p+i)=3)
    {r j : Int} (h1 : r=p ∨ r=S.F-p) (m1 : j∈g) (d1 : ¬(r=p ∧ j=i))
    (c1 : 4≤S.occ g (r+j)) : False := by
  obtain ⟨A1,A2,row⟩ := S.colourCost115 t vis nc hz e n
  have mi := (t.atoms _).mpr e.2.1
  have v1 : 8≤S.val113 g r j := by
    have := S.rowBound113 (g:=g) (p:=r) (i:=j);unfold val113;omega
  have nn (q : Int) : 0≤S.surplus113 g q := by
    unfold surplus113
    have u := totLe (l:=g) (w:=fun _ => 0) (v:=fun k => max 0 (S.val113 g q k-4))
      (fun _ _ => by omega)
    rw [totConst,Int.zero_mul] at u
    exact u
  have mm0 : 0≤S.mmCount115 g p := by
    unfold mmCount115
    have u := totLe (l:=g) (w:=fun _ => 0) (v:=fun k => num g (S.mm115 p k))
      (fun k _ => (numBounds g (S.mm115 p k)).1)
    rw [totConst,Int.zero_mul] at u
    exact u
  by_cases mid : p=S.F-p
  · obtain ⟨b,cap⟩ := A2 mid
    have e1 : r=p := by rcases h1 with h|h <;> omega
    rw [e1] at v1
    have := S.surplusTwo113 (p:=p) t.nd mi m1 (fun h => d1 ⟨e1,h.symm⟩)
    omega
  obtain ⟨b,cap⟩ := A1 mid
  rcases h1 with h|h
  · rw [h] at v1
    have := S.surplusTwo113 (p:=p) t.nd mi m1 (fun e => d1 ⟨h,e.symm⟩)
    have := nn (S.F-p)
    omega
  · rw [h] at v1
    have := S.surplusOne113 (g:=g) (p:=p) mi
    have := S.surplusOne113 (g:=g) (p:=S.F-p) m1
    omega

theorem rowFour115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) (mi : i=a ∨ i=b ∨ i=c)
    {r₁ g₁ : Int} (h1 : r₁=A-i ∨ r₁=S.F-(A-i)) (m1 : g₁∈g) (c1 : 4≤S.occ g (r₁+g₁)) :
    False := by
  have oA := S.occA115 t f
  have ei := S.triEntry113 f (S.rowAtom114 f mi) mi
  have ni : S.inp g (A-i+i)=3 := by simpa using n
  exact S.heavyFour115 t vis nc f.hj ei ni h1 m1 (fun e => by
    rw [show r₁+g₁=A by omega] at c1;omega) c1

/-- A heavy return in a row colour occupies every column. -/
theorem occupied115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) (mi : i=a ∨ i=b ∨ i=c)
    {r₁ g₁ : Int} (h1 : r₁=A-i ∨ r₁=S.F-(A-i)) (m1 : g₁∈g) (c1 : 3≤S.occ g (r₁+g₁)) :
    ∀ z, S.Atom z → ∃ q k, S.Entry q k z := by
  have oA := S.occA115 t f
  have ei := S.triEntry113 f (S.rowAtom114 f mi) mi
  have ni : S.inp g (A-i+i)=3 := by simpa using n
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ei,ni⟩
  have x2 := S.heavyExcl115 t vis nc f.hj ei ni h1 m1 (fun e => by
    rw [show r₁+g₁=A by omega] at c1;omega) c1
  obtain ⟨u₁,u₂,e1,e2,n12⟩ := S.twoExcl115 x2 t.nd
  obtain ⟨w₁,s₁,mw,ms,wx,sx,⟨q₁,k₁,ew⟩,⟨q₂,k₂,es⟩,w1,w2,s1,s2,ws⟩ :=
    S.crowd114 t vis nc f n e1 e2
  intro z hz
  apply Classical.byContradiction
  intro no
  have nz (y : Int) (q k : Int) (e : S.Entry q k y) : y≠z := fun h => no ⟨q,k,h ▸ e⟩
  obtain ⟨_,⟨qa,ka,_,ea⟩,_⟩ := id e1
  obtain ⟨_,⟨qb,kb,_,eb⟩,_⟩ := id e2
  have n1 : u₁≠x := fun e => S.notExclusive113 t tri _ (e ▸ e1)
  have n2 : u₂≠x := fun e => S.notExclusive113 t tri _ (e ▸ e2)
  have z0 := nz x _ _ ei
  have z1 := nz u₁ _ _ ea
  have z2 := nz u₂ _ _ eb
  have z3 := nz w₁ _ _ ew
  have z4 := nz s₁ _ _ es
  have n3 : w₁≠x := wx
  have n4 : s₁≠x := sx
  clear c1 h1 oA
  apply S.six114 t (u₁:=x) (u₂:=u₁) (u₃:=u₂) (u₄:=w₁) (u₅:=s₁) (u₆:=z)
  · intro y my
    simp at my
    rcases my with rfl|rfl|rfl|rfl|rfl|rfl
    · exact f.hj
    · exact e1.1
    · exact e2.1
    · exact (t.atoms _).mp mw
    · exact (t.atoms _).mp ms
    · exact hz
  simp [n1,n2,n3,n4,n12,w1,w2,s1,s2,ws,z0,z1,z2,z3,z4,Ne.symm n1,Ne.symm n2,Ne.symm n3,
    Ne.symm n4,Ne.symm n12,Ne.symm w1,Ne.symm w2,Ne.symm s1,Ne.symm s2,Ne.symm ws,Ne.symm z0,
    Ne.symm z1,Ne.symm z2,Ne.symm z3,Ne.symm z4]

/-- In the middle case the reflection F-(A-h)+i of an edge hi on the d side uses j. -/
theorem midUse115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (mh : h=a ∨ h=b ∨ h=c) (mi : i=a ∨ i=b ∨ i=c) (mj : j=a ∨ j=b ∨ j=c)
    (hi : h≠i) (hj : h≠j) (ij : i≠j) (mid : A-h=S.F-(A-h))
    (thi : S.Together (A+d) h i) : S.Uses (S.F-(A-h)+i) j := by
  have ai := S.rowAtom114 f mi
  have ri := (f.rows i ai).mpr mi
  have rh := (f.rows h (S.rowAtom114 f mh)).mpr mh
  have qi := S.reflect t.asym ri
  have qh := S.reflect t.asym rh
  have two := S.mirrorTwo113 t vis nc f.hj (S.triEntry113 f (S.rowAtom114 f mh) mh)
    (by simpa using n) ai hi (by rw [show A-h+h-i=A-i by omega];exact ri)
    (by intro e;apply hi;omega)
  have nd := S.sub3_114 f
  simp at nd
  have only : ∀ z, S.Atom z → S.Uses (S.F-(A-h)+i) z → z=x ∨ z=j := by
    intro z hz uz
    by_cases zh : z=h
    · rw [zh] at uz;exact (qi.1.1 (S.via uz (by omega))).elim
    by_cases zi : z=i
    · rw [zi] at uz;exact (qh.1.1 (S.via uz (by omega))).elim
    by_cases zd : z=d
    · rw [zd] at uz;exact (S.gap (S.via (S.add uz thi) (by omega))).elim
    by_cases zx : z=x
    · exact .inl zx
    right
    have gz := f.gen z hz
    have mz : z=a ∨ z=b ∨ z=c := by
      rcases gz with e|e|e|e|e
      · exact .inr (.inr e)
      · exact .inl e
      · exact .inr (.inl e)
      · exact (zx e).elim
      · exact (zd e).elim
    rcases cover115 ⟨nd.1.1,nd.1.2,nd.2⟩ mh mi mj (Ne.symm hi) (Ne.symm hj) ij mz with e|e|e
    · exact (zh e).elim
    · exact (zi e).elim
    · exact e
  apply Classical.byContradiction
  intro nj
  have le := numAtMost (q:=S.Uses (S.F-(A-h)+i)) t.nd [x] (by
    intro w mw uw
    rcases only w ((t.atoms _).mp mw) uw with e|e
    · simp [e]
    · rw [e] at uw;exact (nj uw).elim)
  unfold occ at two
  simp at le
  omega

/-- E86 count_edges §2 (end): with a two-edge path on one side, W is a pure power. -/
theorem wPure115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) (hu : S.Atom u) (ug : u=x ∨ u=d)
    (mh : h=a ∨ h=b ∨ h=c) (mi : i=a ∨ i=b ∨ i=c) (mj : j=a ∨ j=b ∨ j=c)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (thi : S.Together (A+u) h i) (thj : S.Together (A+u) h j)
    (nij : ¬S.Together (A+u) i j)
    {s s' : Int} (ms : s=a ∨ s=b ∨ s=c) (ms' : s'=a ∨ s'=b ∨ s'=c) (ss : s≠s')
    (bW : S.Both s s' (S.F-A+d)) : False := by
  have heavy := S.pathHeavy115 t vis nc f n hu mh mi mj hi hj ij thi thj nij
  have nd := S.sub3_114 f
  have nd' := nd
  simp at nd'
  obtain ⟨t0,mt0,t0s,t0s'⟩ := third114 nd ms ms' (Ne.symm ss)
  obtain ⟨mW,_,_⟩ := S.common113 t f
  have at0 := S.rowAtom114 f mt0
  have uWs : S.Uses (S.F-A+d) s := (bW s (S.rowAtom114 f ms)).mpr (by simp)
  have uWs' : S.Uses (S.F-A+d) s' := (bW s' (S.rowAtom114 f ms')).mpr (by simp)
  have c2 : 3≤S.occ g (S.F-(A-t0)+d) := by
    rw [show S.F-(A-t0)+d=S.F-A+d+t0 by omega]
    exact S.occThree113 t (S.rowAtom114 f ms) (S.rowAtom114 f ms') at0
      (S.usesMore uWs (S.via at0.1 (by omega))) (S.usesMore uWs' (S.via at0.1 (by omega)))
      (S.via mW (by omega)) ss (Ne.symm t0s') (Ne.symm t0s)
  apply S.costHH115 t vis nc f n mh mt0 (.inl rfl) (.inr rfl) ((t.atoms _).mpr hu)
    ((t.atoms _).mpr f.hk) ?_ heavy c2
  rintro ⟨e1,e2⟩
  rcases cover115 ⟨nd'.1.1,nd'.1.2,nd'.2⟩ mh mi mj (Ne.symm hi) (Ne.symm hj) ij mt0 with h0|h0|h0
  · -- t0 = h: the middle case
    rw [h0] at e1
    rw [e2] at thi thj nij
    obtain ⟨u1,u2⟩ : S.Uses (S.F-(A-h)+i) j ∧ S.Uses (S.F-(A-h)+j) i :=
      ⟨S.midUse115 t vis nc f n mh mi mj hi hj ij e1 thi,
       S.midUse115 t vis nc f n mh mj mi hj hi (Ne.symm ij) e1 thj⟩
    exact S.gap (S.via (S.add u1 u2) (by omega))
  · -- t0 = i
    rw [h0] at e1 t0s t0s'
    rw [e2] at nij
    have js : j=s ∨ j=s' := by
      rcases cover115 ⟨nd'.1.1,nd'.1.2,nd'.2⟩ mi ms ms' (Ne.symm t0s) (Ne.symm t0s') ss mj
        with e|e|e
      · exact (ij e.symm).elim
      · exact .inl e
      · exact .inr e
    have uWj : S.Uses (S.F-A+d) j := by
      rcases js with e|e
      · rw [e];exact uWs
      · rw [e];exact uWs'
    exact nij (S.via (S.add uWj (S.rowAtom114 f mh).1) (by omega))
  · -- t0 = j
    rw [h0] at e1 t0s t0s'
    rw [e2] at nij
    have is : i=s ∨ i=s' := by
      rcases cover115 ⟨nd'.1.1,nd'.1.2,nd'.2⟩ mj ms ms' (Ne.symm t0s) (Ne.symm t0s') ss mi
        with e|e|e
      · exact (ij e).elim
      · exact .inl e
      · exact .inr e
    have uWi : S.Uses (S.F-A+d) i := by
      rcases is with e|e
      · rw [e];exact uWs
      · rw [e];exact uWs'
    exact nij (S.via (S.add uWi (S.rowAtom114 f mh).1) (by omega))

end
end P20.NS
