module

public import P20.ThreeInput.One114

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d : Int}

/-- A mixed-to-mixed input: the return p+i is mixed, j is an input of it,
and the reflected return F-p+j is mixed as well. -/
def mm115 (p i j : Int) : Prop :=
  i≠j ∧ S.P (p+i-j) ∧ ¬ S.pureReturn p i ∧ ¬ S.pureReturn (S.F-p) j

def mmCount115 (g : List Int) (p : Int) := tot g (fun i => num g (S.mm115 p i))

/-- opp113 with the slack of a mixed-to-mixed input made visible. -/
theorem oppMM115 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p)
    (hi : S.Atom i) (hj : S.Atom j) :
    S.weight113 p i j + S.weight113 (S.F-p) j i + 2*bit (S.mm115 p i j)
      ≤ 2 - 2*bit (j=i) := by
  by_cases m : S.mm115 p i j
  · obtain ⟨ne,hP,np,nq⟩ := m
    have pm := S.pointMass t.asym p i j
    rw [hit hP] at pm
    have u1 := bitBounds (S.Uses (p+i) j)
    have u2 := bitBounds (S.Uses (S.F-p+j) i)
    have e1 : bit (S.Uses (p+i) j)=0 := by omega
    have e2 : bit (S.Uses (S.F-p+j) i)=0 := by omega
    unfold weight113
    have m1 : bit (S.mm115 p i j)=1 := hit ⟨ne,hP,np,nq⟩
    have m2 : bit (j=i)=0 := miss (Ne.symm ne)
    rw [e1,e2,m1,m2]
    simp only [np,nq,false_and,miss (show ¬False from id)]
    omega
  rw [miss m]
  have := S.opp113 t nc hp hi hj
  omega

theorem totalMM115 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) :
    S.total113 g p + S.total113 g (S.F-p) + 2*S.mmCount115 g p ≤ 40 := by
  unfold total113 mmCount115 num
  rw [totSwap g g (S.weight113 (S.F-p)),←totMul,←totAdd,←totAdd]
  have b : tot g (fun _ => 8)=40 := by rw [totConst,t.len];decide
  rw [←b]
  apply totLe
  intro i mi
  rw [←totMul,←totAdd,←totAdd]
  have c := totLe (l:=g)
    (w:=fun j => S.weight113 p i j+S.weight113 (S.F-p) j i+2*bit (S.mm115 p i j))
    (v:=fun j => 2-2*bit (j=i))
    (fun j mj => S.oppMM115 t nc hp ((t.atoms _).mp mi) ((t.atoms _).mp mj))
  rw [totSub,totMul,totConst,t.len,show tot g (fun j => bit (j=i))=1 from
    (pointIndicator t.nd i).trans (hit mi)] at c
  rw [show (2*((5:Nat):Int)-2*1)=8 by decide] at c
  simpa only [Int.add_assoc] using c

theorem deficitMM115 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) :
    S.surplus113 g p + S.surplus113 g (S.F-p) + 2*S.mmCount115 g p ≤
    S.deficit113 g p + S.deficit113 g (S.F-p) := by
  have eq (r) : S.surplus113 g r - S.deficit113 g r = S.total113 g r - 20 := by
    have len : tot g (fun _ => 4)=20 := by rw [totConst,t.len];decide
    unfold surplus113 deficit113 total113
    rw [←len,←totSub,←totSub]
    apply totEq
    intro i _
    dsimp only [debt113,val113]
    omega
  have := S.totalMM115 t nc hp
  have := eq p
  have := eq (S.F-p)
  omega

/-- The colour budget with mixed-to-mixed inputs (the h_L of E86 count §1). -/
theorem orbitMM115 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) :
    (p≠S.F-p → S.surplus113 g p + S.surplus113 g (S.F-p) + 2*S.mmCount115 g p
      ≤ 2*num g (S.exclusive113 p)) ∧
    (p=S.F-p → S.surplus113 g p + S.mmCount115 g p ≤ 2*num g (S.exclusive113 p)) := by
  have a := S.deficitMM115 t nc hp
  have hq := S.reflect t.asym hp
  have b := S.payRow113 t hp
  have c := S.payRow113 t hq
  unfold num
  rw [←totMul]
  constructor
  · intro mid
    apply Int.le_trans (show S.surplus113 g p + S.surplus113 g (S.F-p)
      + 2*S.mmCount115 g p ≤ tot g (S.paid113 g p) + tot g (S.paid113 g (S.F-p)) by omega)
    rw [←totAdd]
    apply totLe
    intro z mz
    try dsimp only
    have := bitBounds (S.exclusive113 p z)
    have hz := (t.atoms _).mp mz
    rcases S.paidOne113 t hp hz with no|⟨h0,le,h,i,e,u⟩
    · rcases S.paidOne113 t hq hz with no'|⟨_,le,h,_⟩
      · omega
      rw [hit (S.exFlip113.mp h)]
      omega
    rw [hit h]
    rcases S.paidOne113 t hq hz with no'|⟨h1,le',_,j,f,v⟩
    · omega
    have n : S.paid113 g p z≠2 := fun k => mid (u k _ _ f).symm
    have m : S.paid113 g (S.F-p) z≠2 := fun k => mid (v k _ _ e)
    omega
  intro mid
  have eq := congrArg (S.surplus113 g) mid
  have eq' := congrArg (S.deficit113 g) mid
  apply Int.le_trans (show S.surplus113 g p + S.mmCount115 g p
    ≤ tot g (S.paid113 g p) by omega)
  apply totLe
  intro z mz
  have := bitBounds (S.exclusive113 p z)
  rcases S.paidOne113 t hp ((t.atoms _).mp mz) with no|⟨_,le,h,_⟩
  · omega
  simp only [hit h];omega

theorem mmOne115 (nd : g.Nodup) (mi : i∈g) (mj : j∈g) (m : S.mm115 p i j) :
    1≤S.mmCount115 g p := by
  have nn : ∀ k, 0≤num g (S.mm115 p k) := fun k => (numBounds g _).1
  have a := totalLower (v:=fun k => num g (S.mm115 p k)) nd mi nn
  have b := (numPos nd).mpr ⟨j,mj,m⟩
  unfold mmCount115
  try dsimp only at a
  omega

theorem mmTwo115 (nd : g.Nodup) (mi : i∈g) (mj : j∈g) (mk : k∈g) (ne : j≠k)
    (m : S.mm115 p i j) (m' : S.mm115 p i k) : 2≤S.mmCount115 g p := by
  have nn : ∀ k, 0≤num g (S.mm115 p k) := fun k => (numBounds g _).1
  have a := totalLower (v:=fun k => num g (S.mm115 p k)) nd mi nn
  have b : 1<num g (S.mm115 p i) := by
    apply Classical.byContradiction
    intro h
    exact ne (numUnique nd (by omega) mj mk m m')
  unfold mmCount115
  try dsimp only at a
  omega

theorem mmFlip115 (t : S.LargeAS l g) (mid : p=S.F-p) (m : S.mm115 p i j) :
    S.mm115 p j i := by
  obtain ⟨ne,hP,np,nq⟩ := m
  refine ⟨Ne.symm ne,?_,by rw [mid];exact nq,by rw [←mid];exact np⟩
  rw [show p+j-i=S.F-(p+i-j) by omega]
  exact S.reflect t.asym hP

theorem mmCountTwo115 (t : S.LargeAS l g) (mid : p=S.F-p)
    (mi : i∈g) (mj : j∈g) (m : S.mm115 p i j) : 2≤S.mmCount115 g p := by
  have m' := S.mmFlip115 t mid m
  have nn : ∀ k, 0≤num g (S.mm115 p k) := fun k => (numBounds g _).1
  have ne := m.1
  have b1 := (numPos t.nd).mpr ⟨j,mj,m⟩
  have b2 := (numPos t.nd).mpr ⟨i,mi,m'⟩
  unfold mmCount115
  rw [totPerm (List.perm_cons_erase mi),totCons]
  have mj' := (List.Nodup.mem_erase_iff t.nd).mpr ⟨Ne.symm ne,mj⟩
  have a := totalLower (v:=fun k => num g (S.mm115 p k)) (t.nd.erase i) mj' nn
  try dsimp only at a b1 b2 ⊢
  omega

theorem surplusThree115 (nd : g.Nodup) (mi : i∈g) (mj : j∈g) (mk : k∈g)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    S.val113 g p i + S.val113 g p j + S.val113 g p k-12≤S.surplus113 g p := by
  have mj' := (List.Nodup.mem_erase_iff nd).mpr ⟨Ne.symm ij,mj⟩
  have mk' := (List.Nodup.mem_erase_iff nd).mpr ⟨Ne.symm ik,mk⟩
  have mk'' := (List.Nodup.mem_erase_iff (nd.erase i)).mpr ⟨Ne.symm jk,mk'⟩
  have u := totLe (l:=((g.erase i).erase j).erase k) (w:=fun _ => 0)
    (v:=fun j => max 0 (S.val113 g p j-4)) (fun _ _ => by omega)
  rw [totConst,Int.zero_mul] at u
  unfold surplus113
  rw [totPerm (List.perm_cons_erase mi),totCons,totPerm (List.perm_cons_erase mj'),totCons,
    totPerm (List.perm_cons_erase mk''),totCons]
  omega

theorem mmSwap115 (t : S.LargeAS l g) (m : S.mm115 (S.F-p) i j) : S.mm115 p j i := by
  obtain ⟨ne,hP,np,nq⟩ := m
  refine ⟨Ne.symm ne,?_,by rw [show S.F-(S.F-p)=p by omega] at nq;exact nq,np⟩
  rw [show p+j-i=S.F-(S.F-p+i-j) by omega]
  exact S.reflect t.asym hP

/-- The cost carried by a row colour of the triple column: the row itself costs one,
a heavy return two, a mixed-to-mixed input two, and the colour can pay at most four. -/
theorem colourCost115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (hz : S.Atom z) (e : S.Entry p i z) (n : S.inp g (p+i)=3) :
    (p≠S.F-p → S.surplus113 g p + S.surplus113 g (S.F-p) + 2*S.mmCount115 g p
      ≤ 2*num g (S.exclusive113 p) ∧ num g (S.exclusive113 p)≤2) ∧
    (p=S.F-p → S.surplus113 g p + S.mmCount115 g p ≤ 2*num g (S.exclusive113 p) ∧
      num g (S.exclusive113 p)≤2) ∧ 5≤S.val113 g p i := by
  have r := S.room113 t vis nc hz e n
  have o := S.orbitMM115 t nc e.1
  exact ⟨fun h => ⟨o.1 h,r⟩,fun h => ⟨o.2 h,r⟩,S.largeRow113 t hz e n⟩

/-- Two further heavy returns in the colour of a triple row are impossible. -/
theorem heavyTwo115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (hz : S.Atom z) (e : S.Entry p i z) (n : S.inp g (p+i)=3)
    {r₁ r₂ j₁ j₂ : Int} (h1 : r₁=p ∨ r₁=S.F-p) (h2 : r₂=p ∨ r₂=S.F-p)
    (m1 : j₁∈g) (m2 : j₂∈g)
    (d1 : ¬(r₁=p ∧ j₁=i)) (d2 : ¬(r₂=p ∧ j₂=i)) (d12 : ¬(r₁=r₂ ∧ j₁=j₂))
    (c1 : 3≤S.occ g (r₁+j₁)) (c2 : 3≤S.occ g (r₂+j₂)) : False := by
  obtain ⟨A1,A2,row⟩ := S.colourCost115 t vis nc hz e n
  have mi := (t.atoms _).mpr e.2.1
  have v1 : 6≤S.val113 g r₁ j₁ := by
    have := S.rowBound113 (g:=g) (p:=r₁) (i:=j₁);unfold val113;omega
  have v2 : 6≤S.val113 g r₂ j₂ := by
    have := S.rowBound113 (g:=g) (p:=r₂) (i:=j₂);unfold val113;omega
  have mm0 : 0≤S.mmCount115 g p := by
    unfold mmCount115
    have u := totLe (l:=g) (w:=fun _ => 0) (v:=fun k => num g (S.mm115 p k))
      (fun k _ => (numBounds g (S.mm115 p k)).1)
    rw [totConst,Int.zero_mul] at u
    exact u
  by_cases mid : p=S.F-p
  · obtain ⟨b,cap⟩ := A2 mid
    have e1 : r₁=p := by rcases h1 with h|h <;> omega
    have e2 : r₂=p := by rcases h2 with h|h <;> omega
    rw [e1] at v1
    rw [e2] at v2
    have := S.surplusThree115 (p:=p) t.nd mi m1 m2 (fun h => d1 ⟨e1,h.symm⟩)
      (fun h => d2 ⟨e2,h.symm⟩) (fun h => d12 ⟨e1.trans e2.symm,h⟩)
    omega
  obtain ⟨b,cap⟩ := A1 mid
  have s1 := S.surplusOne113 (g:=g) (p:=p) mi
  have nq : 0≤S.surplus113 g (S.F-p) := by
    unfold surplus113
    have u := totLe (l:=g) (w:=fun _ => 0) (v:=fun k => max 0 (S.val113 g (S.F-p) k-4))
      (fun _ _ => by omega)
    rw [totConst,Int.zero_mul] at u
    exact u
  rcases h1 with h|h <;> rcases h2 with h'|h'
  · rw [h] at v1
    rw [h'] at v2
    have := S.surplusThree115 (p:=p) t.nd mi m1 m2 (fun e => d1 ⟨h,e.symm⟩)
      (fun e => d2 ⟨h',e.symm⟩) (fun e => d12 ⟨h.trans h'.symm,e⟩)
    omega
  · rw [h] at v1
    rw [h'] at v2
    have := S.surplusTwo113 (p:=p) t.nd mi m1 (fun e => d1 ⟨h,e.symm⟩)
    have := S.surplusOne113 (g:=g) (p:=S.F-p) m2
    omega
  · rw [h] at v1
    rw [h'] at v2
    have := S.surplusTwo113 (p:=p) t.nd mi m2 (fun e => d2 ⟨h',e.symm⟩)
    have := S.surplusOne113 (g:=g) (p:=S.F-p) m1
    omega
  · rw [h] at v1
    rw [h'] at v2
    have := S.surplusTwo113 (p:=S.F-p) t.nd m1 m2 (fun e => d12 ⟨h.trans h'.symm,e⟩)
    omega

/-- A heavy return and a mixed-to-mixed input in the colour of a triple row. -/
theorem heavyMM115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (hz : S.Atom z) (e : S.Entry p i z) (n : S.inp g (p+i)=3)
    {r j u w : Int} (h1 : r=p ∨ r=S.F-p) (m1 : j∈g) (d1 : ¬(r=p ∧ j=i))
    (c1 : 3≤S.occ g (r+j)) (mu : u∈g) (mw : w∈g) (m : S.mm115 p u w) : False := by
  obtain ⟨A1,A2,row⟩ := S.colourCost115 t vis nc hz e n
  have mi := (t.atoms _).mpr e.2.1
  have v1 : 6≤S.val113 g r j := by
    have := S.rowBound113 (g:=g) (p:=r) (i:=j);unfold val113;omega
  have nn (q : Int) : 0≤S.surplus113 g q := by
    unfold surplus113
    have u := totLe (l:=g) (w:=fun _ => 0) (v:=fun k => max 0 (S.val113 g q k-4))
      (fun _ _ => by omega)
    rw [totConst,Int.zero_mul] at u
    exact u
  by_cases mid : p=S.F-p
  · obtain ⟨b,cap⟩ := A2 mid
    have two := S.mmCountTwo115 t mid mu mw m
    have e1 : r=p := by rcases h1 with h|h <;> omega
    rw [e1] at v1
    have := S.surplusTwo113 (p:=p) t.nd mi m1 (fun h => d1 ⟨e1,h.symm⟩)
    omega
  obtain ⟨b,cap⟩ := A1 mid
  have one := S.mmOne115 t.nd mu mw m
  rcases h1 with h|h
  · rw [h] at v1
    have := S.surplusTwo113 (p:=p) t.nd mi m1 (fun e => d1 ⟨h,e.symm⟩)
    have := nn (S.F-p)
    omega
  · rw [h] at v1
    have := S.surplusOne113 (g:=g) (p:=p) mi
    have := S.surplusOne113 (g:=g) (p:=S.F-p) m1
    omega

/-- A heavy return in the colour of a triple row forces two exclusive columns. -/
theorem heavyExcl115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (hz : S.Atom z) (e : S.Entry p i z) (n : S.inp g (p+i)=3)
    {r j : Int} (h1 : r=p ∨ r=S.F-p) (m1 : j∈g) (d1 : ¬(r=p ∧ j=i))
    (c1 : 3≤S.occ g (r+j)) : 2≤num g (S.exclusive113 p) := by
  obtain ⟨A1,A2,row⟩ := S.colourCost115 t vis nc hz e n
  have mi := (t.atoms _).mpr e.2.1
  have v1 : 6≤S.val113 g r j := by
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

/-- A mixed-to-mixed input in the colour of a triple row forces two exclusive columns. -/
theorem mmExcl115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (hz : S.Atom z) (e : S.Entry p i z) (n : S.inp g (p+i)=3)
    {u w : Int} (mu : u∈g) (mw : w∈g) (m : S.mm115 p u w) :
    2≤num g (S.exclusive113 p) := by
  obtain ⟨A1,A2,row⟩ := S.colourCost115 t vis nc hz e n
  have mi := (t.atoms _).mpr e.2.1
  have s1 := S.surplusOne113 (g:=g) (p:=p) mi
  have nn (q : Int) : 0≤S.surplus113 g q := by
    unfold surplus113
    have u := totLe (l:=g) (w:=fun _ => 0) (v:=fun k => max 0 (S.val113 g q k-4))
      (fun _ _ => by omega)
    rw [totConst,Int.zero_mul] at u
    exact u
  by_cases mid : p=S.F-p
  · obtain ⟨b,cap⟩ := A2 mid
    have := S.mmCountTwo115 t mid mu mw m
    omega
  obtain ⟨b,cap⟩ := A1 mid
  have := S.mmOne115 t.nd mu mw m
  have := nn (S.F-p)
  omega

theorem twoExcl115 (h : 2≤num g (S.exclusive113 p)) (nd : g.Nodup) :
    ∃ u w, S.exclusive113 p u ∧ S.exclusive113 p w ∧ u≠w := by
  obtain ⟨u,w,_,_,a,b,ne⟩ := numTwo (q:=S.exclusive113 p) nd (by omega)
  exact ⟨u,w,a,b,ne⟩

end
end P20.NS
