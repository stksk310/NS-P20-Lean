module

public import P20.ThreeInput.Edge115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u : Int}

theorem togSymm115 (e : S.Together v i j) : S.Together v j i := S.via e (by omega)

theorem atomSplit115 (hj : S.Atom j) (hh : S.Atom h) (ne : j≠h) : ¬S.mem (j-h) := by
  intro m
  rcases hj.2.2 h (j-h) hh.1 m (by omega) with e|e
  · have := hh.2.1;omega
  · omega

theorem sum3_115 (nd : [a,b,c].Nodup) (mi : i=a ∨ i=b ∨ i=c) (mj : j=a ∨ j=b ∨ j=c)
    (mh : h=a ∨ h=b ∨ h=c) (ij : i≠j) (ih : i≠h) (jh : j≠h) : i+j+h=a+b+c := by
  simp at nd
  rcases mi with rfl|rfl|rfl <;> rcases mj with rfl|rfl|rfl <;> rcases mh with rfl|rfl|rfl <;>
    omega

/-- Two of the three returns A-i+u are light (budget across row colours). -/
theorem lightTwo115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) (mu : u∈g) :
    ∃ i j, (i=a ∨ i=b ∨ i=c) ∧ (j=a ∨ j=b ∨ j=c) ∧ i≠j ∧
      S.occ g (A-i+u)≤2 ∧ S.occ g (A-j+u)≤2 := by
  have nd := S.sub3_114 f
  simp at nd
  have hh (i j : Int) (mi : i=a ∨ i=b ∨ i=c) (mj : j=a ∨ j=b ∨ j=c) (ne : i≠j)
      (c1 : 3≤S.occ g (A-i+u)) (c2 : 3≤S.occ g (A-j+u)) : False :=
    S.costHH115 t vis nc f n mi mj (.inl rfl) (.inl rfl) mu mu
      (fun e => ne (by omega)) c1 c2
  by_cases ha : 3≤S.occ g (A-a+u)
  · refine ⟨b,c,by simp,by simp,by omega,?_,?_⟩
    · by_cases h2 : 3≤S.occ g (A-b+u)
      · exact (hh a b (by simp) (by simp) (by omega) ha h2).elim
      · omega
    · by_cases h2 : 3≤S.occ g (A-c+u)
      · exact (hh a c (by simp) (by simp) (by omega) ha h2).elim
      · omega
  by_cases hb : 3≤S.occ g (A-b+u)
  · refine ⟨a,c,by simp,by simp,by omega,by omega,?_⟩
    by_cases h2 : 3≤S.occ g (A-c+u)
    · exact (hh b c (by simp) (by simp) (by omega) hb h2).elim
    · omega
  exact ⟨a,b,by simp,by simp,by omega,by omega,by omega⟩

theorem cover115 (nd : a≠b ∧ a≠c ∧ b≠c) (ms : s=a ∨ s=b ∨ s=c) (m1 : i=a ∨ i=b ∨ i=c)
    (m2 : j=a ∨ j=b ∨ j=c) (n1 : i≠s) (n2 : j≠s) (n12 : i≠j) (mz : z=a ∨ z=b ∨ z=c) :
    z=s ∨ z=i ∨ z=j := by
  rcases ms with rfl|rfl|rfl <;> rcases m1 with rfl|rfl|rfl <;> rcases m2 with rfl|rfl|rfl <;>
    rcases mz with rfl|rfl|rfl <;> simp_all

/-- The words of H=F-A+a+b+c when H avoids the outer atom u. -/
theorem hWords115 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A)
    (side : (u=x ∧ r=d) ∨ (u=d ∧ r=x)) (noU : ¬S.Uses (S.F-A+a+b+c) u) :
    ∀ s, (s=a ∨ s=b ∨ s=c) → ∃ L w : Nat, S.F-A+a+b+c=mult s (L+1)+mult r w := by
  intro s ms
  obtain ⟨s₁,s₂,m1,m2,n1,n2,n12,e⟩ := others115 (S.sub3_114 f) ms
  have r1 := S.reflect t.asym ((f.rows s₁ (S.rowAtom114 f m1)).mpr m1)
  have r2 := S.reflect t.asym ((f.rows s₂ (S.rowAtom114 f m2)).mpr m2)
  have as := S.rowAtom114 f ms
  have a2 := S.rowAtom114 f m2
  have mem : S.mem (S.F-A+a+b+c-s) :=
    S.via (r1.1.2 _ a2.1 a2.2.1) (by omega)
  have o1 := S.outside114 f m1
  have o2 := S.outside114 f m2
  have o0 := S.outside114 f ms
  have nd := S.sub3_114 f
  simp at nd
  obtain ⟨L,w,eq⟩ := S.twoWord113 (i:=s) (y:=r) mem (by
    intro z hz uz
    have gz := f.gen z hz
    by_cases z1 : z=s₁
    · exact (r2.1.1 (S.via uz (by omega))).elim
    by_cases z2 : z=s₂
    · exact (r1.1.1 (S.via uz (by omega))).elim
    by_cases zu : z=u
    · exact (noU (S.via (S.add uz as.1) (by omega))).elim
    have nd5 := f.nd
    simp at nd5
    have cov (zI : z=a ∨ z=b ∨ z=c) : z=s ∨ z=r := by
      rcases cover115 ⟨nd.1.1,nd.1.2,nd.2⟩ ms m1 m2 n1 n2 n12 zI with h|h|h
      · exact .inl h
      · exact (z1 h).elim
      · exact (z2 h).elim
    clear ms m1 m2 n1 n2 n12 o0 o1 o2 e
    rcases gz with h|h|h|h|h
    · exact cov (.inr (.inr h))
    · exact cov (.inl h)
    · exact cov (.inr (.inl h))
    · right
      rcases side with ⟨e1,e2⟩|⟨e1,e2⟩
      · exact (zu (h.trans e1.symm)).elim
      · rw [h,e2]
    · right
      rcases side with ⟨e1,e2⟩|⟨e1,e2⟩
      · rw [h,e2]
      · exact (zu (h.trans e1.symm)).elim)
  exact ⟨L,w,by rw [nextMult];omega⟩

set_option maxHeartbeats 1000000 in
/-- E86 count_triangle §1: a triangle on the side u (the other outer atom r). -/
theorem triCore115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (side : (u=x ∧ r=d) ∨ (u=d ∧ r=x))
    (tab : S.Together (A+u) a b) (tbc : S.Together (A+u) b c)
    (tac : S.Together (A+u) a c) :
    ¬S.Uses (S.F-A+a+b+c) u ∧
    (∀ s, (s=a ∨ s=b ∨ s=c) → ∃ L w : Nat, S.F-A+a+b+c=mult s (L+1)+mult r w) ∧
    S.mem (A+u-a-b-c) ∧ ∃ h, (h=a ∨ h=b ∨ h=c) ∧ S.Single (A+u-a-b-c) h := by
  have nd := S.sub3_114 f
  have nd5 := f.nd
  simp at nd nd5
  have hu : S.Atom u := by
    rcases side with ⟨e,_⟩|⟨e,_⟩
    · rw [e];exact f.hj
    · rw [e];exact f.hk
  have hr : S.Atom r := by
    rcases side with ⟨_,e⟩|⟨_,e⟩
    · rw [e];exact f.hk
    · rw [e];exact f.hj
  have mu := (t.atoms _).mpr hu
  have tog : ∀ i j, (i=a ∨ i=b ∨ i=c) → (j=a ∨ j=b ∨ j=c) → i≠j → S.Together (A+u) i j := by
    intro i j mi mj ne
    rcases mi with rfl|rfl|rfl <;> rcases mj with rfl|rfl|rfl
    all_goals first
      | exact (ne rfl).elim
      | assumption
      | exact S.togSymm115 (by assumption)
  obtain ⟨i,j,mi,mj,ij,li,lj⟩ := S.lightTwo115 t vis nc f n mu
  obtain ⟨h,mh,hi',hj'⟩ := third114 (S.sub3_114 f) mi mj (Ne.symm ij)
  have ai := S.rowAtom114 f mi
  have aj := S.rowAtom114 f mj
  have ah := S.rowAtom114 f mh
  have onlyI : ∀ z, S.Atom z → S.Uses (A-i+u) z → z=j ∨ z=h :=
    S.onlyTwo114 t li aj ah (S.via (tog i j mi mj ij) (by omega))
      (S.via (tog i h mi mh (Ne.symm hi')) (by omega)) (Ne.symm hj')
  have onlyJ : ∀ z, S.Atom z → S.Uses (A-j+u) z → z=i ∨ z=h :=
    S.onlyTwo114 t lj ai ah (S.via (tog j i mj mi (Ne.symm ij)) (by omega))
      (S.via (tog j h mj mh (Ne.symm hj')) (by omega)) (Ne.symm hi')
  have m0 : S.mem (A+u-i-j) := tog i j mi mj ij
  have s0 : S.Single (A+u-i-j) h := by
    intro z hz uz
    have u1 : S.Uses (A-i+u) z := S.usesMore uz (S.via aj.1 (by omega))
    have u2 : S.Uses (A-j+u) z := S.usesMore uz (S.via ai.1 (by omega))
    rcases onlyI z hz u1 with e|e
    · rcases onlyJ z hz u2 with e'|e'
      · omega
      · exact e'
    · exact e
  have pos : A+u-i-j≠0 := by
    intro e
    have := tog i h mi mh (Ne.symm hi')
    exact S.atomSplit115 aj ah (Ne.symm hj') (S.via this (by omega))
  have uh := S.singleUses115 m0 pos s0
  have sum : i+j+h=a+b+c := sum3_115 (S.sub3_114 f) mi mj mh ij (Ne.symm hi') (Ne.symm hj')
  have mR : S.mem (A+u-a-b-c) := S.via uh (by omega)
  have sR : S.Single (A+u-a-b-c) h := S.belowSingle (S.via ah.1 (by omega)) s0
  have noU : ¬S.Uses (S.F-A+a+b+c) u := fun e => S.gap (S.via (S.add e mR) (by omega))
  exact ⟨noU,S.hWords115 t f side noU,mR,h,mh,sR⟩

/-- E86 count_triangle §2: no triangle on the x side. -/
theorem triX115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (tab : S.Together (A+x) a b) (tbc : S.Together (A+x) b c)
    (tac : S.Together (A+x) a c) : False := by
  obtain ⟨noU,words,_,_⟩ := S.triCore115 t vis nc f n (.inl ⟨rfl,rfl⟩) tab tbc tac
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  have nd := S.sub3_114 f
  simp at nd
  have tog : ∀ i j, (i=a ∨ i=b ∨ i=c) → (j=a ∨ j=b ∨ j=c) → i≠j → S.Together (A+x) i j := by
    intro i j mi mj ne
    rcases mi with rfl|rfl|rfl <;> rcases mj with rfl|rfl|rfl
    all_goals first
      | exact (ne rfl).elim
      | assumption
      | exact S.togSymm115 (by assumption)
  have iso : ∀ s, (s=a ∨ s=b ∨ s=c) → S.isoD115 A x d s := by
    intro s ms j hj jx jd js e
    have mj : j=a ∨ j=b ∨ j=c := by have := f.gen j hj;omega
    exact S.disjoint113 t nc f (S.rowAtom114 f ms) hj ms mj (Ne.symm js)
      (tog s j ms mj (Ne.symm js)) e
  -- every critical multiple of a row uses x
  have cxs : ∀ s, (s=a ∨ s=b ∨ s=c) → ∃ m : Nat, S.Critical s (m+1) ∧
      S.Uses (mult s (m+1)) x := by
    intro s ms
    obtain ⟨m,θ,θk,cr,e⟩ := S.dIso115 f eA cx ms (iso s ms)
    refine ⟨m,cr,?_⟩
    have := mult_split x θ (k-θ-1)
    have := mult_split x (θ+(k-θ-1)) 1
    rw [show θ+(k-θ-1)+1=k by omega] at this
    unfold Uses
    exact S.via (S.add (S.mult_mem f.hj.1 (k-θ-1)) f.hk.1)
      (by simp [mult,line] at *;omega)
  obtain ⟨L₁,w₁,e₁⟩ := words a (by simp)
  obtain ⟨L₂,w₂,e₂⟩ := words b (by simp)
  have key (i j : Int) (mi : i=a ∨ i=b ∨ i=c) (ne : i≠j) {L M wi wj : Nat}
      (ei : S.F-A+a+b+c=mult i (L+1)+mult d wi) (ej : S.F-A+a+b+c=mult j (M+1)+mult d wj)
      (hj : S.Atom j) (le : wi≤wj) : False := by
    obtain ⟨m,cr,ux⟩ := cxs i mi
    have uj : S.Uses (mult i (L+1)) j := by
      have := S.diffMult f.hk.1 le
      unfold Uses
      exact S.via (S.add (S.mult_mem hj.1 M) this) (by rw [nextMult] at *;omega)
    have ge : m+1≤L+1 := by
      apply Nat.le_of_not_lt
      intro lt
      exact ne (S.shortSingle cr lt j hj uj).symm
    exact noU (S.usesMore ux (S.via (S.add (S.diffMult (S.rowAtom114 f mi).1 ge)
      (S.mult_mem f.hk.1 wi)) (by omega)))
  by_cases le : w₁≤w₂
  · exact key a b (by simp) (by omega) e₁ e₂ f.hx le
  · exact key b a (by simp) (by omega) e₂ e₁ f.ha (by omega)

/-- Row membership, kept opaque to omega. -/
def Row115 (a b c i : Int) : Prop := i=a ∨ i=b ∨ i=c

/-- Two empty columns cannot coexist with the triple column. -/
theorem emptyTwo115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) (hu : S.Atom u) (hv : S.Atom v)
    (uv : u≠v) (eu : ∀ q k, ¬S.Entry q k u) (ev : ∀ q k, ¬S.Entry q k v) : False := by
  have ea := S.triEntry113 f f.ha (.inl rfl)
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ea,by simpa using n⟩
  obtain ⟨e₀,me,ex,⟨q₀,k₀,hq₀,ee⟩,alle⟩ := S.mono113 t nc f.hj ea (by simpa using n)
  have exe : S.exclusive113 (A-a) e₀ := ⟨(t.atoms _).mp me,⟨q₀,k₀,hq₀,ee⟩,alle⟩
  obtain ⟨w₁,s₁,mw,ms,wx,sx,⟨q₁,k₁,ew⟩,⟨q₂,k₂,es⟩,w1,_,s1,_,ws⟩ :=
    S.crowd114 t vis nc f n exe exe
  have xu : x≠u := fun e => eu _ _ (e ▸ ea)
  have xv : x≠v := fun e => ev _ _ (e ▸ ea)
  have eu0 : e₀≠u := fun e => eu _ _ (e ▸ ee)
  have ev0 : e₀≠v := fun e => ev _ _ (e ▸ ee)
  have wu : w₁≠u := fun e => eu _ _ (e ▸ ew)
  have wv : w₁≠v := fun e => ev _ _ (e ▸ ew)
  have su : s₁≠u := fun e => eu _ _ (e ▸ es)
  have sv : s₁≠v := fun e => ev _ _ (e ▸ es)
  apply S.six114 t (u₁:=x) (u₂:=e₀) (u₃:=w₁) (u₄:=s₁) (u₅:=u) (u₆:=v)
  · intro z mz
    simp at mz
    rcases mz with rfl|rfl|rfl|rfl|rfl|rfl
    · exact f.hj
    · exact exe.1
    · exact (t.atoms _).mp mw
    · exact (t.atoms _).mp ms
    · exact hu
    · exact hv
  simp
  omega

theorem multLe115 (hs : S.Atom y) {n m : Nat} (le : n≤m) : mult y n≤mult y m := by
  have := S.pos (S.diffMult hs.1 le)
  omega

theorem critLe115 (cr : S.Critical y (m+1)) (hj : S.Atom j) (ne : j≠y) {L : Nat}
    (u : S.Uses (mult y L) j) : m+1≤L := by
  apply Nat.le_of_not_lt
  intro lt
  exact ne (S.shortSingle cr lt j hj u)


theorem multNat115 (y : Int) (n : Nat) : mult y n=n*y := by
  induction n with
  | zero => simp [mult,line]
  | succ n ih => rw [nextMult,ih];simp [Int.add_mul]

theorem multInj115 {y z : Int} {n : Nat} (pn : 0<n) (e : mult y n=mult z n) : y=z := by
  rw [multNat115,multNat115] at e
  exact Int.eq_of_mul_eq_mul_left (by omega) e

/-- Pure-power arithmetic closing E86 count_triangle §3. -/
theorem fractions115 {a b c x d C : Int} {k α β γ : Nat}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (k3 : 3≤k)
    (a3 : 3*a≤C) (b3 : 3*b≤C) (c3 : 3*c≤C)
    (a4 : 4≤α → 4*a≤C) (b4 : 4≤β → 4*b≤C) (c4 : 4≤γ → 4*c≤C)
    (a5 : 5≤α → 5*a≤C) (b5 : 5≤β → 5*b≤C) (c5 : 5≤γ → 5*c≤C)
    (a6 : 6≤α → 6*a≤C) (b6 : 6≤β → 6*b≤C) (c6 : 6≤γ → 6*c≤C)
    (al : 3≤α) (bl : 3≤β) (cl : 3≤γ) (ab : α≠β) (ac : α≠γ) (bc : β≠γ)
    (ak : α≠k+1) (bk : β≠k+1) (ck : γ≠k+1)
    (x4 : 4≤k → 5*x≤C) (x3 : k=3 → 4*x=C) (sum : C-x+d=a+b+c) : False := by
  omega

/-- If H were the shared critical multiple, a mixed reflection would be pure. -/
theorem hNotC115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (F3 : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (ret : ∀ s, Row115 a b c s → ∃ m : Nat, 2≤m ∧ S.Critical s (m+1) ∧ A+x=mult s (m+1))
    (e0 : S.F-A+a+b+c=A+x) : False := by
  obtain ⟨j,mj,ja,co⟩ := S.otherRow114 F3 a
  obtain ⟨hh,mh,ha,hj⟩ := third114 (S.sub3_114 F3) (by simp) mj ja
  have aj := S.rowAtom114 F3 mj
  have rj := (F3.rows j aj).mpr mj
  have sumr := sum3_115 (S.sub3_114 F3) (show a=a ∨ a=b ∨ a=c by simp) mj mh
    (Ne.symm ja) (Ne.symm ha) (Ne.symm hj)
  obtain ⟨mm,m2,crs,es⟩ := ret hh mh
  clear mj mh
  have two := S.mirrorTwo113 t vis nc F3.hj (S.triEntry113 F3 F3.ha (.inl rfl))
    (by simpa using n) aj (Ne.symm ja) (by rw [show A-a+a-j=A-j by omega];exact rj) (by omega)
  have sg : S.Single (S.F-(A-a)+j) hh := by
    rw [show S.F-(A-a)+j=mult hh mm by rw [nextMult] at es;omega]
    exact S.shortSingle crs (by omega)
  have := S.occSingle115 t sg
  omega

theorem dist5_115 (nd : [a,b,c,x,d].Nodup) :
    a≠b ∧ a≠c ∧ b≠c ∧ a≠x ∧ b≠x ∧ c≠x := by
  simp at nd
  exact ⟨nd.1.1,nd.1.2.1,nd.2.1.1,nd.1.2.2.1,nd.2.1.2.1,nd.2.2.1.1⟩

/-- Three rows sharing the critical multiple of x cannot sum to more than A. -/
theorem shared115 (F3 : S.Triad113 a b c x d A) {αa αb αc k : Nat}
    (eqa : A+x=mult a (αa+1)) (eqb : A+x=mult b (αb+1)) (eqc : A+x=mult c (αc+1))
    (a2 : 2≤αa) (b2 : 2≤αb) (c2 : 2≤αc) (Cx : A+x=mult x (k+1)) (k3 : 3≤k)
    (sum : A+d=a+b+c) : False := by
  obtain ⟨ab,ac,bc,ax,bx,cx⟩ := dist5_115 F3.nd
  have ne (y z : Int) {α β : Nat} (ey : A+x=mult y (α+1)) (ez : A+x=mult z (β+1))
      (yz : y≠z) : α≠β := by
    intro e;subst e;exact yz (multInj115 (by omega) (ey.symm.trans ez))
  have lit (y : Int) (hy : S.Atom y) {α : Nat} (ey : A+x=mult y (α+1)) (r : Nat)
      (h : r≤α+1) : (r:Int)*y≤A+x := by
    rw [←multNat115,ey];exact S.multLe115 hy h
  have kx4 : 4≤k → 5*x≤A+x := fun h => by
    have := lit x F3.hj Cx 5 (by omega);simpa using this
  have kx3 : k=3 → 4*x=A+x := fun h => by rw [Cx,h,multNat115];simp
  have nab := ne a b eqa eqb ab
  have nac := ne a c eqa eqc ac
  have nbc := ne b c eqb eqc bc
  have nax := ne a x eqa Cx ax
  have nbx := ne b x eqb Cx bx
  have ncx := ne c x eqc Cx cx
  have al : 3≤αa+1 := Nat.succ_le_succ a2
  have bl : 3≤αb+1 := Nat.succ_le_succ b2
  have cl : 3≤αc+1 := Nat.succ_le_succ c2
  have e1 : αa+1≠αb+1 := fun e => nab (Nat.succ.inj e)
  have e2 : αa+1≠αc+1 := fun e => nac (Nat.succ.inj e)
  have e3 : αb+1≠αc+1 := fun e => nbc (Nat.succ.inj e)
  have e4 : αa+1≠k+1 := fun e => nax (Nat.succ.inj e)
  have e5 : αb+1≠k+1 := fun e => nbx (Nat.succ.inj e)
  have e6 : αc+1≠k+1 := fun e => ncx (Nat.succ.inj e)
  have sm : A+x-x+d=a+b+c := by rw [Int.add_sub_cancel];exact sum
  exact fractions115 (k:=k) (α:=αa+1) (β:=αb+1) (γ:=αc+1) F3.ha.2.1 F3.hx.2.1 F3.hi.2.1
    F3.hk.2.1 k3 (lit a F3.ha eqa 3 al) (lit b F3.hx eqb 3 bl) (lit c F3.hi eqc 3 cl)
    (lit a F3.ha eqa 4) (lit b F3.hx eqb 4) (lit c F3.hi eqc 4)
    (lit a F3.ha eqa 5) (lit b F3.hx eqb 5) (lit c F3.hi eqc 5)
    (lit a F3.ha eqa 6) (lit b F3.hx eqb 6) (lit c F3.hi eqc 6)
    al bl cl e1 e2 e3 e4 e5 e6 kx4 kx3 sm

set_option maxHeartbeats 1000000 in
/-- E86 count_triangle §3: no triangle on the d side. -/
theorem triD115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Stage113 g a b c x d A)
    (col : S.Single (S.F-A+d) x →
      ∃ m k, 0<m ∧ m<k ∧ S.F-A+d=mult x m ∧ A=mult x k ∧ S.Critical x (k+1))
    (tab : S.Together (A+d) a b) (tbc : S.Together (A+d) b c)
    (tac : S.Together (A+d) a c) : False := by
  have F3 := f.toTriad113
  have n := f.count
  obtain ⟨noD,words,mR,h₀,mh₀',sR⟩ := S.triCore115 t vis nc F3 n (.inr ⟨rfl,rfl⟩) tab tbc tac
  have mh₀ : Row115 a b c h₀ := mh₀'
  clear mh₀'
  obtain ⟨k,eA,cx⟩ := S.rowPower115 F3
  have tog : ∀ i j, (Row115 a b c i) → (Row115 a b c j) → i≠j → S.Together (A+d) i j := by
    intro i j mi mj ne
    rcases mi with rfl|rfl|rfl <;> rcases mj with rfl|rfl|rfl
    all_goals first
      | exact (ne rfl).elim
      | assumption
      | exact S.togSymm115 (by assumption)
  have iso : ∀ s, (Row115 a b c s) → S.isoX115 A x d s := by
    intro s ms j hj jx jd js e
    have mj : j=a ∨ j=b ∨ j=c := by have := F3.gen j hj;omega
    exact S.disjoint113 t nc F3 (S.rowAtom114 F3 ms) hj ms mj (Ne.symm js) e
      (tog s j ms mj (Ne.symm js))
  -- the support of A+x-s
  have isoU : ∀ s, (Row115 a b c s) → ∀ z, S.Atom z → S.Uses (A+x-s) z → z=s ∨ z=d := by
    intro s ms z hz uz
    have hp := (F3.rows s (S.rowAtom114 F3 ms)).mpr ms
    by_cases zs : z=s
    · exact .inl zs
    by_cases zd : z=d
    · exact .inr zd
    have zx : z≠x := by
      intro e;rw [e] at uz;exact S.noLoop hp.1 x (S.via uz (by omega))
    exact ((iso s ms z hz zx zd zs) (S.via uz (by omega))).elim
  have crit : ∀ s, (Row115 a b c s) → ∃ m : Nat, S.Critical s (m+1) := by
    intro s ms
    obtain ⟨m,cr⟩ := S.criticalExists (S.rowAtom114 F3 ms) F3.hk
      (Ne.symm (S.outside114 F3 ms).2)
    have := cr.1.1
    exact ⟨m-1,by rw [show m-1+1=m by omega];exact cr⟩
  -- Step 1: a dominated row has its critical multiple inside H, hence free of d
  have dom : ∀ s s', (Row115 a b c s) → (Row115 a b c s') → s≠s' →
      ∀ {L L' w w' : Nat}, S.F-A+a+b+c=mult s (L+1)+mult x w →
      S.F-A+a+b+c=mult s' (L'+1)+mult x w' → w≤w' →
      ∀ {m : Nat}, S.Critical s (m+1) → m≤L ∧ ¬S.Uses (mult s (m+1)) d := by
    intro s s' ms ms' ne L L' w w' e e' le m cr
    have as' := S.rowAtom114 F3 ms'
    have us' : S.Uses (mult s (L+1)) s' :=
      S.via (S.add (S.mult_mem as'.1 L') (S.diffMult F3.hj.1 le)) (by rw [nextMult] at *;omega)
    have ge := S.critLe115 cr as' (Ne.symm ne) us'
    refine ⟨by omega,fun ud => noD (S.usesMore ud ?_)⟩
    exact S.via (S.add (S.diffMult (S.rowAtom114 F3 ms).1 ge) (S.mult_mem F3.hj.1 w))
      (by omega)
  -- Step 2: for such a row the word A+x = u s + v d has u+1 ≤ α
  have small : ∀ s, (Row115 a b c s) → ∀ {m uu vv : Nat}, S.Critical s (m+1) →
      ¬S.Uses (mult s (m+1)) d → A+x=mult s (uu+1)+mult d vv → uu≤m := by
    intro s ms m uu vv cr nd e
    have as := S.rowAtom114 F3 ms
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨_,ww,hw,nw⟩ := cr.1
    cases ww with
    | nil =>
      have e0 := hw.2
      have := posMult as.2.1 (show 0<m+1 by omega)
      rw [List.sum_nil] at e0
      omega
    | cons b ww =>
      have hb := hw.1 b (by simp [Row115])
      have bs : b≠s := fun e => nw (by simp [e])
      have ub : S.Uses (mult s (m+1)) b := (S.fullSupport hb).mpr ⟨_,hw,by simp⟩
      have u2 : S.Uses (A+x-s) b := by
        unfold Uses at ub ⊢
        exact S.via (S.add (S.add ub (S.diffMult as.1 (show m+1≤uu by omega)))
          (S.mult_mem F3.hk.1 vv)) (by rw [nextMult] at e;omega)
      rcases isoU s ms b hb u2 with e1|e1
      · exact bs e1
      · rw [e1] at ub;exact nd ub
  -- Step 3: comparing the d-coefficients
  have vmax : ∀ s s', (Row115 a b c s) → (Row115 a b c s') → s≠s' →
      ∀ {m uu vv uu' vv' : Nat}, S.Critical s (m+1) → ¬S.Uses (mult s (m+1)) d →
      A+x=mult s (uu+1)+mult d vv → A+x=mult s' (uu'+1)+mult d vv' → vv'≤vv := by
    intro s s' ms ms' ne m uu vv uu' vv' cr nd e e'
    have sm := small s ms cr nd e
    apply Nat.le_of_not_lt
    intro lt
    have ud : S.Uses (mult s (uu+1)) d := by
      unfold Uses
      have dm := S.diffMult F3.hk.1 (show vv+1≤vv' by omega)
      have := nextMult d vv
      exact S.via (S.add (S.mult_mem (S.rowAtom114 F3 ms').1 (uu'+1)) dm)
        (by omega)
    have ge := S.critLe115 cr F3.hk (Ne.symm (S.outside114 F3 ms).2) ud
    have : uu=m := by omega
    subst this
    exact nd ud
  obtain ⟨La,wa,ea⟩ := words a (by simp [Row115])
  obtain ⟨Lb,wb,eb⟩ := words b (by simp [Row115])
  obtain ⟨Lc,wc,ec⟩ := words c (by simp [Row115])
  obtain ⟨ua,va,xa⟩ := S.xIso115 F3 (by simp [Row115]) (iso a (by simp [Row115]))
  obtain ⟨ub,vb,xb⟩ := S.xIso115 F3 (by simp [Row115]) (iso b (by simp [Row115]))
  obtain ⟨uc,vc,xc⟩ := S.xIso115 F3 (by simp [Row115]) (iso c (by simp [Row115]))
  -- Step 5/6: once two rows t t' are dominated by the row o, the triangle collapses
  have finish : ∀ ra rb ro, (Row115 a b c ra) → (Row115 a b c rb) → (Row115 a b c ro) →
      ra≠rb → ra≠ro → rb≠ro →
      ∀ {Lt Lt' Lo wt wt' wo ut ut' uo vt vt' vo : Nat},
      S.F-A+a+b+c=mult ra (Lt+1)+mult x wt → S.F-A+a+b+c=mult rb (Lt'+1)+mult x wt' →
      S.F-A+a+b+c=mult ro (Lo+1)+mult x wo → wt≤wo → wt'≤wo →
      A+x=mult ra (ut+1)+mult d vt → A+x=mult rb (ut'+1)+mult d vt' →
      A+x=mult ro (uo+1)+mult d vo →
      (∀ s, (Row115 a b c s) → ∃ m : Nat, 2≤m ∧ S.Critical s (m+1) ∧ A+x=mult s (m+1)) ∧
      ∃ M, S.mem M ∧ M≠0 ∧ S.F-A+a+b+c=A+x+M := by
    intro ra rb ro mt mt' mo tt' to rbo Lt Lt' Lo wt wt' wo ut ut' uo vt vt' vo
      et et' eo lt lt' xt xt' xo
    have at' := S.rowAtom114 F3 mt
    have at'' := S.rowAtom114 F3 mt'
    obtain ⟨m,cr⟩ := crit ra mt
    obtain ⟨m',cr'⟩ := crit rb mt'
    obtain ⟨ml,nd⟩ := dom ra ro mt mo to et eo lt cr
    obtain ⟨ml',nd'⟩ := dom rb ro mt' mo rbo et' eo lt' cr'
    have v1 := vmax ra rb mt mt' tt' cr nd xt xt'
    have v2 := vmax rb ra mt' mt (Ne.symm tt') cr' nd' xt' xt
    have v3 := vmax ra ro mt mo to cr nd xt xo
    have veq : vt=vt' := by omega
    subst vt'
    have u1 : ut=m := by
      have sm := small ra mt cr nd xt
      have ut' : S.Uses (mult ra (ut+1)) rb := S.via (S.mult_mem at''.1 ut') (by
        have := nextMult rb ut'; omega)
      have := S.critLe115 cr at'' (Ne.symm tt') ut'
      omega
    have u2 : ut'=m' := by
      have sm := small rb mt' cr' nd' xt'
      have ut0 : S.Uses (mult rb (ut'+1)) ra := S.via (S.mult_mem at'.1 ut) (by
        have := nextMult ra ut; omega)
      have := S.critLe115 cr' at' tt' ut0
      omega
    subst ut ut'
    -- the d-coefficient vanishes: otherwise both columns are empty
    have v0 : vt=0 := by
      apply Classical.byContradiction
      intro vp
      have empty : ∀ s, (Row115 a b c s) → ∀ {ms : Nat}, S.Critical s (ms+1) →
          ¬S.Uses (mult s (ms+1)) d → A+x=mult s (ms+1)+mult d vt → ∀ q k, ¬S.Entry q k s := by
        intro s ms0 ms cr0 nd0 xs q kk e
        have as := S.rowAtom114 F3 ms0
        have v := S.colValue114 as cr0 e
        have mdv : S.mem (mult d vt) := S.mult_mem F3.hk.1 vt
        have pdv : 0<mult d vt := posMult F3.hk.2.1 (by omega)
        have uk : S.Uses (A+x-s) kk := S.via (e.1.1.2 _ mdv pdv) (by
          have := nextMult s ms; omega)
        rcases isoU s ms0 kk e.2.1 uk with h1|h1
        · rw [h1] at v e
          apply S.noLoop e.1.1 s
          have qp := S.pfPositive e.1.1
          by_cases m0 : ms=0
          · rw [m0] at v;simp [mult,line] at v;have := as.2.1;omega
          exact S.via (S.usesPow as (show 0<ms by omega)) (by omega)
        · rw [h1] at e v
          apply nd0
          exact S.via (e.1.1.2 _ as.1 as.2.1) (by have := nextMult s ms; omega)
      exact S.emptyTwo115 t vis nc F3 n at' at'' tt' (empty ra mt cr nd xt)
        (empty rb mt' cr' nd' xt')
    subst vt
    have vo0 : vo=0 := by omega
    subst vo
    rw [show mult d 0=0 from rfl,Int.add_zero] at xt xt' xo
    -- C_x = C_t does not use d
    have noDx : ¬S.Uses (A+x) d := by
      intro u0;apply nd;rw [show mult ra (m+1)=A+x by omega];exact u0
    have ret : ∀ s, (Row115 a b c s) → ∃ m : Nat, 2≤m ∧ S.Critical s (m+1) ∧
        A+x=mult s (m+1) := by
      intro s ms
      have as := S.rowAtom114 F3 ms
      have hp := (F3.rows s as).mpr ms
      have sg : S.Single (A-s+x) s := by
        intro z hz uz
        rcases isoU s ms z hz (S.via uz (by omega)) with h1|h1
        · exact h1
        · rw [h1] at uz
          exact (noDx (S.usesMore uz (S.via as.1 (by omega)))).elim
      obtain ⟨mm,crs,es⟩ := (S.singleReturn hp.1 F3.hj as).mp sg
      have pp := S.pfPositive hp.1
      have xp := F3.hj.2.1
      have m2 : 2≤mm := by
        apply Classical.byContradiction
        intro lt
        rcases (show mm=0 ∨ mm=1 by omega) with h1|h1
        · rw [h1,multNat115] at es;simp at es;omega
        · have e1 : A-s+x=s := by rw [h1,multNat115] at es;simpa using es
          exact t.no s x as F3.hj (by rw [show s-x=A-s by omega];exact hp)
      exact ⟨mm,m2,crs,by rw [nextMult];omega⟩
    refine ⟨ret,S.F-A+a+b+c-(A+x),?_,?_,by omega⟩
    · exact S.via (S.add (S.diffMult at'.1 (show m+1≤Lt+1 by omega)) (S.mult_mem F3.hj.1 wt))
        (by omega)
    · intro e0
      exact S.hNotC115 t vis nc F3 n ret (by omega)
  -- Step 4: pick the row with the largest x-coefficient in H
  have out : (∀ s, (Row115 a b c s) → ∃ m : Nat, 2≤m ∧ S.Critical s (m+1) ∧ A+x=mult s (m+1)) ∧
      ∃ M, S.mem M ∧ M≠0 ∧ S.F-A+a+b+c=A+x+M := by
    have nd3 := S.sub3_114 F3
    simp at nd3
    by_cases h1 : wb≤wa ∧ wc≤wa
    · exact finish b c a (by simp [Row115]) (by simp [Row115]) (by simp [Row115]) (by omega) (by omega) (by omega)
        eb ec ea h1.1 h1.2 xb xc xa
    by_cases h2 : wa≤wb ∧ wc≤wb
    · exact finish a c b (by simp [Row115]) (by simp [Row115]) (by simp [Row115]) (by omega) (by omega) (by omega)
        ea ec eb h2.1 h2.2 xa xc xb
    exact finish a b c (by simp [Row115]) (by simp [Row115]) (by simp [Row115]) (by omega) (by omega) (by omega)
      ea eb ec (by omega) (by omega) xa xb xc
  obtain ⟨ret,M,mM,M0,eH⟩ := out
  -- Step 9: W uses x, hence W = μx with μ ≥ 2 and R = 0
  have mW := f.pos
  have uWx : S.Uses (S.F-A+d) x := S.via (S.add mM mR) (by omega)
  have sW : S.Single (S.F-A+d) x := by
    rcases f.shape with ⟨y,hy,_,sy⟩|⟨i,j,mi,mj,_,both,_,_⟩
    · have := sy x F3.hj uWx
      rw [this];exact sy
    · have := (both x F3.hj).mp uWx
      have o1 := S.outside114 F3 mi
      have o2 := S.outside114 F3 mj
      simp at this
      omega
  obtain ⟨μ,k',μ0,μk,eW,eA',cx'⟩ := col sW
  have kk : k'=k := Nat.succ.inj (S.criticalUnique cx' cx)
  subst k'
  have sM : S.Single M x := S.belowSingle (S.via (S.add F3.hj.1 mR) (by omega)) sW
  have Mx := S.singleUses115 mM M0 sM
  have μ2 : 2≤μ := by
    have := S.pos (show S.mem (M-x) from Mx)
    have := S.pos mR
    have := F3.hj.2.1
    rcases (show μ=0 ∨ μ=1 ∨ 2≤μ by omega) with h1|h1|h1
    · rw [h1,multNat115] at eW;simp at eW;omega
    · rw [h1,multNat115] at eW;simp at eW;omega
    · exact h1
  have R0 : A+d-a-b-c=0 := by
    apply Classical.byContradiction
    intro ne
    have sRx : S.Single (A+d-a-b-c) x := S.belowSingle (S.via (S.add F3.hj.1 mM) (by omega)) sW
    have := sRx h₀ (S.rowAtom114 F3 mh₀) (S.singleUses115 mR ne sR)
    exact (S.outside114 F3 mh₀).1 this
  -- Step 10: arithmetic of the shared critical multiple
  obtain ⟨αa,a2,_,eqa⟩ := ret a (by simp [Row115])
  obtain ⟨αb,b2,_,eqb⟩ := ret b (by simp [Row115])
  obtain ⟨αc,c2,_,eqc⟩ := ret c (by simp [Row115])
  exact S.shared115 (k:=k) F3 eqa eqb eqc a2 b2 c2 (by rw [nextMult];omega) (by omega) (by omega)

end
end P20.NS
