module

public import P20.Rectangle.Flat.Final113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d : Int}

/-- Every entry of a column lies on its unique pure return. -/
theorem colValue114 {m : Nat} (hy : S.Atom y) (cr : S.Critical y (m+1))
    (e : S.Entry q i y) : q+i=mult y m := by
  obtain ⟨_,_,n,c,w⟩ := (S.entryIff hy).mp e
  rw [w,Nat.succ.inj (S.criticalUnique c cr)]

theorem allSame114 (w : List Int) (h : ∀ b∈w, b=j) : w.sum=mult j w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.sum_cons,List.length_cons,nextMult,ih (fun c mc => h c (by simp [mc])),
      h b (by simp)]
    omega

theorem rowAtom114 (f : S.Triad113 a b c x d A) (m : i=a ∨ i=b ∨ i=c) : S.Atom i := by
  rcases m with rfl|rfl|rfl
  · exact f.ha
  · exact f.hx
  · exact f.hi

theorem onlyTwo114 (t : S.LargeAS l g) (le : S.occ g v≤2)
    (hy : S.Atom y) (hj : S.Atom j) (uy : S.Uses v y) (uj : S.Uses v j) (ne : y≠j) :
    ∀ z, S.Atom z → S.Uses v z → z=y ∨ z=j := by
  intro z hz uz
  apply Classical.byContradiction
  intro h
  have := S.occThree113 t hy hj hz uy uj uz ne (by omega) (by omega)
  omega

theorem occFour114 (t : S.LargeAS l g)
    (ha : S.Atom a) (hb : S.Atom b) (hc : S.Atom c) (hd : S.Atom d)
    (ua : S.Uses v a) (ub : S.Uses v b) (uc : S.Uses v c) (ud : S.Uses v d)
    (nd : [a,b,c,d].Nodup) : 4≤S.occ g v := by
  obtain ⟨L,_,m,e⟩ := selectNum t.nd (S.Uses v)
  have le := subLength [a,b,c,d] L nd (by
    intro i mi
    apply (m i).mpr
    simp at mi
    rcases mi with h|h|h|h <;> subst i
    · exact ⟨(t.atoms _).mpr ha,ua⟩
    · exact ⟨(t.atoms _).mpr hb,ub⟩
    · exact ⟨(t.atoms _).mpr hc,uc⟩
    exact ⟨(t.atoms _).mpr hd,ud⟩)
  simp at le
  unfold occ;omega

/-- Five atoms leave no room for six distinct ones. -/
theorem six114 (t : S.LargeAS l g) {u₁ u₂ u₃ u₄ u₅ u₆ : Int}
    (at6 : ∀ z∈[u₁,u₂,u₃,u₄,u₅,u₆], S.Atom z)
    (nd : [u₁,u₂,u₃,u₄,u₅,u₆].Nodup) : False := by
  have le := subLength [u₁,u₂,u₃,u₄,u₅,u₆] g nd (fun z mz => (t.atoms z).mpr (at6 z mz))
  simp at le
  have := t.len
  omega

/-- E86 count §4: a critical multiple supported on two atoms is shared. -/
theorem twoCrit114 (hy : S.Atom y) (hj : S.Atom j) (ne : y≠j) {m : Nat}
    (cr : S.Critical y (m+1))
    (only : ∀ z, S.Atom z → S.Uses (mult y (m+1)) z → z=y ∨ z=j) :
    ∃ r, S.Critical j (r+1) ∧ mult y (m+1)=mult j (r+1) := by
  obtain ⟨_,w,hw,nw⟩ := cr.1
  have allj : ∀ b∈w, b=j := by
    intro b mb
    rcases only b (hw.1 b mb) ((S.fullSupport (hw.1 b mb)).mpr ⟨w,hw,mb⟩) with e|e
    · exact (nw (e ▸ mb)).elim
    · exact e
  have ew : mult y (m+1)=mult j w.length := by
    rw [←hw.2]
    exact allSame114 w allj
  obtain ⟨r0,cj⟩ := S.criticalExists hj hy ne
  have r0p := cj.1.1
  have yu : S.Uses (mult y (m+1)) y := S.usesPow hy (by omega)
  have L1 : ¬ w.length<r0 := by
    intro lt
    exact ne (S.shortSingle cj lt y hy (by rw [←ew];exact yu))
  have L2 : ¬ r0<w.length := by
    intro lt
    obtain ⟨_,w',hw',nw'⟩ := cj.1
    cases w' with
    | nil =>
      have e := hw'.2
      have := posMult hj.2.1 r0p
      simp at e
      omega
    | cons b w' =>
      have hb := hw'.1 b (by simp)
      have bj : b≠j := fun e => nw' (by simp [e])
      have ub : S.Uses (mult j r0) b := (S.fullSupport hb).mpr ⟨_,hw',by simp⟩
      have ub' : S.Uses (mult y (m+1)) b :=
        S.usesMore ub (by rw [ew];exact S.diffMult hj.1 (Nat.le_of_lt lt))
      have by' : b=y := by
        rcases only b hb ub' with e|e
        · exact e
        · exact (bj e).elim
      have uj : S.Uses (mult y m) j := by
        unfold Uses
        have d1 := S.diffMult hj.1 (show r0+1≤w.length by omega)
        have u0 : S.mem (mult j r0-y) := by rw [←by'];exact ub
        have := nextMult j r0
        have := nextMult y m
        exact S.via (S.add u0 d1) (by omega)
      exact ne (S.shortSingle cr (by omega) j hj uj).symm
  have len : w.length=r0 := by omega
  exact ⟨r0-1,by rw [show r0-1+1=r0 by omega];exact cj,
    by rw [ew,len,show r0-1+1=r0 by omega]⟩

/-- The entries of the twin column all come back through y. -/
theorem colTwin114 (hj : S.Atom j) {m r : Nat}
    (only : ∀ z, S.Atom z → S.Uses (mult y (m+1)) z → z=y ∨ z=j)
    (cj : S.Critical j (r+1)) (eq : mult y (m+1)=mult j (r+1))
    (e : S.Entry q i j) : i=y ∧ q+j=mult y m := by
  have v := S.colValue114 hj cj e
  have ui : S.Uses (mult y (m+1)) i :=
    S.via (e.1.1.2 j hj.1 hj.2.1) (by rw [eq,nextMult];omega)
  rcases only i e.2.1 ui with h|h
  · refine ⟨h,?_⟩
    have := nextMult y m
    have := nextMult j r
    rw [h] at v
    omega
  · have u := S.atSingle e.1.1 e.2.1 e.2.2
    rw [h] at u
    exact (S.noLoop e.1.1 j u).elim

theorem otherRow114 (f : S.Triad113 a b c x d A) (i : Int) :
    ∃ j, (j=a ∨ j=b ∨ j=c) ∧ j≠i ∧ A-j≠S.F-(A-i) := by
  have nd := f.nd
  simp at nd
  by_cases h1 : A-a≠S.F-(A-i) ∧ a≠i
  · exact ⟨a,.inl rfl,h1.2,h1.1⟩
  by_cases h2 : A-b≠S.F-(A-i) ∧ b≠i
  · exact ⟨b,.inr (.inl rfl),h2.2,h2.1⟩
  exact ⟨c,.inr (.inr rfl),by omega,by omega⟩

theorem fourth114 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (tri : S.Triple113 g x) (p₀ p₁ : Int) :
    ∃ u∈g, u≠x ∧ (∃ q i, S.Entry q i u) ∧
      (∀ z, S.exclusive113 p₀ z → z≠u) ∧ (∀ z, S.exclusive113 p₁ z → z≠u) := by
  obtain ⟨r,mr,r0,r0',r1,r1'⟩ := S.apart113 t p₀ p₁
  have hr := (t.complete.2 r).mp mr
  obtain ⟨u,mu,ux,q,i,hq,e⟩ := S.other113 t vis nc tri hr
  refine ⟨u,mu,ux,⟨q,i,e⟩,?_,?_⟩
  · rintro z ⟨_,_,all⟩ rfl
    have := all q i e
    omega
  · rintro z ⟨_,_,all⟩ rfl
    have := all q i e
    omega

/-- Besides the exclusive columns of one row colour, two more occupied columns exist. -/
theorem crowd114 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) {u v : Int}
    (eu : S.exclusive113 (A-i) u) (ev : S.exclusive113 (A-i) v) :
    ∃ w s, w∈g ∧ s∈g ∧ w≠x ∧ s≠x ∧ (∃ q k, S.Entry q k w) ∧ (∃ q k, S.Entry q k s) ∧
      w≠u ∧ w≠v ∧ s≠u ∧ s≠v ∧ w≠s := by
  have tri : S.Triple113 g x := ⟨f.hj,_,_,S.triEntry113 f f.ha (.inl rfl),by simpa using n⟩
  obtain ⟨j,mj,ji,co⟩ := S.otherRow114 f i
  have e := S.triEntry113 f (S.rowAtom114 f mj) mj
  obtain ⟨w,mw,wx,⟨q,k,hq,ew⟩,all⟩ := S.mono113 t nc f.hj e (by simpa using n)
  have exw : S.exclusive113 (A-j) w := ⟨(t.atoms _).mp mw,⟨q,k,hq,ew⟩,all⟩
  have ne : A-i≠A-j := fun h => ji (by omega)
  obtain ⟨s,ms,sx,es,n0,n1⟩ := S.fourth114 t vis nc tri (A-i) (A-j)
  exact ⟨w,s,mw,ms,wx,sx,⟨q,k,ew⟩,es,(S.exclusiveNe113 eu exw ne co).symm,
    (S.exclusiveNe113 ev exw ne co).symm,(n0 u eu).symm,(n0 v ev).symm,(n1 w exw)⟩

theorem third114 (nd : [a,b,c].Nodup) (my : y=a ∨ y=b ∨ y=c) (mj : j=a ∨ j=b ∨ j=c)
    (ne : j≠y) : ∃ h, (h=a ∨ h=b ∨ h=c) ∧ h≠y ∧ h≠j := by
  simp at nd
  rcases my with rfl|rfl|rfl <;> rcases mj with rfl|rfl|rfl
  all_goals first
    | exact (ne rfl).elim
    | exact ⟨a,.inl rfl,by omega,by omega⟩
    | exact ⟨b,.inr (.inl rfl),by omega,by omega⟩
    | exact ⟨c,.inr (.inr rfl),by omega,by omega⟩

theorem pair114 (nd : [a,b,c].Nodup) (my : y=a ∨ y=b ∨ y=c) (mj : j=a ∨ j=b ∨ j=c)
    (mh : h=a ∨ h=b ∨ h=c) (hy : h≠y) (hj : h≠j) (jy : j≠y)
    (m1 : i=a ∨ i=b ∨ i=c) (m2 : k=a ∨ k=b ∨ k=c) (ne : i≠k) (f1 : i≠h) (f2 : k≠h) :
    i=y ∨ k=y := by
  simp at nd
  rcases my with rfl|rfl|rfl <;> rcases mj with rfl|rfl|rfl <;> rcases mh with rfl|rfl|rfl <;>
    rcases m1 with rfl|rfl|rfl <;> rcases m2 with rfl|rfl|rfl <;> simp_all

theorem outside114 (f : S.Triad113 a b c x d A) (m : i=a ∨ i=b ∨ i=c) : i≠x ∧ i≠d := by
  have nd := f.nd
  simp at nd
  rcases m with rfl|rfl|rfl <;> omega

theorem sub3_114 (f : S.Triad113 a b c x d A) : [a,b,c].Nodup := by
  have nd := f.nd
  simp at nd
  simp
  omega

end
end P20.NS
