module

public import P20.ThreeInput.One115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s o : Int}

/-! E86 count_one §3: the exception (1) with both returns pure.
Rows s,r,h of the triple column x; the colours of s and h are complementary
(A-h = F-(A-s)), so s–h is the d-side edge and r is d-isolated. -/

theorem singlePos115 (hv : S.mem v) (pv : 0<v) (sg : S.Single v z) : S.Uses v z := by
  obtain ⟨w,aw,uw⟩ := S.posUses115 hv pv
  rw [sg w aw uw] at uw
  exact uw

theorem pPos115 (hp : S.P p) : 0<p := S.pfPositive hp.1

theorem retMem115 (hp : S.P p) (hy : S.Atom y) : S.mem (p+y) := hp.1.2 y hy.1 hy.2.1

/-- A single-coloured return sits on a positive multiple below the critical one. -/
theorem colWord115 (hz : S.Atom z) (hq : S.P q) (hk : S.Atom k) (sg : S.Single (q+k) z) :
    ∃ n : Nat, S.Critical z (n+1+1) ∧ q+k=mult z (n+1) := by
  obtain ⟨_,_,n,cr,e⟩ := (S.entryIff hz).mp ⟨hq,hk,sg⟩
  have pq := S.pPos115 hq
  have pk := hk.2.1
  cases n with
  | zero => rw [zeroMult] at e;omega
  | succ n => exact ⟨n,cr,e⟩

theorem twoUses115 (t : S.LargeAS l g) (o2 : S.occ g v=2)
    (only : ∀ w, S.Atom w → S.Uses v w → w=y ∨ w=z) : S.Uses v y ∧ S.Uses v z := by
  constructor
  · apply Classical.byContradiction
    intro nu
    have sg : S.Single v z := by
      intro w aw uw
      rcases only w aw uw with e|e
      · rw [e] at uw;exact absurd uw nu
      · exact e
    have := S.occSingle115 (g:=g) t sg
    omega
  · apply Classical.byContradiction
    intro nu
    have sg : S.Single v y := by
      intro w aw uw
      rcases only w aw uw with e|e
      · exact e
      · rw [e] at uw;exact absurd uw nu
    have := S.occSingle115 (g:=g) t sg
    omega

/-- With s–h the d-side edge, the third row r is d-isolated (E86 count_dpath). -/
theorem isoR115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (ms : Row115 a b c s) (mr : Row115 a b c r) (mh : Row115 a b c h)
    (sr : s≠r) (sh : s≠h) (rh : r≠h) (hs : A-h=S.F-(A-s)) : S.isoD115 A x d r := by
  have f := L4.toStage113.toTriad113
  have tsh : S.Together (A+d) s h := show S.mem (A+d-s-h) from S.via L4.pos.1 (by omega)
  intro j aj jx jd jr tog
  rcases S.rowsOuter115 f mr ms mh sr (Ne.symm rh) sh aj with e|e|e|e|e
  · exact jr e
  · rw [e] at tog
    exact S.oneD115 t L4 ms mr mh sr sh rh (show S.mem (A+d-s-r) from S.via tog (by omega)) tsh
  · rw [e] at tog
    exact S.oneD115 t L4 mh ms mr (Ne.symm sh) (Ne.symm rh) sr
      (show S.mem (A+d-h-s) from S.via tsh (by omega))
      (show S.mem (A+d-h-r) from S.via tog (by omega))
  · exact jx e
  · exact jd e

/-- The reflection Y_sr of two rows of distinct colours, avoiding the outer atom o,
is supported exactly on the third row h and the other outer atom o'. -/
theorem ySide115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (ms : Row115 a b c s) (mr : Row115 a b c r) (mh : Row115 a b c h)
    (sr : s≠r) (sh : s≠h) (rh : r≠h) (dc : A-r≠S.F-(A-s)) {o' : Int}
    (go : (o=x ∧ o'=d) ∨ (o=d ∧ o'=x)) (nu : ¬S.Uses (S.F-A+s+r) o) :
    S.Both h o' (S.F-A+s+r) := by
  have f := L4.toStage113.toTriad113
  have as := S.rowAtom114 f ms
  have ar := S.rowAtom114 f mr
  have rs := (f.rows s as).mpr ms
  have rr := (f.rows r ar).mpr mr
  have o2 := L4.toStage113.mirror s r as ar ms mr sr dc
  have only : ∀ w, S.Atom w → S.Uses (S.F-A+s+r) w → w=h ∨ w=o' := by
    intro w aw uw
    rcases S.rowsOuter115 f mh ms mr sh rh sr aw with e|e|e|e|e
    · exact .inl e
    · rw [e] at uw;exact ((S.reflect t.asym rr).1.1 (S.via uw (by omega))).elim
    · rw [e] at uw;exact ((S.reflect t.asym rs).1.1 (S.via uw (by omega))).elim
    · rcases go with ⟨e1,e2⟩|⟨e1,e2⟩
      · exact (nu (by rw [e1];rw [e] at uw;exact uw)).elim
      · exact .inr (by omega)
    · rcases go with ⟨e1,e2⟩|⟨e1,e2⟩
      · exact .inr (by omega)
      · exact (nu (by rw [e1];rw [e] at uw;exact uw)).elim
  have two := S.twoUses115 t o2 only
  intro w aw
  constructor
  · intro uw
    rcases only w aw uw with e|e <;> simp [e]
  · intro mw
    simp at mw
    rcases mw with e|e
    · rw [e];exact two.1
    · rw [e];exact two.2

/-- Both-pure data for the exception (1) on the x side, with the complementary pair s,h. -/
structure PureX115 (g : List Int) (a b c x d A s r h z₁ z₂ : Int) : Prop where
  L4 : S.Last114 g a b c x d A
  ms : Row115 a b c s
  mr : Row115 a b c r
  mh : Row115 a b c h
  sr : s≠r
  sh : s≠h
  rh : r≠h
  hs : A-h=S.F-(A-s)
  ne : ¬S.Together (A+x) s r
  nu : ¬S.Uses (S.F-A+s+r) x
  az₁ : S.Atom z₁
  sg₁ : S.Single (A-s+x) z₁
  az₂ : S.Atom z₂
  sg₂ : S.Single (A-r+x) z₂

theorem pxIso115 (t : S.LargeAS l g) {z₁ z₂ : Int} (Q : S.PureX115 g a b c x d A s r h z₁ z₂) :
    S.isoD115 A x d r := S.isoR115 t Q.L4 Q.ms Q.mr Q.mh Q.sr Q.sh Q.rh Q.hs

theorem pxDc115 {z₁ z₂ : Int} (Q : S.PureX115 g a b c x d A s r h z₁ z₂) : A-r≠S.F-(A-s) :=
  fun e => Q.rh (by have := Q.hs;omega)

/-- §3: W does not use the row h (else §2 would give r a d-side edge). -/
theorem pxWh115 (t : S.LargeAS l g) {z₁ z₂ : Int} (Q : S.PureX115 g a b c x d A s r h z₁ z₂) :
    ¬S.Uses (S.F-A+d) h := by
  have f := Q.L4.toStage113.toTriad113
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  intro uW
  have uY := (S.ySide115 t Q.L4 Q.ms Q.mr Q.mh Q.sr Q.sh Q.rh (S.pxDc115 Q) (.inl ⟨rfl,rfl⟩)
    Q.nu) h (S.rowAtom114 f Q.mh) |>.mpr (by simp)
  exact S.crit2_115 t f eA cx Q.mh Q.mr Q.ms (Ne.symm Q.rh) (Ne.symm Q.sh) (Ne.symm Q.sr) uW
    (S.via uY (by omega)) (S.pxIso115 t Q)

/-- The pure return p_s+x lies in column s or d. -/
theorem pxZ1_115 {z₁ z₂ : Int} (Q : S.PureX115 g a b c x d A s r h z₁ z₂) : z₁=s ∨ z₁=d := by
  have f := Q.L4.toStage113.toTriad113
  have as := S.rowAtom114 f Q.ms
  have ah := S.rowAtom114 f Q.mh
  have rs := (f.rows s as).mpr Q.ms
  have u1 := S.singlePos115 (S.retMem115 rs f.hj)
    (by have := S.pPos115 rs;have := f.hj.2.1;omega) Q.sg₁
  rcases S.rowsOuter115 f Q.ms Q.mr Q.mh (Ne.symm Q.sr) (Ne.symm Q.sh) Q.rh Q.az₁ with e|e|e|e|e
  · exact .inl e
  · rw [e] at u1;exact (Q.ne (show S.mem (A+x-s-r) from S.via u1 (by omega))).elim
  · rw [e] at u1
    have sg := Q.sg₁
    rw [e] at sg
    obtain ⟨n,_,en⟩ := S.colWord115 ah rs f.hj sg
    obtain ⟨k,eA,_⟩ := S.rowPower115 f
    have pA : 0<A := by have := S.pPos115 rs;have := as.2.1;omega
    cases k with
    | zero => rw [zeroMult] at eA;omega
    | succ k =>
      rw [nextMult] at eA
      have := nextMult h n
      have := Q.hs
      exact (S.lastPF.1 (S.via (S.add (S.mult_mem ah.1 n) (S.mult_mem f.hj.1 k))
        (by omega))).elim
  · rw [e] at u1;exact (S.noLoop rs.1 x u1).elim
  · exact .inr e

/-- The pure return p_r+x lies in column h or d (column r is excluded by the d-isolation of r). -/
theorem pxZ2_115 (t : S.LargeAS l g) {z₁ z₂ : Int} (Q : S.PureX115 g a b c x d A s r h z₁ z₂) :
    z₂=h ∨ z₂=d := by
  have f := Q.L4.toStage113.toTriad113
  have ar := S.rowAtom114 f Q.mr
  have rr := (f.rows r ar).mpr Q.mr
  have u2 := S.singlePos115 (S.retMem115 rr f.hj)
    (by have := S.pPos115 rr;have := f.hj.2.1;omega) Q.sg₂
  rcases S.rowsOuter115 f Q.mr Q.ms Q.mh Q.sr (Ne.symm Q.rh) Q.sh Q.az₂ with e|e|e|e|e
  · have sg := Q.sg₂
    rw [e] at sg
    obtain ⟨n,cr,en⟩ := S.colWord115 ar rr f.hj sg
    obtain ⟨k,eA,cx⟩ := S.rowPower115 f
    obtain ⟨m,θ,_,cr',e'⟩ := S.dIso115 f eA cx Q.mr (S.pxIso115 t Q)
    have nm : n+1=m := by have := S.criticalUnique cr cr';omega
    subst nm
    have := nextMult r (n+1)
    have ud : S.Uses d x := S.via (S.mult_mem f.hj.1 θ) (by omega)
    exact (S.dx115 f (S.atomOnly f.hk x f.hj ud).symm).elim
  · rw [e] at u2;exact (Q.ne (show S.mem (A+x-s-r) from S.via u2 (by omega))).elim
  · exact .inl e
  · rw [e] at u2;exact (S.noLoop rr.1 x u2).elim
  · exact .inr e

/-- W is not two-supported: a heavy return of a J colour would give it two exclusive columns. -/
theorem pxTwo115 (t : S.LargeAS l g) {z₁ z₂ : Int} (Q : S.PureX115 g a b c x d A s r h z₁ z₂)
    {i j : Int} (mi : Row115 a b c i) (mj : Row115 a b c j) (ij : i≠j)
    (bW : S.Both i j (S.F-A+d)) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  obtain ⟨t0,mt0,c3⟩ := S.wHeavy115 t f mi mj ij bW
  have at0 := S.rowAtom114 f mt0
  have hx := S.heavyExcl115 t vis nc f.hj (S.triEntry113 f at0 mt0) (by simpa using n)
    (r:=S.F-(A-t0)) (j:=d) (.inr rfl) ((t.atoms d).mpr f.hk)
    (fun ⟨_,e⟩ => (S.rowOut115 f mt0).2 e.symm) c3
  have cnt := (S.excCount115 t Q.L4 Q.ms Q.mr Q.sr (S.pxDc115 Q) (.inl rfl) Q.ne Q.nu
    Q.az₁ Q.sg₁ Q.az₂ Q.sg₂).2.1
  rcases cover115 (S.rowsNd115 f) Q.ms Q.mr Q.mh (Ne.symm Q.sr) (Ne.symm Q.sh) Q.rh mt0
    with e|e|e
  · exact cnt (A-t0) (.inl (by omega)) hx
  · exact cnt (A-t0) (.inr (.inr (.inl (by omega)))) hx
  · exact cnt (A-t0) (.inr (.inl (by have := Q.hs;omega))) hx

/-- W = μ r: the colour of r is the midpoint, so 2r = s+h, against α_r ≥ 3. -/
theorem pxR115 (t : S.LargeAS l g) {z₁ z₂ : Int} (Q : S.PureX115 g a b c x d A s r h z₁ z₂)
    (sgW : S.Single (S.F-A+d) r) : False := by
  have f := Q.L4.toStage113.toTriad113
  have ar := S.rowAtom114 f Q.mr
  have ah := S.rowAtom114 f Q.mh
  have as := S.rowAtom114 f Q.ms
  have rr := (f.rows r ar).mpr Q.mr
  obtain ⟨m,eW,pm,crm,eE⟩ := Q.L4.row r ar Q.mr sgW
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  obtain ⟨m',θ,_,cr',e'⟩ := S.dIso115 f eA cx Q.mr (S.pxIso115 t Q)
  have hm : m'=m+1 := by have := S.criticalUnique crm cr';omega
  subst hm
  obtain ⟨_,_,n,crn,en⟩ := (S.entryIff ar).mp eE
  have hn : n=m+1 := by have := S.criticalUnique crn crm;omega
  subst hn
  have n2 := nextMult r (m+1)
  have hq := S.reflect t.asym rr
  have θ0 : θ=0 := by
    apply Classical.byContradiction
    intro θp
    have := hq.1.2 (mult x θ) (S.mult_mem f.hj.1 θ) (S.multPos115 f.hj (by omega))
    exact rr.1.1 (S.via this (by omega))
  subst θ0
  rw [zeroMult] at e'
  have hs := Q.hs
  have m2 : mult r 2=mult r 1+r := nextMult r 1
  have m1 : mult r 1=mult r 0+r := nextMult r 0
  rw [zeroMult] at m1
  have u : S.Uses (mult r 2) s := S.via ah.1 (by omega)
  have := S.critLe115 crm as (S.rowsNd115 f |> fun _ => Q.sr) u
  omega

/-- W = μ s with d ∈ K_s: column s cannot be triple, so p_s+x = D_d, p_r+x = D_h,
and §2 for the pair r,h gives r a d-side edge. -/
theorem pxS115 (t : S.LargeAS l g) {z₁ z₂ : Int} (Q : S.PureX115 g a b c x d A s r h z₁ z₂)
    (sgW : S.Single (S.F-A+d) s) : False := by
  have nc := S.crossFree113 t
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have ar := S.rowAtom114 f Q.mr
  have ah := S.rowAtom114 f Q.mh
  have as := S.rowAtom114 f Q.ms
  have rs := (f.rows s as).mpr Q.ms
  have rr := (f.rows r ar).mpr Q.mr
  obtain ⟨m,eW,pm,_,eE⟩ := Q.L4.row s as Q.ms sgW
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  obtain ⟨hR,_,_⟩ := S.excSetup115 t Q.L4 Q.ms Q.mr Q.sr (S.pxDc115 Q) Q.ne Q.nu
  have rx := S.rowOut115 f Q.mr
  have sx := S.rowOut115 f Q.ms
  have z1 : z₁=d := by
    rcases S.pxZ1_115 Q with e|e
    · have sg := Q.sg₁
      rw [e] at sg
      have e₁ : S.Entry (A-s) x s := ⟨rs,f.hj,sg⟩
      have same := S.sameCol115 as e₁ eE
      have le := S.threeInputs113 t nc as e₁
      have ge := S.inpThree115 (g:=g) (V:=A-s+x) t f.hj f.hk ar
        (by rw [show A-s+x-x=A-s by omega];exact rs)
        (by rw [show A-s+x-d=S.F-(A-s) by omega];exact eE.1)
        (by rw [show A-s+x-r=A+x-s-r by omega];exact hR)
        (Ne.symm (S.dx115 f)) (Ne.symm rx.2) (Ne.symm rx.1)
      have triS : S.Triple113 g s := ⟨as,_,_,e₁,by omega⟩
      have triX : S.Triple113 g x := ⟨f.hj,_,_,S.triEntry113 f as Q.ms,by simpa using n⟩
      exact (sx.1 (S.only113 t nc triS triX)).elim
    · exact e
  have z2 : z₂=h := by
    rcases S.pxZ2_115 t Q with e|e
    · exact e
    · have sg1 := Q.sg₁
      have sg2 := Q.sg₂
      rw [z1] at sg1
      rw [e] at sg2
      have := S.sameCol115 f.hk (show S.Entry (A-s) x d from ⟨rs,f.hj,sg1⟩)
        (show S.Entry (A-r) x d from ⟨rr,f.hj,sg2⟩)
      exact (Q.sr (by omega)).elim
  have sg2 := Q.sg₂
  rw [z2] at sg2
  obtain ⟨n2,_,en2⟩ := S.colWord115 ah rr f.hj sg2
  have nx2 := nextMult h n2
  have exrh : S.mem (A+x-r-h) := S.via (S.mult_mem ah.1 n2) (by omega)
  have nu' : ¬S.Uses (S.F-A+r+h) x := fun u =>
    S.lastPF.1 (S.via (S.add u exrh) (by omega))
  have dc' : A-h≠S.F-(A-r) := fun e => Q.sr (by have := Q.hs;omega)
  have uY := (S.ySide115 t Q.L4 Q.mr Q.mh Q.ms Q.rh (Ne.symm Q.sr) (Ne.symm Q.sh) dc'
    (.inl ⟨rfl,rfl⟩) nu') s as |>.mpr (by simp)
  have uW : S.Uses (S.F-A+d) s := by rw [eW];exact S.usesPow as pm
  exact S.crit2_115 t f eA cx Q.ms Q.mr Q.mh Q.sr Q.sh Q.rh uW uY (S.pxIso115 t Q)

set_option maxHeartbeats 1000000 in
/-- W = μ x: the returns are D_s and D_h, and comparing the words of A+r gives 2r = x+h+v d,
so α_r = 2 and the column r has a unit entry. -/
theorem pxX115 (t : S.LargeAS l g) {z₁ z₂ : Int} (Q : S.PureX115 g a b c x d A s r h z₁ z₂)
    (sgW : S.Single (S.F-A+d) x) : False := by
  have f := Q.L4.toStage113.toTriad113
  have ar := S.rowAtom114 f Q.mr
  have ah := S.rowAtom114 f Q.mh
  have as := S.rowAtom114 f Q.ms
  have rs := (f.rows s as).mpr Q.ms
  have rr := (f.rows r ar).mpr Q.mr
  have rx := S.rowOut115 f Q.mr
  have hx := S.rowOut115 f Q.mh
  obtain ⟨m,k',pm,_,eW,_,_⟩ := Q.L4.col sgW
  obtain ⟨mm,rfl⟩ : ∃ mm, m=mm+1 := ⟨m-1,by omega⟩
  have nW := nextMult x mm
  have notD (q : Int) (hq : S.P q) (ww : Int) (e1 : S.F-q+d=S.F-A+d+ww) (aw : S.Atom ww)
      (sg : S.Single (q+x) d) : False := by
    have u := S.singlePos115 (S.retMem115 hq f.hj)
      (by have := S.pPos115 hq;have := f.hj.2.1;omega) sg
    exact S.lastPF.1 (S.via (S.add u (S.add (S.mult_mem f.hj.1 mm) aw.1)) (by omega))
  have z1 : z₁=s := by
    rcases S.pxZ1_115 Q with e|e
    · exact e
    · have sg := Q.sg₁
      rw [e] at sg
      exact (notD (A-s) rs s (by have := Q.hs;omega) as sg).elim
  have z2 : z₂=h := by
    rcases S.pxZ2_115 t Q with e|e
    · exact e
    · have sg := Q.sg₂
      rw [e] at sg
      exact (notD (A-r) rr r (by omega) ar sg).elim
  have sg1 := Q.sg₁
  rw [z1] at sg1
  have sg2 := Q.sg₂
  rw [z2] at sg2
  obtain ⟨n1,cr1,en1⟩ := S.colWord115 as rs f.hj sg1
  obtain ⟨n2,cr2,en2⟩ := S.colWord115 ah rr f.hj sg2
  have ns1 := nextMult s (n1+1)
  have nh1 := nextMult h n2
  have nh2 := nextMult h (n2+1)
  have exrh : S.mem (A+x-r-h) := S.via (S.mult_mem ah.1 n2) (by omega)
  have nu' : ¬S.Uses (S.F-A+r+h) x := fun u =>
    S.lastPF.1 (S.via (S.add u exrh) (by omega))
  have dc' : A-h≠S.F-(A-r) := fun e => Q.sr (by have := Q.hs;omega)
  have bY := S.ySide115 t Q.L4 Q.ms Q.mr Q.mh Q.sr Q.sh Q.rh (S.pxDc115 Q) (.inl ⟨rfl,rfl⟩) Q.nu
  have bY' := S.ySide115 t Q.L4 Q.mr Q.mh Q.ms Q.rh (Ne.symm Q.sr) (Ne.symm Q.sh) dc'
    (.inl ⟨rfl,rfl⟩) nu'
  obtain ⟨a₂,b₂,_,_,_,_,w₂,_,_⟩ := S.pickBoth ah f.hk bY
  obtain ⟨a₁,b₁,_,_,_,_,w₁,_,_⟩ := S.pickBoth as f.hk bY'
  have hs := Q.hs
  -- Step 1: the word of A+r through s stays below α_s.
  have st1 : ¬ n1+1+1≤a₁+1 := by
    intro le
    have dm := S.diffMult as.1 le
    have na := nextMult s a₁
    have ur : S.Uses r x := S.via (S.add dm (S.mult_mem f.hk.1 b₁)) (by omega)
    exact rx.1 (S.atomOnly ar x f.hj ur).symm
  -- Step 2: compare the d-coefficients.
  have st2 : b₂≤b₁ := by
    apply Classical.byContradiction
    intro lt
    have dm := S.diffMult f.hk.1 (show b₁≤b₂ by omega)
    have na := nextMult s a₁
    have u : S.Uses (mult s (a₁+1)) h := S.via (S.add (S.mult_mem ah.1 a₂) dm) (by omega)
    have := S.critLe115 cr1 ah (Ne.symm Q.sh) u
    omega
  have dm2 := S.diffMult f.hk.1 st2
  have na1 := nextMult s a₁
  have na2 := nextMult h a₂
  have uh : S.Uses (mult h (a₂+1)) s := S.via (S.add (S.mult_mem as.1 a₁) dm2) (by omega)
  have le2 := S.critLe115 cr2 as Q.sh uh
  -- Step 3: the word through h is exactly C_h + v d.
  have st3 : a₂=n2+1 := by
    apply Classical.byContradiction
    intro ne3
    have dm := S.diffMult ah.1 (show n2+1+1≤a₂ by omega)
    exact Q.nu (S.via (S.add (S.add dm (S.mult_mem f.hk.1 b₂)) (S.retMem115 rr ah)) (by omega))
  subst st3
  -- Step 4: 2r = x+h+b₂ d, so α_r ≤ 2.
  have m2 : mult r 2=mult r 1+r := nextMult r 1
  have m1 : mult r 1=mult r 0+r := nextMult r 0
  rw [zeroMult] at m1
  have u : S.Uses (mult r 2) x := S.via (S.add ah.1 (S.mult_mem f.hk.1 b₂)) (by omega)
  obtain ⟨q,k,ek⟩ := (S.excCount115 t Q.L4 Q.ms Q.mr Q.sr (S.pxDc115 Q) (.inl rfl) Q.ne Q.nu
    Q.az₁ Q.sg₁ Q.az₂ Q.sg₂).1 r ar
  obtain ⟨hq,ak,nn,crn,en⟩ := (S.entryIff ar).mp ek
  have := S.critLe115 crn f.hj (Ne.symm rx.1) u
  have pq := S.pPos115 hq
  have pk := ak.2.1
  cases nn with
  | zero => rw [zeroMult] at en;omega
  | succ nn =>
    have nn0 : nn=0 := by omega
    subst nn0
    have e01 : mult r (0+1)=r := by rw [nextMult,zeroMult];omega
    exact t.no r k ar ak (by rw [show r-k=q by omega];exact hq)

/-- E86 count_one §3, x side. -/
theorem pureX115 (t : S.LargeAS l g) {z₁ z₂ : Int} (Q : S.PureX115 g a b c x d A s r h z₁ z₂) :
    False := by
  have f := Q.L4.toStage113.toTriad113
  rcases Q.L4.toStage113.shape with ⟨y,ay,yd,sg⟩|⟨i,j,mi,mj,ij,bW,_,_⟩
  · rcases S.rowsOuter115 f Q.ms Q.mr Q.mh (Ne.symm Q.sr) (Ne.symm Q.sh) Q.rh ay with e|e|e|e|e
    · rw [e] at sg;exact S.pxS115 t Q sg
    · rw [e] at sg;exact S.pxR115 t Q sg
    · rw [e] at sg
      exact S.pxWh115 t Q (S.singlePos115 Q.L4.pos.1 Q.L4.pos.2.1 sg)
    · rw [e] at sg;exact S.pxX115 t Q sg
    · exact yd e
  · exact S.pxTwo115 t Q mi mj ij bW

/-- E86 count_one §3, d side: p_s+d = W+h pure forces W to use h. -/
theorem pureD115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (ms : Row115 a b c s) (mr : Row115 a b c r) (mh : Row115 a b c h)
    (sr : s≠r) (sh : s≠h) (rh : r≠h) (hs : A-h=S.F-(A-s))
    (nu : ¬S.Uses (S.F-A+s+r) d) {z₁ : Int} (sg₁ : S.Single (A-s+d) z₁) : False := by
  have f := L4.toStage113.toTriad113
  have ah := S.rowAtom114 f mh
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  have dc : A-r≠S.F-(A-s) := fun e => rh (by omega)
  have uY := (S.ySide115 t L4 ms mr mh sr sh rh dc (.inr ⟨rfl,rfl⟩) nu) h ah |>.mpr (by simp)
  have iso := S.isoR115 t L4 ms mr mh sr sh rh hs
  have nW : ¬S.Uses (S.F-A+d) h := fun uW =>
    S.crit2_115 t f eA cx mh mr ms (Ne.symm rh) (Ne.symm sh) (Ne.symm sr) uW
      (S.via uY (by omega)) iso
  obtain ⟨w,aw,uw⟩ := S.posUses115 L4.pos.1 L4.pos.2.1
  have e1 := sg₁ h ah (show S.mem (A-s+d-h) from S.via L4.pos.1 (by omega))
  have e2 := sg₁ w aw (show S.mem (A-s+d-w) from S.via (S.add uw ah.1) (by omega))
  rw [e2,← e1] at uw
  exact nW uw

/-- E86 count_one §3: both returns pure is impossible. -/
theorem excPure115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (ms : Row115 a b c s) (mr : Row115 a b c r) (sr : s≠r) (dc : A-r≠S.F-(A-s))
    (go : o=x ∨ o=d) (ne : ¬S.Together (A+o) s r) (nu : ¬S.Uses (S.F-A+s+r) o)
    {z₁ z₂ : Int} (az₁ : S.Atom z₁) (sg₁ : S.Single (A-s+o) z₁)
    (az₂ : S.Atom z₂) (sg₂ : S.Single (A-r+o) z₂) : False := by
  have f := L4.toStage113.toTriad113
  obtain ⟨h,mh,hs',hr'⟩ := third114 (S.sub3_114 f) ms mr (by omega)
  have hS : h≠s := by omega
  have hR : h≠r := by omega
  have cnt := (S.excCount115 t L4 ms mr sr dc go ne nu az₁ sg₁ az₂ sg₂).2.2 h mh hS hR
  have ne' : ¬S.Together (A+o) r s := fun e => ne (show S.mem (A+o-s-r) from S.via e (by omega))
  have nu' : ¬S.Uses (S.F-A+r+s) o := fun e => nu (S.via e (by omega))
  rcases go with eo|eo <;> subst eo
  · rcases cnt with c|c
    · exact S.pureX115 t ⟨L4,ms,mr,mh,sr,Ne.symm hS,Ne.symm hR,c,ne,nu,az₁,sg₁,az₂,sg₂⟩
    · exact S.pureX115 t ⟨L4,mr,ms,mh,Ne.symm sr,Ne.symm hR,Ne.symm hS,c,ne',nu',az₂,sg₂,az₁,sg₁⟩
  · rcases cnt with c|c
    · exact S.pureD115 t L4 ms mr mh sr (Ne.symm hS) (Ne.symm hR) c nu sg₁
    · exact S.pureD115 t L4 mr ms mh (Ne.symm sr) (Ne.symm hR) (Ne.symm hS) c nu' sg₂

/-- E86 count_one (1): for rows s,r of distinct colours and g ∈ {x,d},
if s,r are not together in A+g then Y_sr uses g. -/
theorem exc115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (ms : Row115 a b c s) (mr : Row115 a b c r) (sr : s≠r) (dc : A-r≠S.F-(A-s))
    (go : o=x ∨ o=d) (ne : ¬S.Together (A+o) s r) : S.Uses (S.F-A+s+r) o := by
  apply Classical.byContradiction
  intro nu
  have ne' : ¬S.Together (A+o) r s := fun e => ne (show S.mem (A+o-s-r) from S.via e (by omega))
  have nu' : ¬S.Uses (S.F-A+r+s) o := fun e => nu (S.via e (by omega))
  have dc' : A-s≠S.F-(A-r) := fun e => dc (by omega)
  by_cases ps : S.pureReturn (A-s) o
  · by_cases pt : S.pureReturn (A-r) o
    · obtain ⟨z₁,az₁,sg₁⟩ := ps
      obtain ⟨z₂,az₂,sg₂⟩ := pt
      exact S.excPure115 t L4 ms mr sr dc go ne nu az₁ sg₁ az₂ sg₂
    · exact S.excOne115 t L4 ms mr sr dc go ne nu ps pt
  · by_cases pt : S.pureReturn (A-r) o
    · exact S.excOne115 t L4 mr ms (Ne.symm sr) dc' go ne' nu' pt ps
    · exact S.excMixed115 t L4 ms mr sr dc go ne nu ps pt

end
end P20.NS
