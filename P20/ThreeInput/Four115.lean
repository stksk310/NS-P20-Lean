module

public import P20.ThreeInput.Pure115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s o : Int}

/-! E86 count_one §§4–5: the configuration with exactly one edge in total is impossible.
The edge ij lies on the side e₀ ∈ {x,d}; the third row h is isolated on both sides. -/

structure OneEdge115 (g : List Int) (a b c x d A i j h e₀ : Int) : Prop where
  L4 : S.Last114 g a b c x d A
  mi : Row115 a b c i
  mj : Row115 a b c j
  mh : Row115 a b c h
  ij : i≠j
  ih : i≠h
  jh : j≠h
  go : e₀=x ∨ e₀=d
  e : S.Together (A+e₀) i j
  xi : ¬S.Together (A+x) h i
  di : ¬S.Together (A+d) h i
  xj : ¬S.Together (A+x) h j
  dj : ¬S.Together (A+d) h j

theorem oeSwap115 {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀) :
    S.OneEdge115 g a b c x d A j i h e₀ :=
  ⟨Q.L4,Q.mj,Q.mi,Q.mh,Ne.symm Q.ij,Q.jh,Q.ih,Q.go,
    show S.mem (A+e₀-j-i) from S.via Q.e (by omega),Q.xj,Q.dj,Q.xi,Q.di⟩

/-- A same-coloured pair is a d-edge, so h has a colour different from i. -/
theorem oeDc115 {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀) : A-i≠S.F-(A-h) :=
  fun e => Q.di (show S.mem (A+d-h-i) from S.via Q.L4.pos.1 (by omega))

/-- By (1) the reflection Y_hi is supported exactly on x and d. -/
theorem oeY115 (t : S.LargeAS l g) {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀) :
    S.Both x d (S.F-A+h+i) := by
  have f := Q.L4.toStage113.toTriad113
  have ai := S.rowAtom114 f Q.mi
  have ah := S.rowAtom114 f Q.mh
  have ux := S.exc115 t Q.L4 Q.mh Q.mi (Ne.symm Q.ih) (S.oeDc115 Q) (.inl rfl) Q.xi
  have ud := S.exc115 t Q.L4 Q.mh Q.mi (Ne.symm Q.ih) (S.oeDc115 Q) (.inr rfl) Q.di
  have o2 := Q.L4.toStage113.mirror h i ah ai Q.mh Q.mi (Ne.symm Q.ih) (S.oeDc115 Q)
  have only := S.onlyTwo114 t (by omega) f.hj f.hk ux ud (Ne.symm (S.dx115 f))
  intro w aw
  constructor
  · intro uw
    rcases only w aw uw with e|e <;> simp [e]
  · intro mw
    simp at mw
    rcases mw with e|e
    · rw [e];exact ux
    · rw [e];exact ud

/-- A reflection Y supported on {x,d} does not contain A (else it would use the third row j). -/
theorem noA115 (f : S.Triad113 a b c x d A) (mj : Row115 a b c j) {Y : Int}
    (bY : S.Both x d Y) (m : S.mem (Y-A)) : False := by
  have aj := S.rowAtom114 f mj
  have rj := (f.rows j aj).mpr mj
  have jx := S.rowOut115 f mj
  by_cases pos : 0<Y-A
  · have uj : S.Uses Y j := S.via (rj.1.2 _ m pos) (by omega)
    have := (bY j aj).mp uj
    simp at this
    rcases this with e|e
    · exact jx.1 e
    · exact jx.2 e
  · have e : Y=A := by have := S.pos m;omega
    have ud : S.Uses A d := by rw [← e];exact (bY d f.hk).mpr (by simp)
    exact S.dx115 f (f.pure d f.hk ud)

/-- The mixed words of a reflection on {x,d}: Y = r x + s d with 0<r<k, 0<s. -/
theorem yWord115 (f : S.Triad113 a b c x d A) {k : Nat} (eA : A=mult x k)
    (cx : S.Critical x (k+1)) (mj : Row115 a b c j) {Y : Int} (bY : S.Both x d Y) :
    ∃ r s : Nat, 0<r ∧ r<k ∧ 0<s ∧ Y=mult x r+mult d s := by
  obtain ⟨A₁,B₁,C₁,D₁,pB,pC,w1,w2,alt⟩ := S.pickBoth f.hj f.hk bY
  rcases alt with ⟨e1,e2⟩|⟨e1,e2⟩
  · subst e1
    subst e2
    refine ⟨A₁,B₁,pC,?_,pB,w1⟩
    apply Classical.byContradiction
    intro ge
    have dm := S.diffMult f.hj.1 (show k≤A₁ by omega)
    exact S.noA115 f mj bY (S.via (S.add dm (S.mult_mem f.hk.1 B₁)) (by omega))
  · subst e1
    subst e2
    rw [zeroMult] at w1 w2
    have ud : S.Uses (mult x C₁) d := by
      have := (bY d f.hk).mpr (by simp)
      rw [w2] at this
      simpa using this
    have le := S.critLe115 cx f.hk (S.dx115 f) ud
    have dm := S.diffMult f.hj.1 (show k≤C₁ by omega)
    exact (S.noA115 f mj bY (S.via dm (by omega))).elim

/-- E86 count_edges §3 orientation: after swapping i,j, i + r x = j + s d with 0<r<k, 0<s. -/
theorem orient115 (t : S.LargeAS l g) {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀)
    {k : Nat} (eA : A=mult x k) (cx : S.Critical x (k+1)) :
    (∃ r s : Nat, 0<r ∧ r<k ∧ 0<s ∧ i+mult x r=j+mult d s) ∨
    (∃ r s : Nat, 0<r ∧ r<k ∧ 0<s ∧ j+mult x r=i+mult d s) := by
  have f := Q.L4.toStage113.toTriad113
  have ai := S.rowAtom114 f Q.mi
  have aj := S.rowAtom114 f Q.mj
  obtain ⟨r₁,s₁,p1,k1,q1,w1⟩ := S.yWord115 f eA cx Q.mi (S.oeY115 t (S.oeSwap115 Q))
  obtain ⟨r₂,s₂,p2,k2,q2,w2⟩ := S.yWord115 f eA cx Q.mj (S.oeY115 t Q)
  -- w1 : F-A+h+j = r₁x+s₁d ,  w2 : F-A+h+i = r₂x+s₂d
  have bad1 (le1 : r₂≤r₁) (le2 : s₂≤s₁) : False := by
    have u : S.Uses j i := S.via (S.add (S.diffMult f.hj.1 le1) (S.diffMult f.hk.1 le2))
      (by omega)
    exact Q.ij (S.atomOnly aj i ai u)
  have bad2 (le1 : r₁≤r₂) (le2 : s₁≤s₂) : False := by
    have u : S.Uses i j := S.via (S.add (S.diffMult f.hj.1 le1) (S.diffMult f.hk.1 le2))
      (by omega)
    exact Q.ij (S.atomOnly ai j aj u).symm
  by_cases c1 : r₂≤r₁
  · have c2 : s₁<s₂ := by
      apply Classical.byContradiction
      intro h2
      exact bad1 c1 (by omega)
    have c1' : r₂<r₁ := by
      apply Classical.byContradiction
      intro h1
      exact bad2 (by omega) (by omega)
    have sp := mult_split x r₂ (r₁-r₂)
    rw [show r₂+(r₁-r₂)=r₁ by omega] at sp
    have sq := mult_split d s₁ (s₂-s₁)
    rw [show s₁+(s₂-s₁)=s₂ by omega] at sq
    exact .inl ⟨r₁-r₂,s₂-s₁,by omega,by omega,by omega,by omega⟩
  · have c2 : s₂<s₁ := by
      apply Classical.byContradiction
      intro h2
      exact bad2 (by omega) (by omega)
    have sp := mult_split x r₁ (r₂-r₁)
    rw [show r₁+(r₂-r₁)=r₂ by omega] at sp
    have sq := mult_split d s₂ (s₁-s₂)
    rw [show s₂+(s₁-s₂)=s₁ by omega] at sq
    exact .inr ⟨r₂-r₁,s₁-s₂,by omega,by omega,by omega,by omega⟩

/-- In the orientation, p_j+i uses both x and d. -/
theorem oeUses115 (f : S.Triad113 a b c x d A) {k : Nat} (eA : A=mult x k)
    {r s : Nat} (pr : 0<r) (rk : r<k) (ps : 0<s) (w : i+mult x r=j+mult d s) :
    S.Uses (A-j+i) x ∧ S.Uses (A-j+i) d := by
  have sp := mult_split x r (k-r)
  rw [show r+(k-r)=k by omega] at sp
  have px := predMult x (show 0<k-r by omega)
  have pd := predMult d ps
  exact ⟨S.via (S.add (S.mult_mem f.hj.1 (k-r-1)) (S.mult_mem f.hk.1 s)) (by omega),
    S.via (S.add (S.mult_mem f.hj.1 (k-r)) (S.mult_mem f.hk.1 (s-1))) (by omega)⟩

/-- E86 count_edges §3: p_j+i is heavy or a mixed-to-mixed return. -/
theorem oeBudget115 (t : S.LargeAS l g) {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀)
    (ux : S.Uses (A-j+i) x) (ud : S.Uses (A-j+i) d) :
    3≤S.occ g (A-j+i) ∨ S.mm115 (A-j) i h := by
  have f := Q.L4.toStage113.toTriad113
  have ai := S.rowAtom114 f Q.mi
  have ah := S.rowAtom114 f Q.mh
  have hx := S.rowOut115 f Q.mh
  have ix := S.rowOut115 f Q.mi
  by_cases uh : S.Uses (A-j+i) h
  · exact .inl (S.occThree113 t f.hj f.hk ah ux ud uh (Ne.symm (S.dx115 f)) (Ne.symm hx.2)
      (Ne.symm hx.1))
  · right
    have bY := S.oeY115 t (S.oeSwap115 Q)
    have nm' : ¬S.mem (S.F-(A-j+i-h)) := by
      intro m
      have := (bY i ai).mp (S.via m (by omega))
      simp at this
      rcases this with e|e
      · exact ix.1 e
      · exact ix.2 e
    have hP : S.P (A-j+i-h) :=
      ⟨t.asym _ uh nm',fun e => nm' (by rw [e,Int.sub_self];exact S.zero)⟩
    refine ⟨Q.ih,hP,?_,?_⟩
    · rintro ⟨z,_,sg⟩
      exact S.dx115 f ((sg d f.hk ud).trans (sg x f.hj ux).symm)
    · rintro ⟨z,_,sg⟩
      have ux' : S.Uses (S.F-(A-j)+h) x := S.via ((bY x f.hj).mpr (by simp)) (by omega)
      have ud' : S.Uses (S.F-(A-j)+h) d := S.via ((bY d f.hk).mpr (by simp)) (by omega)
      exact S.dx115 f ((sg d f.hk ud').trans (sg x f.hj ux').symm)

theorem oeExcl115 (t : S.LargeAS l g) {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀)
    (ux : S.Uses (A-j+i) x) (ud : S.Uses (A-j+i) d) : 2≤num g (S.exclusive113 (A-j)) := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have ai := S.rowAtom114 f Q.mi
  have aj := S.rowAtom114 f Q.mj
  have ah := S.rowAtom114 f Q.mh
  rcases S.oeBudget115 t Q ux ud with c|m
  · exact S.heavyExcl115 t vis nc f.hj (S.triEntry113 f aj Q.mj) (by simpa using n)
      (r:=A-j) (j:=i) (.inl rfl) ((t.atoms i).mpr ai) (fun ⟨_,e⟩ => Q.ij e) c
  · exact S.mmExcl115 t vis nc f.hj (S.triEntry113 f aj Q.mj) (by simpa using n)
      ((t.atoms i).mpr ai) ((t.atoms h).mpr ah) m

/-- W is not two-supported. -/
theorem oeTwo115 (t : S.LargeAS l g) {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀)
    (ux : S.Uses (A-j+i) x) (ud : S.Uses (A-j+i) d)
    {i' j' : Int} (mi' : Row115 a b c i') (mj' : Row115 a b c j') (ij' : i'≠j')
    (bW : S.Both i' j' (S.F-A+d)) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have ai := S.rowAtom114 f Q.mi
  have aj := S.rowAtom114 f Q.mj
  have ah := S.rowAtom114 f Q.mh
  obtain ⟨t0,mt0,c3⟩ := S.wHeavy115 t f mi' mj' ij' bW
  have at0 := S.rowAtom114 f mt0
  have d0 : ¬(S.F-(A-t0)=A-t0 ∧ d=t0) := fun ⟨_,e⟩ => (S.rowOut115 f mt0).2 e.symm
  have hx0 := S.heavyExcl115 t vis nc f.hj (S.triEntry113 f at0 mt0) (by simpa using n)
    (r:=S.F-(A-t0)) (j:=d) (.inr rfl) ((t.atoms d).mpr f.hk) d0 c3
  by_cases same : A-t0=A-j ∨ A-t0=S.F-(A-j)
  · have h1 : S.F-(A-t0)=A-j ∨ S.F-(A-t0)=S.F-(A-j) := by
      rcases same with e|e
      · exact .inr (by omega)
      · exact .inl (by omega)
    have dj : d≠j := (S.rowOut115 f Q.mj).2.symm
    have di : d≠i := (S.rowOut115 f Q.mi).2.symm
    rcases S.oeBudget115 t Q ux ud with c|m
    · exact S.heavyTwo115 t vis nc f.hj (S.triEntry113 f aj Q.mj) (by simpa using n)
        (r₁:=S.F-(A-t0)) (r₂:=A-j) (j₁:=d) (j₂:=i) h1 (.inl rfl) ((t.atoms d).mpr f.hk)
        ((t.atoms i).mpr ai) (fun ⟨_,e⟩ => dj e) (fun ⟨_,e⟩ => Q.ij e) (fun ⟨_,e⟩ => di e) c3 c
    · exact S.heavyMM115 t vis nc f.hj (S.triEntry113 f aj Q.mj) (by simpa using n)
        (r:=S.F-(A-t0)) (j:=d) h1 ((t.atoms d).mpr f.hk) (fun ⟨_,e⟩ => dj e) c3
        ((t.atoms i).mpr ai) ((t.atoms h).mpr ah) m
  · exact S.twoTwo115 t vis nc f n (p:=A-j) (q:=A-t0) (fun e => same (.inl e))
      (fun e => same (.inr e)) (S.oeExcl115 t Q ux ud) hx0

/-- h is isolated on the d side. -/
theorem oeIsoH115 {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀) : S.isoD115 A x d h := by
  have f := Q.L4.toStage113.toTriad113
  intro w aw wx wd wh tog
  rcases S.rowsOuter115 f Q.mh Q.mi Q.mj Q.ih Q.jh Q.ij aw with e|e|e|e|e
  · exact wh e
  · rw [e] at tog;exact Q.di tog
  · rw [e] at tog;exact Q.dj tog
  · exact wx e
  · exact wd e

/-- W = μ x: p_h+x is pure in h, so C_h = C_x, against C_h = (k-θ)x+d. -/
theorem oeX115 (t : S.LargeAS l g) {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀)
    (sgW : S.Single (S.F-A+d) x) : False := by
  have f := Q.L4.toStage113.toTriad113
  have ah := S.rowAtom114 f Q.mh
  have rh := (f.rows h ah).mpr Q.mh
  obtain ⟨m,_,pm,_,eW,_,_⟩ := Q.L4.col sgW
  obtain ⟨mm,rfl⟩ : ∃ mm, m=mm+1 := ⟨m-1,by omega⟩
  have nW := nextMult x mm
  have sg : S.Single (A-h+x) h := by
    intro w aw uw
    rcases S.rowsOuter115 f Q.mh Q.mi Q.mj Q.ih Q.jh Q.ij aw with e|e|e|e|e
    · exact e
    · rw [e] at uw;exact (Q.xi (show S.mem (A+x-h-i) from S.via uw (by omega))).elim
    · rw [e] at uw;exact (Q.xj (show S.mem (A+x-h-j) from S.via uw (by omega))).elim
    · rw [e] at uw;exact (S.noLoop rh.1 x uw).elim
    · rw [e] at uw
      exact (S.gap (S.via (S.add uw (S.add (S.mult_mem f.hj.1 mm) ah.1)) (by omega))).elim
  obtain ⟨n,cr,en⟩ := S.colWord115 ah rh f.hj sg
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  obtain ⟨m',θ,_,cr',e'⟩ := S.dIso115 f eA cx Q.mh (S.oeIsoH115 Q)
  have nm : n+1=m' := by have := S.criticalUnique cr cr';omega
  subst nm
  have := nextMult h (n+1)
  have ud : S.Uses d x := S.via (S.mult_mem f.hj.1 θ) (by omega)
  exact S.dx115 f (S.atomOnly f.hk x f.hj ud).symm

/-- W = μ i: q_j+d uses i while p_j+i uses d. -/
theorem oeI115 {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀)
    (ud : S.Uses (A-j+i) d) (sgW : S.Single (S.F-A+d) i) : False := by
  have f := Q.L4.toStage113.toTriad113
  have ai := S.rowAtom114 f Q.mi
  have aj := S.rowAtom114 f Q.mj
  obtain ⟨m,eW,pm,_,_⟩ := Q.L4.row i ai Q.mi sgW
  have uW : S.Uses (S.F-A+d) i := by rw [eW];exact S.usesPow ai pm
  exact S.gap (S.via (S.add ud (S.add uW aj.1)) (by omega))

/-- A d-isolated row t carrying W = μ t is a midpoint row. -/
theorem midIso115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A) {t₁ : Int}
    (mt : Row115 a b c t₁) (iso : S.isoD115 A x d t₁) (sgW : S.Single (S.F-A+d) t₁) :
    A-t₁=S.F-(A-t₁) ∧ ∃ m : Nat, 0<m ∧ S.Critical t₁ (m+1+1) ∧ S.F-A+d=mult t₁ m := by
  have f := L4.toStage113.toTriad113
  have ar := S.rowAtom114 f mt
  have rr := (f.rows t₁ ar).mpr mt
  obtain ⟨m,eW,pm,crm,eE⟩ := L4.row t₁ ar mt sgW
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  obtain ⟨m',θ,_,cr',e'⟩ := S.dIso115 f eA cx mt iso
  have hm : m'=m+1 := by have := S.criticalUnique crm cr';omega
  subst hm
  obtain ⟨_,_,n,crn,en⟩ := (S.entryIff ar).mp eE
  have hn : n=m+1 := by have := S.criticalUnique crn crm;omega
  subst hn
  have n2 := nextMult t₁ (m+1)
  have hq := S.reflect t.asym rr
  have θ0 : θ=0 := by
    apply Classical.byContradiction
    intro θp
    have := hq.1.2 (mult x θ) (S.mult_mem f.hj.1 θ) (S.multPos115 f.hj (by omega))
    exact rr.1.1 (S.via this (by omega))
  subst θ0
  rw [zeroMult] at e'
  exact ⟨by omega,m,pm,crm,eW⟩

/-- E86 count_one §2 in word form: C_s = (k-φ)x + t₀. -/
theorem crit2Word115 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A) {k : Nat}
    (eA : A=mult x k)
    {t₀ : Int} (mt : Row115 a b c t₀) (ms : Row115 a b c s) (mr : Row115 a b c r)
    (ts : t₀≠s) (tr : t₀≠r) (sr : s≠r)
    (uW : S.Uses (S.F-A+d) t₀) (uY : S.Uses (S.F-A+s+r) t₀) :
    ∃ φ m : Nat, φ<k ∧ S.Critical s (m+1) ∧ mult s (m+1)=mult x (k-φ)+t₀ := by
  have as := S.rowAtom114 f ms
  have at0 := S.rowAtom114 f mt
  have rs := (f.rows s as).mpr ms
  have only : ∀ w, S.Atom w → S.Uses (A-s+t₀) w → w=s ∨ w=x := by
    intro w hw uw
    rcases S.rowsOuter115 f mt ms mr (Ne.symm ts) (Ne.symm tr) sr hw with e|e|e|e|e
    · rw [e] at uw;exact (S.noLoop rs.1 t₀ uw).elim
    · exact .inl e
    · rw [e] at uw
      exact (S.gap (S.via (S.add uw uY) (by omega))).elim
    · exact .inr e
    · rw [e] at uw
      have u2 : S.Uses (S.F-(A-s)+d) t₀ := S.via (S.add uW as.1) (by omega)
      exact (S.gap (S.via (S.add uw u2) (by omega))).elim
  obtain ⟨m,φ,e⟩ := S.twoWord113 (i:=s) (y:=x) (rs.1.2 t₀ at0.1 at0.2.1) only
  have φk : φ<k := by
    apply Classical.byContradiction
    intro ge
    have sp := mult_split x k (φ-k)
    rw [show k+(φ-k)=φ by omega] at sp
    have := S.atomOnly at0 s as (S.via (S.add (S.mult_mem as.1 m) (S.mult_mem f.hj.1 (φ-k)))
      (by omega))
    exact ts this.symm
  have sp := mult_split x φ (k-φ)
  rw [show φ+(k-φ)=k by omega] at sp
  have ns := nextMult s m
  have es : mult s (m+1)=mult x (k-φ)+t₀ := by omega
  obtain ⟨α,crα⟩ := S.criticalExists as at0 ts
  have α2 := S.critTwo115 as crα
  have cr : S.Critical s (α-1+1) := by rw [show α-1+1=α by omega];exact crα
  have eqα : α-1+1=m+1 := by
    apply Classical.byContradiction
    intro ne
    have ge := S.critLe115 cr at0 ts (S.via (S.mult_mem f.hj.1 (k-φ)) (by omega) :
      S.Uses (mult s (m+1)) t₀)
    apply S.twinX115 f ms cr
    intro w hw uw
    have sp2 := mult_split s (α-1+1) (m-(α-1+1))
    rw [show α-1+1+(m-(α-1+1))=m by omega] at sp2
    exact only w hw (S.usesOf115 (show A-s+t₀=(mult s (m-(α-1+1))+mult x φ)+mult s (α-1+1)
      by omega) (S.add (S.mult_mem as.1 _) (S.mult_mem f.hj.1 φ)) uw)
  exact ⟨φ,m,φk,eqα ▸ cr,es⟩

/-- If A+x = n s + v d with n ≥ α_s and C_s = (k-φ)x + t₀, then (φ+1)x uses t₀. -/
theorem critCx115 (f : S.Triad113 a b c x d A) {k : Nat} (eA : A=mult x k)
    (cx : S.Critical x (k+1)) {t₀ : Int} (at0 : S.Atom t₀) (t0x : t₀≠x) (as : S.Atom s)
    {m φ n w : Nat} (φk : φ<k) (es : mult s (m+1)=mult x (k-φ)+t₀)
    (ex : A+x=mult s n+mult d w) (le : m+1≤n) : False := by
  have dm := S.diffMult as.1 le
  have sp := mult_split x φ (k-φ)
  rw [show φ+(k-φ)=k by omega] at sp
  have n1 := nextMult x φ
  have u : S.Uses (mult x (φ+1)) t₀ := S.via (S.add dm (S.mult_mem f.hk.1 w)) (by omega)
  have := S.critLe115 cx at0 t0x u
  omega

/-- The x-side word of a row s that is x-isolated: A+x = (n+1)s + v d. -/
theorem xWord115 (f : S.Triad113 a b c x d A) (ms : Row115 a b c s)
    (iso : ∀ w, S.Atom w → S.Uses (A-s+x) w → w=s ∨ w=d) :
    ∃ n v : Nat, A+x=mult s (n+1)+mult d v := by
  have as := S.rowAtom114 f ms
  have rs := (f.rows s as).mpr ms
  obtain ⟨n,v,e⟩ := S.twoWord113 (i:=s) (y:=d) (S.retMem115 rs f.hj) iso
  have := nextMult s n
  exact ⟨n,v,by omega⟩

set_option maxHeartbeats 1000000 in
/-- W = μ h: h is a midpoint row; same colour i,j gives 2h=i+j, otherwise §2 forces the
edge to the d side and the x-words of i,j put a short multiple of x on h. -/
theorem oeH115 (t : S.LargeAS l g) {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀)
    (sgW : S.Single (S.F-A+d) h) : False := by
  have f := Q.L4.toStage113.toTriad113
  have ai := S.rowAtom114 f Q.mi
  have aj := S.rowAtom114 f Q.mj
  have ah := S.rowAtom114 f Q.mh
  have ri := (f.rows i ai).mpr Q.mi
  have rj := (f.rows j aj).mpr Q.mj
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  obtain ⟨mid,m,pm,crh,eW⟩ := S.midIso115 t Q.L4 Q.mh (S.oeIsoH115 Q) sgW
  have uW : S.Uses (S.F-A+d) h := by rw [eW];exact S.usesPow ah pm
  by_cases sc : A-j=S.F-(A-i)
  · have m2 : mult h 2=mult h 1+h := nextMult h 1
    have m1 : mult h 1=mult h 0+h := nextMult h 0
    rw [zeroMult] at m1
    have u : S.Uses (mult h 2) i := S.via aj.1 (by omega)
    have := S.critLe115 crh ai Q.ih u
    omega
  have nu : ¬S.Uses (S.F-A+i+j) e₀ := fun u => S.gap (S.via (S.add u Q.e) (by omega))
  have uY : S.Uses (S.F-A+i+j) h := by
    rcases Q.go with e|e
    · exact (S.ySide115 t Q.L4 Q.mi Q.mj Q.mh Q.ij Q.ih Q.jh sc (o':=d) (.inl ⟨e,rfl⟩) nu)
        h ah |>.mpr (by simp)
    · exact (S.ySide115 t Q.L4 Q.mi Q.mj Q.mh Q.ij Q.ih Q.jh sc (o':=x) (.inr ⟨e,rfl⟩) nu)
        h ah |>.mpr (by simp)
  obtain ⟨φi,mi',φik,cri,ei⟩ := S.crit2Word115 t f eA Q.mh Q.mi Q.mj (Ne.symm Q.ih)
    (Ne.symm Q.jh) Q.ij uW uY
  obtain ⟨φj,mj',φjk,crj,ej⟩ := S.crit2Word115 t f eA Q.mh Q.mj Q.mi (Ne.symm Q.jh)
    (Ne.symm Q.ih) (Ne.symm Q.ij) uW (S.via uY (by omega))
  -- the edge is on the d side
  have ed : e₀=d := by
    rcases Q.go with e|e
    · exfalso
      apply (S.crit2_115 t f eA cx Q.mh Q.mi Q.mj (Ne.symm Q.ih) (Ne.symm Q.jh) Q.ij uW uY)
      intro w aw wx wd wi tog
      rcases S.rowsOuter115 f Q.mi Q.mj Q.mh (Ne.symm Q.ij) (Ne.symm Q.ih) Q.jh aw
        with e'|e'|e'|e'|e'
      · exact wi e'
      · rw [e'] at tog
        rw [e] at Q
        exact Q.L4.toStage113.apart i j ai aj Q.mi Q.mj Q.ij Q.e tog
      · rw [e'] at tog
        exact Q.di (show S.mem (A+d-h-i) from S.via tog (by omega))
      · exact wx e'
      · exact wd e'
    · exact e
  have nxij : ¬S.Together (A+x) i j := by
    intro tx
    rw [ed] at Q
    exact Q.L4.toStage113.apart i j ai aj Q.mi Q.mj Q.ij tx Q.e
  obtain ⟨ni,vi,wi⟩ := S.xWord115 f Q.mi (by
    intro w aw uw
    rcases S.rowsOuter115 f Q.mi Q.mj Q.mh (Ne.symm Q.ij) (Ne.symm Q.ih) Q.jh aw
      with e'|e'|e'|e'|e'
    · exact .inl e'
    · rw [e'] at uw;exact (nxij (show S.mem (A+x-i-j) from S.via uw (by omega))).elim
    · rw [e'] at uw;exact (Q.xi (show S.mem (A+x-h-i) from S.via uw (by omega))).elim
    · rw [e'] at uw;exact (S.noLoop ri.1 x uw).elim
    · exact .inr e')
  obtain ⟨nj,vj,wj⟩ := S.xWord115 f Q.mj (by
    intro w aw uw
    rcases S.rowsOuter115 f Q.mj Q.mi Q.mh Q.ij (Ne.symm Q.jh) Q.ih aw with e'|e'|e'|e'|e'
    · exact .inl e'
    · rw [e'] at uw;exact (nxij (show S.mem (A+x-i-j) from S.via uw (by omega))).elim
    · rw [e'] at uw;exact (Q.xj (show S.mem (A+x-h-j) from S.via uw (by omega))).elim
    · rw [e'] at uw;exact (S.noLoop rj.1 x uw).elim
    · exact .inr e')
  have hx := (S.rowOut115 f Q.mh).1
  by_cases cv : vi≤vj
  · have dm := S.diffMult f.hk.1 cv
    have u : S.Uses (mult i (ni+1)) j := S.via (S.add (S.mult_mem aj.1 nj) dm) (by
      have := nextMult j nj;omega)
    exact S.critCx115 f eA cx ah hx ai φik ei wi (S.critLe115 cri aj Q.ij.symm u)
  · have dm := S.diffMult f.hk.1 (show vj≤vi by omega)
    have u : S.Uses (mult j (nj+1)) i := S.via (S.add (S.mult_mem ai.1 ni) dm) (by
      have := nextMult i ni;omega)
    exact S.critCx115 f eA cx ah hx aj φjk ej wj (S.critLe115 crj ai Q.ij u)

end
end P20.NS
