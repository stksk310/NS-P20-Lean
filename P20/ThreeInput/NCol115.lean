module

public import P20.ThreeInput.XClose115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s o : Int}

/-! E87 ncol: in the three-input column, the common residue W = F-A+d is not supported
exactly on {a₁,b₁}.  The colour-identity step "all colours lie in J" is replaced by counting
exclusive columns: the colour of c₁ owns two of them, the other two rows one each, and with the
triple column x these fill all five atoms. -/

/-- If H-b₁ = A then p_a+d uses b₁, so a₁ b₁ are together in A+d. -/
theorem ncSc115 {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (bW : S.Both a₁ b₁ (S.F-A+d)) : A-c₁≠S.F-(A-a₁) := by
  have f := Q.L4.toStage113.toTriad113
  have ab := S.rowAtom114 f Q.mb
  have ub : S.Uses (S.F-A+d) b₁ := (bW b₁ ab).mpr (by simp)
  intro e
  exact Q.dab (S.via (S.add ub (S.rowAtom114 f Q.mc).1) (by omega))

theorem ncB115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (bW : S.Both a₁ b₁ (S.F-A+d)) : S.Both b₁ x (S.F-A+a₁+c₁) := by
  rcases S.shB115 t Q with e|e
  · exact (S.ncSc115 Q bW e).elim
  · exact e

/-- The three row colours are pairwise different colours. -/
theorem ncDist115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (bW : S.Both a₁ b₁ (S.F-A+d)) :
    A-a₁≠S.F-(A-c₁) ∧ A-b₁≠S.F-(A-a₁) ∧ A-b₁≠S.F-(A-c₁) := by
  have f := Q.L4.toStage113.toTriad113
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  have sA : S.Single A x := by rw [eA];exact S.shortSingle cx (by omega)
  have ac := S.rowAtom114 f Q.mc
  have cx' := S.rowOut115 f Q.mc
  have sc := S.ncSc115 Q bW
  refine ⟨fun e => sc (by omega),fun e => ?_,fun e => ?_⟩
  · have u := (S.shC115 t Q) c₁ ac |>.mpr (by simp)
    rw [show S.F-A+a₁+b₁=A by omega] at u
    exact cx'.1 (sA c₁ ac u)
  · have u := (S.shA115 t Q) d f.hk |>.mpr (by simp)
    rw [show S.F-A+b₁+c₁=A by omega] at u
    exact S.dx115 f (sA d f.hk u)

/-- q_c+d = W+c is a heavy return in the colour of c₁: two exclusive columns. -/
theorem ncHeavy115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (bW : S.Both a₁ b₁ (S.F-A+d)) : 2≤num g (S.exclusive113 (A-c₁)) ∧
      3≤S.occ g (S.F-(A-c₁)+d) := by
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have cd := (S.rowOut115 f Q.mc).2
  have ua : S.Uses (S.F-A+d) a₁ := (bW a₁ aa).mpr (by simp)
  have ub : S.Uses (S.F-A+d) b₁ := (bW b₁ ab).mpr (by simp)
  have o3 : 3≤S.occ g (S.F-(A-c₁)+d) := S.occThree113 t aa ab ac
    (S.via (S.add ua ac.1) (by omega)) (S.via (S.add ub ac.1) (by omega))
    (S.via Q.L4.pos.1 (by omega)) Q.ab Q.bc Q.ac
  refine ⟨S.heavyExcl115 t (S.visibleAll113 t) (S.crossFree113 t) f.hj (S.triEntry113 f ac Q.mc)
    (by rw [show A-c₁+c₁=A by omega];exact Q.L4.toStage113.count) (.inr rfl) ((t.atoms d).mpr f.hk)
    (fun h => cd h.2.symm) o3,o3⟩

/-- Every column other than x is exclusive to one of the three row colours. -/
theorem ncCol115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (bW : S.Both a₁ b₁ (S.F-A+d)) (az : S.Atom z) (zx : z≠x) :
    ∃ p, (p=A-a₁ ∨ p=A-b₁ ∨ p=A-c₁) ∧ S.exclusive113 p z := by
  have f := Q.L4.toStage113.toTriad113
  have nc := S.crossFree113 t
  have aa := S.rowAtom114 f Q.ma
  have tri : S.Triple113 g x := ⟨f.hj,_,_,S.triEntry113 f aa Q.ma,by simpa using Q.L4.toStage113.count⟩
  obtain ⟨dAC,dAB,dBC⟩ := S.ncDist115 t Q bW
  obtain ⟨c₁',c₂',e1,e2,n12⟩ := S.twoExcl115 (S.ncHeavy115 t Q bW).1 t.nd
  obtain ⟨ya,eya,_⟩ := S.rowExcl115 t nc f Q.L4.toStage113.count Q.ma
  obtain ⟨yb,eyb,_⟩ := S.rowExcl115 t nc f Q.L4.toStage113.count Q.mb
  have nx' (y' p' : Int) (e : S.exclusive113 p' y') : x≠y' := fun hh =>
    S.notExclusive113 t tri _ (hh ▸ e)
  by_cases z1 : z=c₁'
  · exact ⟨_,.inr (.inr rfl),z1 ▸ e1⟩
  by_cases z2 : z=c₂'
  · exact ⟨_,.inr (.inr rfl),z2 ▸ e2⟩
  by_cases z3 : z=ya
  · exact ⟨_,.inl rfl,z3 ▸ eya⟩
  by_cases z4 : z=yb
  · exact ⟨_,.inr (.inl rfl),z4 ▸ eyb⟩
  exfalso
  have ab' := Q.ab
  have ac' := Q.ac
  have bc' := Q.bc
  exact S.sixCols115 t f.hj e1.1 e2.1 eya.1 eyb.1 az
    (nx' _ _ e1) (nx' _ _ e2) (nx' _ _ eya) (nx' _ _ eyb) (Ne.symm zx)
    n12 (S.disCol115 e1 eya (fun e => ac' (by omega)) dAC)
    (S.disCol115 e1 eyb (fun e => bc' (by omega)) dBC) (Ne.symm z1)
    (S.disCol115 e2 eya (fun e => ac' (by omega)) dAC)
    (S.disCol115 e2 eyb (fun e => bc' (by omega)) dBC) (Ne.symm z2)
    (S.disCol115 eya eyb (fun e => ab' (by omega)) dAB) (Ne.symm z3) (Ne.symm z4)

/-- p_a+d is not heavy (else five exclusive columns besides x). -/
theorem ncNoA115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (bW : S.Both a₁ b₁ (S.F-A+d)) : ¬3≤S.occ g (A-a₁+d) := by
  intro o3
  have f := Q.L4.toStage113.toTriad113
  have nc := S.crossFree113 t
  have aa := S.rowAtom114 f Q.ma
  have ad := (S.rowOut115 f Q.ma).2
  have tri : S.Triple113 g x := ⟨f.hj,_,_,S.triEntry113 f aa Q.ma,by simpa using Q.L4.toStage113.count⟩
  obtain ⟨dAC,dAB,dBC⟩ := S.ncDist115 t Q bW
  have ha := S.heavyExcl115 t (S.visibleAll113 t) nc f.hj (S.triEntry113 f aa Q.ma)
    (by rw [show A-a₁+a₁=A by omega];exact Q.L4.toStage113.count) (.inl rfl) ((t.atoms d).mpr f.hk)
    (fun h => ad h.2.symm) o3
  obtain ⟨c₁',c₂',e1,e2,n12⟩ := S.twoExcl115 (S.ncHeavy115 t Q bW).1 t.nd
  obtain ⟨a₁',a₂',e3,e4,n34⟩ := S.twoExcl115 ha t.nd
  obtain ⟨yb,eyb,_⟩ := S.rowExcl115 t nc f Q.L4.toStage113.count Q.mb
  have nx' (y' p' : Int) (e : S.exclusive113 p' y') : x≠y' := fun hh =>
    S.notExclusive113 t tri _ (hh ▸ e)
  have ab' := Q.ab
  have ac' := Q.ac
  have bc' := Q.bc
  exact S.sixCols115 t f.hj e1.1 e2.1 e3.1 e4.1 eyb.1
    (nx' _ _ e1) (nx' _ _ e2) (nx' _ _ e3) (nx' _ _ e4) (nx' _ _ eyb)
    n12 (S.disCol115 e1 e3 (fun e => ac' (by omega)) dAC)
    (S.disCol115 e1 e4 (fun e => ac' (by omega)) dAC)
    (S.disCol115 e1 eyb (fun e => bc' (by omega)) dBC)
    (S.disCol115 e2 e3 (fun e => ac' (by omega)) dAC)
    (S.disCol115 e2 e4 (fun e => ac' (by omega)) dAC)
    (S.disCol115 e2 eyb (fun e => bc' (by omega)) dBC)
    n34 (S.disCol115 e3 eyb (fun e => ab' (by omega)) dAB)
    (S.disCol115 e4 eyb (fun e => ab' (by omega)) dAB)

/-- p_c+d is not heavy (two heavy returns in the colour of c₁). -/
theorem ncNoC115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (bW : S.Both a₁ b₁ (S.F-A+d)) : ¬3≤S.occ g (A-c₁+d) := by
  intro o3
  have f := Q.L4.toStage113.toTriad113
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have cd := (S.rowOut115 f Q.mc).2
  have ub : S.Uses (S.F-A+d) b₁ := (bW b₁ ab).mpr (by simp)
  have mid : A-c₁≠S.F-(A-c₁) := fun e =>
    Q.dbc (S.via (S.add ub ac.1) (by omega))
  exact S.heavyTwo115 t (S.visibleAll113 t) (S.crossFree113 t) f.hj (S.triEntry113 f ac Q.mc)
    (by rw [show A-c₁+c₁=A by omega];exact Q.L4.toStage113.count) (.inl rfl) (.inr rfl)
    ((t.atoms d).mpr f.hk) ((t.atoms d).mpr f.hk) (fun h => cd h.2.symm)
    (fun h => cd h.2.symm) (fun h => mid h.1) o3 (S.ncHeavy115 t Q bW).2

/-- E87 ncol §3: A+d = T a₁ + U c₁ with T, U ≥ 1. -/
theorem ncAD115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (bW : S.Both a₁ b₁ (S.F-A+d)) {k : Nat} (eA : A=mult x k) (cx : S.Critical x (k+1)) :
    ∃ T U : Nat, 0<T ∧ 0<U ∧ A+d=mult a₁ T+mult c₁ U := by
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ac := S.rowAtom114 f Q.mc
  have ax := S.rowOut115 f Q.ma
  have cx' := S.rowOut115 f Q.mc
  have bB := S.ncB115 t Q bW
  have sA : S.Single A x := by rw [eA];exact S.shortSingle cx (by omega)
  have noA := S.ncNoA115 t Q bW
  have noC := S.ncNoC115 t Q bW
  have ua : S.Uses (S.F-A+d) a₁ := (bW a₁ aa).mpr (by simp)
  have w0 : S.mem (A+d-a₁-c₁) := Q.ed
  have notBD (z : Int) (az : S.Atom z) (uz : S.Uses (A+d-a₁-c₁) z) (zb : z=b₁ ∨ z=d) : False := by
    rcases zb with e|e
    · rw [e] at uz;exact Q.dab (S.via (S.add uz ac.1) (by omega))
    · rw [e] at uz
      have u : S.Uses A a₁ := S.via (S.add uz ac.1) (by omega)
      exact ax.1 (sA a₁ aa u)
  have noX : ¬S.Uses (A+d-a₁-c₁) x := by
    intro ux
    have nA : ¬S.Uses (A+d-a₁-c₁) a₁ := fun u => noA (S.occThree113 t aa ac f.hj
      (S.via (S.add u ac.1) (by omega)) (S.via w0 (by omega))
      (S.via (S.add ux ac.1) (by omega)) Q.ac cx'.1 ax.1)
    have nC : ¬S.Uses (A+d-a₁-c₁) c₁ := fun u => noC (S.occThree113 t aa ac f.hj
      (S.via w0 (by omega)) (S.via (S.add u aa.1) (by omega))
      (S.via (S.add ux aa.1) (by omega)) Q.ac cx'.1 ax.1)
    have only : ∀ z, S.Atom z → S.Uses (A+d-a₁-c₁) z → z=x ∨ z=x := by
      intro z az uz
      rcases S.rowsOuter115 f Q.ma Q.mb Q.mc (Ne.symm Q.ab) (Ne.symm Q.ac) Q.bc az
        with e|e|e|e|e
      · rw [e] at uz;exact (nA uz).elim
      · exact (notBD z az uz (.inl e)).elim
      · rw [e] at uz;exact (nC uz).elim
      · exact .inl e
      · exact (notBD z az uz (.inr e)).elim
    obtain ⟨n,m,wz⟩ := S.twoWord113 (i:=x) (y:=x) w0 only
    have sp := mult_split x n m
    by_cases le : k≤n+m
    · have sp2 := mult_split x k (n+m-k)
      rw [show k+(n+m-k)=n+m by omega] at sp2
      have da := (S.rowOut115 f Q.ma).2
      exact S.atomSplit115 f.hk aa (Ne.symm da)
        (S.via (S.add ac.1 (S.mult_mem f.hj.1 (n+m-k))) (by omega))
    · have sp2 := mult_split x (n+m) (k-(n+m))
      rw [show n+m+(k-(n+m))=k by omega] at sp2
      have u : S.Uses (S.F-A+a₁+c₁) a₁ := S.via (S.add ua (S.mult_mem f.hj.1 (k-(n+m))))
        (by omega)
      have := (bB a₁ aa).mp u
      simp at this
      rcases this with e|e
      · exact Q.ab e
      · exact ax.1 e
  have only : ∀ z, S.Atom z → S.Uses (A+d-a₁-c₁) z → z=a₁ ∨ z=c₁ := by
    intro z az uz
    rcases S.rowsOuter115 f Q.ma Q.mb Q.mc (Ne.symm Q.ab) (Ne.symm Q.ac) Q.bc az
      with e|e|e|e|e
    · exact .inl e
    · exact (notBD z az uz (.inl e)).elim
    · exact .inr e
    · rw [e] at uz;exact (noX uz).elim
    · exact (notBD z az uz (.inr e)).elim
  obtain ⟨T,U,wz⟩ := S.twoWord113 (i:=a₁) (y:=c₁) w0 only
  have n1 := nextMult a₁ T
  have n2 := nextMult c₁ U
  exact ⟨T+1,U+1,by omega,by omega,by omega⟩

/-- The data of E87 ncol §2. -/
structure NW115 (g : List Int) (a b c x d A a₁ b₁ c₁ : Int)
    (k r s mb θ L B φa ma φc mc : Nat) : Prop where
  Q : S.Shape115 g a b c x d A a₁ b₁ c₁
  bW : S.Both a₁ b₁ (S.F-A+d)
  eA : A=mult x k
  cx : S.Critical x (k+1)
  pr : 0<r
  ps : 0<s
  wA : S.F-A+b₁+c₁=mult x r+mult d s
  θk : θ<k
  crb : S.Critical b₁ (mb+1)
  eb : A+d=mult b₁ (mb+1)+mult x θ
  pL : 0<L
  pB : 0<B
  wB : S.F-A+a₁+c₁=mult b₁ L+mult x B
  φak : φa<k
  cra : S.Critical a₁ (ma+1)
  ea : mult a₁ (ma+1)=mult x (k-φa)+b₁
  φck : φc<k
  crc : S.Critical c₁ (mc+1)
  ec : mult c₁ (mc+1)=mult x (k-φc)+b₁

theorem ncW115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (bW : S.Both a₁ b₁ (S.F-A+d)) :
    ∃ k r s mb θ L B φa ma φc mc, S.NW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B φa ma φc mc := by
  have f := Q.L4.toStage113.toTriad113
  have ab := S.rowAtom114 f Q.mb
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  have bB := S.ncB115 t Q bW
  obtain ⟨r,s,pr,_,ps,wA⟩ := S.yWord115 f eA cx Q.ma (S.shA115 t Q)
  obtain ⟨mb,θ,θk,crb,eb⟩ := S.dIso115 f eA cx Q.mb (S.shIsoB115 Q)
  obtain ⟨L,B,pL,pB,_,wB⟩ := S.wordB115 Q eA cx bB
  have uW : S.Uses (S.F-A+d) b₁ := (bW b₁ ab).mpr (by simp)
  have uY : S.Uses (S.F-A+a₁+c₁) b₁ := (bB b₁ ab).mpr (by simp)
  obtain ⟨φa,ma,φak,cra,ea⟩ := S.crit2Word115 t f eA Q.mb Q.ma Q.mc (Ne.symm Q.ab) Q.bc Q.ac
    uW uY
  obtain ⟨φc,mc,φck,crc,ec⟩ := S.crit2Word115 t f eA Q.mb Q.mc Q.ma Q.bc (Ne.symm Q.ab)
    (Ne.symm Q.ac) uW (S.via uY (by omega))
  exact ⟨k,r,s,mb,θ,L,B,φa,ma,φc,mc,Q,bW,eA,cx,pr,ps,wA,θk,crb,eb,pL,pB,wB,φak,cra,ea,φck,
    crc,ec⟩

/-- B < α-coefficients: H-b₁ uses neither a₁ nor c₁. -/
theorem ncB1_115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k r s mb θ L B φa ma φc mc : Nat}
    (N : S.NW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B φa ma φc mc) :
    B<k-φa ∧ L<mb ∧ r+θ+1≤B := by
  have Q := N.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ax := S.rowOut115 f Q.ma
  have bB := S.ncB115 t Q N.bW
  obtain ⟨h1,h2⟩ := S.fin1_115 t Q N.eA N.cx N.θk N.crb N.eb N.wB N.wA N.ps
  refine ⟨?_,h1,h2⟩
  apply Classical.byContradiction
  intro le
  have wB := N.wB
  have ea := N.ea
  have pL := N.pL
  have sp := mult_split x (k-φa) (B-(k-φa))
  rw [show k-φa+(B-(k-φa))=B by omega] at sp
  have pb := predMult b₁ (show 0<L by omega)
  have nm := nextMult a₁ ma
  have u : S.Uses (S.F-A+a₁+c₁) a₁ := S.via (S.add (S.add (S.mult_mem ab.1 (L-1))
    (S.mult_mem f.hj.1 (B-(k-φa)))) (S.mult_mem aa.1 ma)) (by omega)
  have := (bB a₁ aa).mp u
  simp at this
  rcases this with e|e
  · exact Q.ab e
  · exact ax.1 e

/-- W = μ a₁ + ν b₁ with μ, ν ≥ 1 and ν+1 < α_b. -/
theorem ncWord115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k r s mb θ L B φa ma φc mc : Nat}
    (N : S.NW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B φa ma φc mc) :
    ∃ μ ν : Nat, 0<μ ∧ 0<ν ∧ ν+1≤mb ∧ S.F-A+d=mult a₁ μ+mult b₁ ν := by
  have Q := N.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ax := S.rowOut115 f Q.ma
  have bx := S.rowOut115 f Q.mb
  have rb := (f.rows b₁ ab).mpr Q.mb
  have bW := N.bW
  have eA := N.eA
  have eb := N.eb
  have θk := N.θk
  have ea := N.ea
  have φak := N.φak
  have sp := mult_split x θ (k-θ)
  rw [show θ+(k-θ)=k by omega] at sp
  have cb : mult b₁ (mb+1)=mult x (k-θ)+d := by omega
  obtain ⟨A₀,B₀,C₀,D₀,pB,pC,w1,w2,alt⟩ := S.pickBoth aa ab bW
  have ub : S.Uses (S.F-A+d) b₁ := (bW b₁ ab).mpr (by simp)
  rcases alt with ⟨e1,e2⟩|⟨e1,e2⟩
  · refine ⟨A₀,B₀,by omega,pB,?_,w1⟩
    apply Classical.byContradiction
    intro le
    have sp2 := mult_split b₁ (mb+1) (B₀-mb)
    rw [show mb+1+(B₀-mb)=B₀+1 by omega] at sp2
    have nb := nextMult b₁ B₀
    have u : S.mem (S.F-A+b₁) := S.via (S.add (S.add (S.mult_mem aa.1 A₀)
      (S.mult_mem ab.1 (B₀-mb))) (S.mult_mem f.hj.1 (k-θ))) (by omega)
    exact (S.reflect t.asym rb).1.1 (by rw [show S.F-(A-b₁)=S.F-A+b₁ by omega];exact u)
  · exfalso
    rw [e1,zeroMult] at w1
    rw [e2,zeroMult] at w2
    by_cases lt : C₀<ma+1
    · have sg := S.shortSingle N.cra lt
      exact Q.ab (sg b₁ ab (S.via ub (by omega))).symm
    · have sp2 := mult_split a₁ (ma+1) (C₀-(ma+1))
      rw [show ma+1+(C₀-(ma+1))=C₀ by omega] at sp2
      have pk := predMult x (show 0<k-φa by omega)
      have u : S.Uses (S.F-A+d) x := S.via (S.add (S.mult_mem aa.1 (C₀-(ma+1)))
        (S.add (S.mult_mem f.hj.1 (k-φa-1)) ab.1)) (by omega)
      have := (bW x f.hj).mp u
      simp at this
      rcases this with e|e
      · exact ax.1 e.symm
      · exact bx.1 e.symm

/-- E87 ncol §3 inequalities: μ+2 ≤ T, L < ν, ω < B. -/
theorem ncIneq115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k r s mb θ L B φa ma φc mc : Nat}
    (N : S.NW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B φa ma φc mc)
    {μ ν : Nat} (pμ : 0<μ) (pν : 0<ν) (νb : ν+1≤mb) (wW : S.F-A+d=mult a₁ μ+mult b₁ ν)
    {T U : Nat} (pT : 0<T) (pU : 0<U) (eAD : A+d=mult a₁ T+mult c₁ U) :
    k-θ<B := by
  have Q := N.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ax := S.rowOut115 f Q.ma
  have ra := (f.rows a₁ aa).mpr Q.ma
  have eA := N.eA
  have eb := N.eb
  have θk := N.θk
  have ec := N.ec
  have φck := N.φck
  have wB := N.wB
  have Bk := (S.ncB1_115 t N).1
  -- U < α_c
  have Uc : U≤mc := by
    apply Classical.byContradiction
    intro le
    have sp := mult_split c₁ (mc+1) (U-(mc+1))
    rw [show mc+1+(U-(mc+1))=U by omega] at sp
    have pa := predMult a₁ (show 0<T by omega)
    exact Q.dab (S.via (S.add (S.add (S.mult_mem aa.1 (T-1)) (S.mult_mem ac.1 (U-(mc+1))))
      (S.mult_mem f.hj.1 (k-φc))) (by omega))
  -- μ+1 < T
  have μT : μ+2≤T := by
    apply Classical.byContradiction
    intro le
    have sp := mult_split c₁ U (mc+1-U)
    rw [show U+(mc+1-U)=mc+1 by omega] at sp
    have spx := mult_split x φc (k-φc)
    rw [show φc+(k-φc)=k by omega] at spx
    have spa := mult_split a₁ T (μ+1-T)
    rw [show T+(μ+1-T)=μ+1 by omega] at spa
    have na := nextMult a₁ μ
    have pb := predMult b₁ pν
    -- T a + b = (mc+1-U) c + φc x + d
    have u : S.mem (S.F-A+a₁) := S.via (S.add (S.add (S.add (S.mult_mem aa.1 (μ+1-T))
      (S.mult_mem ab.1 (ν-1))) (S.mult_mem ac.1 (mc+1-U))) (S.mult_mem f.hj.1 φc)) (by omega)
    exact (S.reflect t.asym ra).1.1 (by rw [show S.F-(A-a₁)=S.F-A+a₁ by omega];exact u)
  -- L < ν
  have Lν : L<ν := by
    apply Classical.byContradiction
    intro le
    have spx := mult_split x B (k-B)
    rw [show B+(k-B)=k by omega] at spx
    have spa := mult_split a₁ (μ+1) (T-μ-1)
    rw [show μ+1+(T-μ-1)=T by omega] at spa
    have na := nextMult a₁ μ
    have spb := mult_split b₁ ν (L-ν)
    rw [show ν+(L-ν)=L by omega] at spb
    have pc := predMult c₁ pU
    have pa := predMult a₁ (show 0<T-μ-1 by omega)
    have sg := S.shortSingle N.cx (show k-B<k+1 by omega)
    have u : S.Uses (mult x (k-B)) a₁ := S.via (S.add (S.add (S.mult_mem aa.1 (T-μ-1-1))
      (S.mult_mem ac.1 (U-1))) (S.mult_mem ab.1 (L-ν))) (by omega)
    exact ax.1 (sg a₁ aa u)
  -- ω < B
  apply Classical.byContradiction
  intro le
  have sp := mult_split x θ (k-θ)
  rw [show θ+(k-θ)=k by omega] at sp
  have sp2 := mult_split x B (k-θ-B)
  rw [show B+(k-θ-B)=k-θ by omega] at sp2
  have spb := mult_split b₁ (mb+1-(ν-L)) (ν-L)
  rw [show mb+1-(ν-L)+(ν-L)=mb+1 by omega] at spb
  have spb2 := mult_split b₁ L (ν-L)
  rw [show L+(ν-L)=ν by omega] at spb2
  have na := nextMult a₁ μ
  have sg := S.shortSingle N.crb (show mb+1-(ν-L)<mb+1 by omega)
  have u : S.Uses (mult b₁ (mb+1-(ν-L))) a₁ := S.via (S.add (S.add
    (S.mult_mem f.hj.1 (k-θ-B)) (S.mult_mem aa.1 μ)) ac.1) (by omega)
  exact Q.ab (sg a₁ aa u)

/-- E87 ncol §4: K_b = {x}, and R = D_b - x is none of the six row values. -/
theorem ncFin115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k r s mb θ L B φa ma φc mc : Nat}
    (N : S.NW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B φa ma φc mc)
    (θB : k-θ<B) : False := by
  have Q := N.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ax := S.rowOut115 f Q.ma
  have bx := S.rowOut115 f Q.mb
  have cx' := S.rowOut115 f Q.mc
  have rb := (f.rows b₁ ab).mpr Q.mb
  have rc := (f.rows c₁ ac).mpr Q.mc
  have eA := N.eA
  have eb := N.eb
  have θk := N.θk
  have wB := N.wB
  have pL := N.pL
  obtain ⟨Bk,Lmb,rB⟩ := S.ncB1_115 t N
  have pr := N.pr
  have m2 := S.critTwo115 ab N.crb
  have sp := mult_split x θ (k-θ)
  rw [show θ+(k-θ)=k by omega] at sp
  have cb : mult b₁ (mb+1)=mult x (k-θ)+d := by omega
  have nb := nextMult b₁ mb
  obtain ⟨p,hp,ex⟩ := S.ncCol115 t Q N.bW ab bx.1
  obtain ⟨q,i,hq,e⟩ := ex.2.1
  have ev := S.colValue114 ab N.crb e
  have Pq := e.1
  have ai := e.2.1
  -- the input of column b₁ is x
  have ix : i=x := by
    have pθ := predMult x (show 0<θ by omega)
    have qx := Pq.1.2 x f.hj.1 f.hj.2.1
    have u : S.Uses (A-b₁+d) i := S.via (S.add qx (S.mult_mem f.hj.1 (θ-1))) (by omega)
    rcases S.rowsOuter115 f Q.mb Q.ma Q.mc Q.ab (Ne.symm Q.bc) Q.ac ai with e'|e'|e'|e'|e'
    · rw [e'] at ev
      have pm := predMult b₁ (show 0<mb by omega)
      exact (Pq.1.1 (S.via (S.mult_mem ab.1 (mb-1)) (by omega))).elim
    · rw [e'] at u;exact (S.shIsoB115 Q a₁ aa ax.1 ax.2 Q.ab (S.via u (by omega))).elim
    · rw [e'] at u;exact (S.shIsoB115 Q c₁ ac cx'.1 cx'.2 (Ne.symm Q.bc) (S.via u (by omega))).elim
    · exact e'
    · rw [e'] at u;exact (rb.1.1 (S.via u (by omega))).elim
  rw [ix] at ev
  have qa : S.P (S.F-(A-a₁)) := S.reflect t.asym ((f.rows a₁ aa).mpr Q.ma)
  have qc : S.P (S.F-(A-c₁)) := S.reflect t.asym rc
  rcases hp with ep|ep|ep <;> rcases hq with eq|eq <;> rw [ep] at eq
  · -- R = p_a: a₁ = (θ+1)x - d + b₁, then q_c ∈ S
    have sp2 := mult_split x (θ+1) (B-θ-1)
    rw [show θ+1+(B-θ-1)=B by omega] at sp2
    have nθ := nextMult x θ
    have pb := predMult b₁ (show 0<L by omega)
    exact qc.1.1 (S.via (S.add (S.add (S.mult_mem ab.1 (L-1)) (S.mult_mem f.hj.1 (B-θ-1)))
      f.hk.1) (by omega))
  · -- R = q_a: H-c₁ uses x
    have pk := predMult x (show 0<k-θ by omega)
    have pk2 := predMult x (show 0<k-θ-1 by omega)
    have u : S.Uses (S.F-A+a₁+b₁) x := S.via (S.add (S.mult_mem f.hj.1 (k-θ-1-1)) f.hk.1)
      (by omega)
    have := (S.shC115 t Q x f.hj).mp u
    simp at this
    rcases this with e'|e'
    · exact cx'.1 e'.symm
    · exact S.dx115 f e'.symm
  · -- R = p_b: d = (θ+1) x
    have nk := nextMult x k
    have spk := mult_split x (k-θ) (θ+1)
    rw [show k-θ+(θ+1)=k+1 by omega] at spk
    exact S.atomSplit115 f.hk f.hj (S.dx115 f) (S.via (S.mult_mem f.hj.1 θ) (by
      have := nextMult x θ
      omega))
  · -- R = q_b: (B+1) x uses a₁
    have spb := mult_split b₁ (L+1) (mb-L-1)
    rw [show L+1+(mb-L-1)=mb by omega] at spb
    have nL := nextMult b₁ L
    have nB := nextMult x B
    have sg := S.shortSingle N.cx (show B+1<k+1 by omega)
    have u : S.Uses (mult x (B+1)) a₁ := S.via (S.add (S.mult_mem ab.1 (mb-L-1)) ac.1)
      (by omega)
    exact ax.1 (sg a₁ aa u)
  · -- R = p_c: b₁ c₁ together in A+x
    have pm := predMult b₁ (show 0<mb by omega)
    exact Q.xbc (S.via (S.mult_mem ab.1 (mb-1)) (by omega))
  · -- R = q_c: H-a₁ = (ω-1) x + d forces B ≥ k
    have pk := predMult x (show 0<k-θ by omega)
    have d1 : mult d 1=d := by rw [nextMult,zeroMult];omega
    have := (S.fin1_115 t Q eA N.cx θk N.crb eb wB (r:=k-θ-1) (s:=1) (by omega) (by omega)).2
    omega

/-- E87 ncol: U(W) = {a₁,b₁} is impossible. -/
theorem ncol115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (bW : S.Both a₁ b₁ (S.F-A+d)) : False := by
  obtain ⟨k,r,s,mb,θ,L,B,φa,ma,φc,mc,N⟩ := S.ncW115 t Q bW
  obtain ⟨μ,ν,pμ,pν,νb,wW⟩ := S.ncWord115 t N
  obtain ⟨T,U,pT,pU,eAD⟩ := S.ncAD115 t Q bW N.eA N.cx
  exact S.ncFin115 t N (S.ncIneq115 t N pμ pν νb wW pT pU eAD)

end
end P20.NS
