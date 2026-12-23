module

public import P20.ThreeInput.ColE115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s o : Int}

/-! E87 ncol_c: W = (α_a−2) a₁ with K_c = {d}.  R = D_c − d is not a row value; the
colour bookkeeping of the paper is replaced by exclusive columns (`twoTwo115`,
`sixCols115`) and the orbit surplus bound `orbitMM115`. -/

theorem ccSetup115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int}
    {k r s mb θ L B μ αd mc D u v j w : Nat}
    (X : S.CX115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc D u v j w)
    {R : Int} (eR : S.Entry R d c₁) :
    D<s ∧ 2≤num g (S.exclusive113 (A-b₁)) ∧ R+d=mult c₁ mc := by
  have V := X.V
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ax := S.rowOut115 f Q.ma
  have bx := S.rowOut115 f Q.mb
  have ev := S.colValue114 ac V.crc eR
  have eC := X.eC
  have eA := V.eA
  have eW := V.eW
  have rk := V.rk
  have Ds : D<s := by
    apply Classical.byContradiction
    intro le
    have e0 : s-D=0 := by have := X.Ds;omega
    rw [e0,zeroMult] at eC
    have nc := nextMult c₁ mc
    have sp := mult_split x r (k-r)
    rw [show r+(k-r)=k by omega] at sp
    have pa := predMult a₁ V.pμ
    have Rc := eR.1.1.2 c₁ ac.1 ac.2.1
    exact S.gap (S.via (S.add (S.add (S.mult_mem f.hj.1 (k-r)) (S.mult_mem aa.1 (μ-1))) Rc)
      (by omega))
  refine ⟨Ds,?_,ev⟩
  have eab := X.eab
  have j2 := X.j2
  have ws := X.ws
  have pD := X.pD
  have pb := predMult b₁ (show 0<j by omega)
  have pd := predMult d (show 0<w by omega)
  have ua : S.Uses (A-b₁+x) a₁ := S.via (S.add (S.mult_mem ab.1 (j-1)) (S.mult_mem f.hk.1 w))
    (by omega)
  have ub : S.Uses (A-b₁+x) b₁ := S.via (S.add (S.add aa.1 (S.mult_mem ab.1 (j-1-1)))
    (S.mult_mem f.hk.1 w)) (by have := predMult b₁ (show 0<j-1 by omega);omega)
  have ud : S.Uses (A-b₁+x) d := S.via (S.add (S.add aa.1 (S.mult_mem ab.1 (j-1)))
    (S.mult_mem f.hk.1 (w-1))) (by omega)
  exact S.heavyExcl115 t (S.visibleAll113 t) (S.crossFree113 t) f.hj (S.triEntry113 f ab Q.mb)
    (by rw [show A-b₁+b₁=A by omega];exact n) (.inl rfl) ((t.atoms x).mpr f.hj)
    (fun h => bx.1 h.2.symm) (S.occThree113 t aa ab f.hk ua ub ud Q.ab bx.2 ax.2)

/-- R is none of the six row values. -/
theorem ccNotJ115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int}
    {k r s mb θ L B μ αd mc D u v j w : Nat}
    (X : S.CX115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc D u v j w)
    {R : Int} (eR : S.Entry R d c₁) :
    R≠A-a₁ ∧ R≠S.F-(A-a₁) ∧ R≠A-b₁ ∧ R≠S.F-(A-b₁) ∧ R≠A-c₁ ∧ R≠S.F-(A-c₁) := by
  obtain ⟨Ds,hb2,ev⟩ := S.ccSetup115 t X eR
  have V := X.V
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ax := S.rowOut115 f Q.ma
  have bx := S.rowOut115 f Q.mb
  have cx' := S.rowOut115 f Q.mc
  obtain ⟨dAB,dBC⟩ := S.cxDist115 t Q
  have eC := X.eC
  have wC := X.wC
  have eA := V.eA
  have eW := V.eW
  have rk := V.rk
  have m2 := S.critTwo115 ac V.crc
  have pm := predMult c₁ (show 0<mc by omega)
  have nD := nextMult d D
  have hc : S.F-A+a₁+b₁=R+mult d (D+1) := by omega
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_⟩
  · -- R = p_a: R + c heavy unless s = D+1, then 2a = (k-r) x + c
    have nc := nextMult c₁ mc
    by_cases sD : s-D=1
    · rw [sD] at eC
      have d1 : mult d 1=d := by rw [nextMult,zeroMult];omega
      have a2 : mult a₁ 2=a₁+a₁ := by rw [nextMult,nextMult,zeroMult];omega
      have sp := mult_split x r (k-r)
      rw [show r+(k-r)=k by omega] at sp
      have sa := S.shortSingle V.cra (show 2<μ+1+1 by have := V.pμ;omega)
      exact Q.ac (sa c₁ ac (S.via (S.mult_mem f.hj.1 (k-r)) (by omega))).symm
    · have pr := predMult x V.pr
      have pd := predMult d (show 0<s-D-1 by omega)
      have spd := nextMult d (s-D-1)
      rw [show s-D-1+1=s-D by omega] at spd
      have ua : S.Uses (A-a₁+c₁) a₁ := S.via (S.add (S.mult_mem f.hj.1 r)
        (S.mult_mem f.hk.1 (s-D-1))) (by omega)
      have ux : S.Uses (A-a₁+c₁) x := S.via (S.add (S.add aa.1 (S.mult_mem f.hj.1 (r-1)))
        (S.mult_mem f.hk.1 (s-D-1))) (by omega)
      have ud : S.Uses (A-a₁+c₁) d := S.via (S.add (S.add aa.1 (S.mult_mem f.hj.1 r))
        (S.mult_mem f.hk.1 (s-D-1-1))) (by omega)
      have ha := S.heavyExcl115 t (S.visibleAll113 t) (S.crossFree113 t) f.hj
        (S.triEntry113 f aa Q.ma) (by rw [show A-a₁+a₁=A by omega];exact n) (.inl rfl)
        ((t.atoms c₁).mpr ac) (fun h => Q.ac h.2.symm)
        (S.occThree113 t aa f.hj f.hk ua ux ud ax.1 (S.dx115 f).symm ax.2)
      exact S.twoTwo115 t (S.visibleAll113 t) (S.crossFree113 t) f n
        (fun h => Q.ab (by omega)) (fun h => dAB (by omega)) hb2 ha
  · have pd := mult_split d 1 D
    have d1 : mult d 1=d := by rw [nextMult,zeroMult];omega
    exact S.atomSplit115 ab f.hk bx.2 (S.via (S.mult_mem f.hk.1 D) (by omega))
  · exact Q.dbc (S.via (S.mult_mem ac.1 (mc-1)) (by omega))
  · have pd := mult_split d 1 D
    have d1 : mult d 1=d := by rw [nextMult,zeroMult];omega
    exact S.atomSplit115 aa f.hk ax.2 (S.via (S.mult_mem f.hk.1 D) (by omega))
  · have nc := nextMult c₁ mc
    have sp := mult_split x r (k-r)
    rw [show r+(k-r)=k by omega] at sp
    have spd := mult_split d 1 (s-D-1)
    rw [show 1+(s-D-1)=s-D by omega] at spd
    have d1 : mult d 1=d := by rw [nextMult,zeroMult];omega
    have sg := S.shortSingle V.cx (show k-r<k+1 by omega)
    exact ax.1 (sg a₁ aa (S.via (S.mult_mem f.hk.1 (s-D-1)) (by omega)))
  · by_cases m1 : mc-1=0
    · rw [m1,zeroMult] at pm
      have := S.multPos115 aa V.pμ
      omega
    · have pm2 := predMult c₁ (show 0<mc-1 by omega)
      have sa := S.shortSingle V.cra (show μ<μ+1+1 by omega)
      exact Q.ac (sa c₁ ac (S.via (S.mult_mem ac.1 (mc-1-1)) (by omega))).symm

theorem colNe115 {c' z' p' q'' k'' : Int} (ec : S.exclusive113 p' c') (ez : S.Entry q'' k'' z')
    (h1 : q''≠p') (h2 : q''≠S.F-p') : c'≠z' := by
  intro hh
  rw [hh] at ec
  rcases ec.2.2 _ _ ez with e|e
  · exact h1 e
  · exact h2 e

/-- J has only two colours: p_c = q_a. -/
theorem ccSc115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int}
    {k r s mb θ L B μ αd mc D u v j w : Nat}
    (X : S.CX115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc D u v j w)
    {R : Int} (eR : S.Entry R d c₁) : A-c₁=S.F-(A-a₁) := by
  obtain ⟨_,hb2,_⟩ := S.ccSetup115 t X eR
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := S.ccNotJ115 t X eR
  have V := X.V
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have nc := S.crossFree113 t
  have aa := S.rowAtom114 f Q.ma
  have ac := S.rowAtom114 f Q.mc
  have cx' := S.rowOut115 f Q.mc
  obtain ⟨dAB,dBC⟩ := S.cxDist115 t Q
  have tri : S.Triple113 g x := ⟨f.hj,_,_,S.triEntry113 f aa Q.ma,by simpa using n⟩
  have nx' (y' p' : Int) (e : S.exclusive113 p' y') : x≠y' := fun hh =>
    S.notExclusive113 t tri _ (hh ▸ e)
  apply Classical.byContradiction
  intro sc
  obtain ⟨b₁',b₂',e1,e2,n12⟩ := S.twoExcl115 hb2 t.nd
  obtain ⟨ya,eya,_⟩ := S.rowExcl115 t nc f n Q.ma
  obtain ⟨yc,eyc,_⟩ := S.rowExcl115 t nc f n Q.mc
  have ab' := Q.ab
  have ac' := Q.ac
  have bc' := Q.bc
  exact S.sixCols115 t f.hj e1.1 e2.1 eya.1 eyc.1 ac
    (nx' _ _ e1) (nx' _ _ e2) (nx' _ _ eya) (nx' _ _ eyc) cx'.1.symm
    n12 (S.disCol115 e1 eya (fun e => ab' (by omega)) (fun e => dAB (by omega)))
    (S.disCol115 e1 eyc (fun e => bc' (by omega)) (fun e => dBC (by omega)))
    (S.colNe115 e1 eR r3 r4)
    (S.disCol115 e2 eya (fun e => ab' (by omega)) (fun e => dAB (by omega)))
    (S.disCol115 e2 eyc (fun e => bc' (by omega)) (fun e => dBC (by omega)))
    (S.colNe115 e2 eR r3 r4)
    (S.disCol115 eya eyc (fun e => ac' (by omega)) (fun e => sc (by omega)))
    (S.colNe115 eya eR r1 r2) (S.colNe115 eyc eR r5 r6)

/-- The colour of R owns at most one exclusive column, so its surplus is at most 2:
θ = 0 and s = D+1. -/
theorem ccTheta115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int}
    {k r s mb θ L B μ αd mc D u v j w : Nat}
    (X : S.CX115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc D u v j w)
    {R : Int} (eR : S.Entry R d c₁) : θ=0 ∧ s=D+1 := by
  obtain ⟨Ds,hb2,ev⟩ := S.ccSetup115 t X eR
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := S.ccNotJ115 t X eR
  have sc := S.ccSc115 t X eR
  have V := X.V
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have nc := S.crossFree113 t
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ax := S.rowOut115 f Q.ma
  have bx := S.rowOut115 f Q.mb
  have cx' := S.rowOut115 f Q.mc
  have hR := eR.1
  have e1 : num g (S.exclusive113 R)≤1 := by
    apply Classical.byContradiction
    intro h
    exact S.twoTwo115 t (S.visibleAll113 t) nc f n r3 r4 hb2 (by omega)
  have o := S.orbitMM115 t nc hR
  have nn (q : Int) : 0≤S.surplus113 g q := by
    unfold surplus113
    have u := totLe (l:=g) (w:=fun _ => 0) (v:=fun k => max 0 (S.val113 g q k-4))
      (fun _ _ => by omega)
    rw [totConst,Int.zero_mul] at u
    exact u
  have mm0 : 0≤S.mmCount115 g R := by
    unfold mmCount115
    have u := totLe (l:=g) (w:=fun _ => 0) (v:=fun k => num g (S.mm115 R k))
      (fun k _ => (numBounds g (S.mm115 R k)).1)
    rw [totConst,Int.zero_mul] at u
    exact u
  have v6 {p' i' : Int} (h : 3≤S.occ g (p'+i')) : 6≤S.val113 g p' i' := by
    have := S.rowBound113 (g:=g) (p:=p') (i:=i');unfold val113;omega
  have eC := X.eC
  have wC := X.wC
  have eW := V.eW
  have eb := V.eb
  have pD := X.pD
  have m2 := S.critTwo115 ab V.crb
  have nD := nextMult d D
  have nc' := nextMult c₁ mc
  have hc : S.F-A+a₁+b₁=R+mult d (D+1) := by omega
  have pdD := predMult d pD
  -- R' + b is heavy
  have hb : 3≤S.occ g (S.F-R+b₁) := by
    have pa := predMult a₁ V.pμ
    exact S.occThree113 t aa ac f.hk
      (S.via (S.add (S.add (S.mult_mem aa.1 (μ-1)) ac.1) (S.mult_mem f.hk.1 D)) (by omega))
      (S.via (S.add (S.mult_mem aa.1 μ) (S.mult_mem f.hk.1 D)) (by omega))
      (S.via (S.add (S.add (S.mult_mem aa.1 μ) ac.1) (S.mult_mem f.hk.1 (D-1))) (by omega))
      Q.ac cx'.2 ax.2
  have vb := v6 hb
  have mb' := (t.atoms b₁).mpr ab
  have ma' := (t.atoms a₁).mpr aa
  have mc' := (t.atoms c₁).mpr ac
  refine ⟨?_,?_⟩
  · apply Classical.byContradiction
    intro θ0
    have pθ := predMult x (show 0<θ by omega)
    have pm := predMult b₁ (show 0<mb by omega)
    have nm := nextMult b₁ mb
    have ha : 3≤S.occ g (S.F-R+a₁) := S.occThree113 t ab f.hj f.hk
      (S.via (S.add (S.add (S.mult_mem ab.1 (mb-1)) (S.mult_mem f.hj.1 θ))
        (S.mult_mem f.hk.1 D)) (by omega))
      (S.via (S.add (S.add (S.mult_mem ab.1 mb) (S.mult_mem f.hj.1 (θ-1)))
        (S.mult_mem f.hk.1 D)) (by omega))
      (S.via (S.add (S.add (S.mult_mem ab.1 mb) (S.mult_mem f.hj.1 θ))
        (S.mult_mem f.hk.1 (D-1))) (by omega))
      bx.1 (S.dx115 f).symm bx.2
    have va := v6 ha
    have two := S.surplusTwo113 (p:=S.F-R) t.nd mb' ma' (Ne.symm Q.ab)
    by_cases mid : R=S.F-R
    · have := (o.2 mid)
      rw [← mid] at two vb va
      omega
    · have := o.1 mid
      have := nn R
      omega
  · apply Classical.byContradiction
    intro sD
    have pr := predMult x V.pr
    have pd := predMult d (show 0<s-D-1 by omega)
    have spd := nextMult d (s-D-1)
    rw [show s-D-1+1=s-D by omega] at spd
    have hc2 : 3≤S.occ g (R+c₁) := S.occThree113 t aa f.hj f.hk
      (S.via (S.add (S.mult_mem f.hj.1 r) (S.mult_mem f.hk.1 (s-D-1))) (by omega))
      (S.via (S.add (S.add aa.1 (S.mult_mem f.hj.1 (r-1))) (S.mult_mem f.hk.1 (s-D-1)))
        (by omega))
      (S.via (S.add (S.add aa.1 (S.mult_mem f.hj.1 r)) (S.mult_mem f.hk.1 (s-D-1-1)))
        (by omega))
      ax.1 (S.dx115 f).symm ax.2
    have vc := v6 hc2
    by_cases mid : R=S.F-R
    · have two := S.surplusTwo113 (p:=R) t.nd mc' mb' Q.bc.symm
      rw [← mid] at vb
      have := o.2 mid
      omega
    · have s1 := S.surplusOne113 (g:=g) (p:=R) mc'
      have s2 := S.surplusOne113 (g:=g) (p:=S.F-R) mb'
      have := o.1 mid
      omega

set_option maxHeartbeats 2000000 in
/-- E87 ncol_c §3 end: p_a+x = R'+a is a return with a J colour and the colour of R. -/
theorem ccFin115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int}
    {k r s mb θ L B μ αd mc D u v j w : Nat}
    (X : S.CX115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc D u v j w)
    {R : Int} (eR : S.Entry R d c₁) : False := by
  obtain ⟨Ds,hb2,ev⟩ := S.ccSetup115 t X eR
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := S.ccNotJ115 t X eR
  have sc := S.ccSc115 t X eR
  obtain ⟨θ0,sD⟩ := S.ccTheta115 t X eR
  have V := X.V
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have nc := S.crossFree113 t
  have vis := S.visibleAll113 t
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ax := S.rowOut115 f Q.ma
  have bx := S.rowOut115 f Q.mb
  have cx' := S.rowOut115 f Q.mc
  have ra := (f.rows a₁ aa).mpr Q.ma
  obtain ⟨dAB,dBC⟩ := S.cxDist115 t Q
  have tri : S.Triple113 g x := ⟨f.hj,_,_,S.triEntry113 f aa Q.ma,by simpa using n⟩
  have eA := V.eA
  have eb := V.eb
  have wB := V.wB
  have Bk := V.Bk
  have eab := X.eab
  have jL := X.jL
  have ws := X.ws
  have wC := X.wC
  have pD := X.pD
  have m2 := S.critTwo115 ab V.crb
  subst θ0
  rw [zeroMult] at eb
  -- L = 0
  have L0 : L=0 := by
    apply Classical.byContradiction
    intro z
    have spx := mult_split x B (k-B)
    rw [show B+(k-B)=k by omega] at spx
    have pb := predMult b₁ (show 0<L by omega)
    have sg := S.shortSingle V.cx (show k-B<k+1 by omega)
    exact bx.1 (sg b₁ ab (S.via (S.mult_mem ab.1 (L-1)) (by omega)))
  subst L0
  have jm : j=mb := by omega
  subst jm
  have wD : w=D := by omega
  subst wD
  -- the return V = p_a + x = R' + a
  have nD := nextMult d w
  have nc' := nextMult c₁ mc
  have hc : S.F-A+a₁+b₁=R+mult d (w+1) := by omega
  have nm := nextMult b₁ j
  have eV : A-a₁+x=mult b₁ j+mult d w := by omega
  have eV2 : S.F-R+a₁=A-a₁+x := by omega
  have qa := S.reflect t.asym ra
  have hR := eR.1
  have pm := predMult b₁ (show 0<j by omega)
  have pdD := predMult d pD
  by_cases pr : S.pureReturn (S.F-(A-a₁)) a₁
  · obtain ⟨y,ay,sgy⟩ := pr
    have e1 : S.Entry (S.F-(A-a₁)) a₁ y := ⟨qa,aa,sgy⟩
    have e2 : S.Entry R x y := ⟨hR,f.hj,by rw [show R+x=S.F-(A-a₁)+a₁ by omega];exact sgy⟩
    have yx : y≠x := by
      intro hh
      rw [hh] at e2
      have := S.colValue114 f.hj V.cx e2
      have pk := predMult x (show 0<k by have := V.rk;omega)
      exact hR.1.1 (S.via (S.mult_mem f.hj.1 (k-1)) (by omega))
    have yc : y≠c₁ := by
      intro hh
      rw [hh] at e1
      exact (S.rowOut115 f Q.ma).2 (S.cwKc115 t V e1)
    obtain ⟨b₁',b₂',f1,f2,n12⟩ := S.twoExcl115 hb2 t.nd
    obtain ⟨ya,eya,_⟩ := S.rowExcl115 t nc f n Q.ma
    have nx' (y' p' : Int) (e : S.exclusive113 p' y') : x≠y' := fun hh =>
      S.notExclusive113 t tri _ (hh ▸ e)
    have ab' := Q.ab
    exact S.sixCols115 t f.hj f1.1 f2.1 eya.1 ay ac
      (nx' _ _ f1) (nx' _ _ f2) (nx' _ _ eya) (Ne.symm yx) cx'.1.symm
      n12 (S.disCol115 f1 eya (fun e => ab' (by omega)) (fun e => dAB (by omega)))
      (S.colNe115 f1 e2 r3 r4) (S.colNe115 f1 eR r3 r4)
      (S.disCol115 f2 eya (fun e => ab' (by omega)) (fun e => dAB (by omega)))
      (S.colNe115 f2 e2 r3 r4) (S.colNe115 f2 eR r3 r4)
      (S.colNe115 eya e2 r1 r2) (S.colNe115 eya eR r1 r2) yc
  · have notP : ¬S.pureReturn (A-a₁) x := by
      rintro ⟨y,ay,sgy⟩
      have hb := sgy b₁ ab (S.via (S.add (S.mult_mem ab.1 (j-1)) (S.mult_mem f.hk.1 w))
        (by omega))
      have hd := sgy d f.hk (S.via (S.add (S.mult_mem ab.1 j) (S.mult_mem f.hk.1 (w-1)))
        (by omega))
      exact bx.2 (hb.trans hd.symm)
    have m : S.mm115 (A-a₁) x a₁ :=
      ⟨ax.1.symm,by rw [show A-a₁+x-a₁=S.F-R by omega];exact S.reflect t.asym hR,notP,pr⟩
    have ha := S.mmExcl115 t vis nc f.hj (S.triEntry113 f aa Q.ma)
      (by rw [show A-a₁+a₁=A by omega];exact n) ((t.atoms x).mpr f.hj)
      ((t.atoms a₁).mpr aa) m
    exact S.twoTwo115 t vis nc f n (fun h => Q.ab (by omega)) (fun h => dAB (by omega)) hb2 ha

/-- E87 col: the shape W = (α_a−2) a₁ is impossible. -/
theorem col115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (sgW : S.Single (S.F-A+d) a₁) : False := by
  obtain ⟨k,r,s,mb,θ,L,B,μ,αd,mc,D,u,v,j,w,X⟩ := S.cxAll115 t Q sgW
  by_cases h : ∃ q i, S.Entry q i c₁
  · obtain ⟨q,i,e⟩ := h
    have := S.cwKc115 t X.V e
    subst this
    exact S.ccFin115 t X e
  · exact S.ceFin115 t X (fun q i e => h ⟨q,i,e⟩)

end
end P20.NS
