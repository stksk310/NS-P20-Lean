module

public import P20.ThreeInput.Four115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s o : Int}

set_option maxHeartbeats 1000000 in
/-- E86 count_one §5, last step: column h holds p_i (input j) and p_h (input d). -/
theorem oeJcount115 (t : S.LargeAS l g) {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀)
    (ux : S.Uses (A-j+i) x) (ud : S.Uses (A-j+i) d) (sc : A-j=S.F-(A-i))
    (eI : S.Entry (A-i) j h) (eH : S.Entry (A-h) d h) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have ai := S.rowAtom114 f Q.mi
  have aj := S.rowAtom114 f Q.mj
  have ah := S.rowAtom114 f Q.mh
  have ri := (f.rows i ai).mpr Q.mi
  have rh := (f.rows h ah).mpr Q.mh
  have jx := S.rowOut115 f Q.mj
  have hx := S.rowOut115 f Q.mh
  -- counting: the third colour
  have tri : S.Triple113 g x := ⟨f.hj,_,_,S.triEntry113 f ai Q.mi,by simpa using n⟩
  obtain ⟨c₁,c₂,e1,e2,n12⟩ := S.twoExcl115 (S.oeExcl115 t Q ux ud) t.nd
  obtain ⟨yh,eyh,_⟩ := S.rowExcl115 t nc f n Q.mh
  obtain ⟨r₀,mr₀,a1,a2,a3,a4⟩ := S.apart113 t (A-j) (A-h)
  have hr₀ := (t.complete.2 r₀).mp mr₀
  obtain ⟨y,my,yx,q,k',hq,e3⟩ := S.other113 t vis nc tri hr₀
  have dc := S.oeDc115 Q
  have colNe (c' z' p' q' k'' : Int) (ec : S.exclusive113 p' c') (ez : S.Entry q' k'' z')
      (h1 : q'≠p') (h2 : q'≠S.F-p') : c'≠z' := by
    intro hh
    rw [hh] at ec
    rcases ec.2.2 _ _ ez with e|e
    · exact h1 e
    · exact h2 e
  have nx' (y' p' : Int) (e : S.exclusive113 p' y') : x≠y' := fun hh =>
    S.notExclusive113 t tri _ (hh ▸ e)
  have ak' := e3.2.1
  by_cases yh' : y=h
  · rw [yh'] at e3
    have s1 := S.sameCol115 ah eI e3
    have s2 := S.sameCol115 ah eH e3
    have kj : j≠k' := by
      intro hh
      rcases hq with e|e <;> omega
    have kd : d≠k' := by
      intro hh
      rcases hq with e|e <;> omega
    have ge := S.inpThree115 (g:=g) (V:=A-i+j) t aj f.hk ak'
      (by rw [show A-i+j-j=A-i by omega];exact ri)
      (by rw [show A-i+j-d=A-h by omega];exact rh)
      (by rw [show A-i+j-k'=q by omega];exact e3.1)
      jx.2 kd kj
    have le := S.threeInputs113 t nc ah eI
    have triH : S.Triple113 g h := ⟨ah,_,_,eI,by omega⟩
    exact hx.1 (S.only113 t nc triH tri)
  · have dj1 : A-h≠A-j := fun e => Q.jh (by omega)
    have dj2 : A-h≠S.F-(A-j) := fun e => Q.ih (by omega)
    exact S.sixCols115 t f.hj e1.1 e2.1 eyh.1 ah ((t.atoms y).mp my)
      (nx' _ _ e1) (nx' _ _ e2) (nx' _ _ eyh) hx.1.symm (Ne.symm yx)
      n12 (S.disCol115 e1 eyh dj1 dj2) (colNe _ _ _ _ _ e1 eH dj1 dj2)
      (colNe _ _ _ _ _ e1 e3 (by rcases hq with e|e <;> omega) (by rcases hq with e|e <;> omega))
      (S.disCol115 e2 eyh dj1 dj2) (colNe _ _ _ _ _ e2 eH dj1 dj2)
      (colNe _ _ _ _ _ e2 e3 (by rcases hq with e|e <;> omega) (by rcases hq with e|e <;> omega))
      (colNe _ _ _ _ _ eyh eI (fun e => Q.ih (by omega)) dc)
      (colNe _ _ _ _ _ eyh e3 (by rcases hq with e|e <;> omega) (by rcases hq with e|e <;> omega))
      (fun e => yh' e.symm)


set_option maxHeartbeats 4000000 in
/-- E86 count_one §5: W = μ j with the orientation i + r x = j + s d.  The coefficient
comparison gives r = 1, s = v_j+1, p_i = q_j, then p_i+j = D_h and p_h+d = D_h; with the third
colour the column h would be a second triple column, otherwise there are six columns. -/
theorem oeJ115 (t : S.LargeAS l g) {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀)
    {k : Nat} (eA : A=mult x k) (cx : S.Critical x (k+1))
    {r s : Nat} (pr : 0<r) (rk : r<k) (ps : 0<s) (w : i+mult x r=j+mult d s)
    (sgW : S.Single (S.F-A+d) j) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have ai := S.rowAtom114 f Q.mi
  have aj := S.rowAtom114 f Q.mj
  have ah := S.rowAtom114 f Q.mh
  have ri := (f.rows i ai).mpr Q.mi
  have rj := (f.rows j aj).mpr Q.mj
  have rh := (f.rows h ah).mpr Q.mh
  have ix := S.rowOut115 f Q.mi
  have jx := S.rowOut115 f Q.mj
  have hx := S.rowOut115 f Q.mh
  obtain ⟨ux,ud⟩ := S.oeUses115 f eA pr rk ps w
  obtain ⟨m,eW,pm,crj,eE⟩ := Q.L4.row j aj Q.mj sgW
  have eDj := S.colValue114 aj crj eE
  have uWj : S.Uses (S.F-A+d) j := by rw [eW];exact S.usesPow aj pm
  -- the edge is on the d side
  have ed : e₀=d := by
    rcases Q.go with e|e
    · exfalso
      have iso : S.isoD115 A x d j := by
        intro w' aw wx wd wj tog
        rcases S.rowsOuter115 f Q.mj Q.mi Q.mh Q.ij (Ne.symm Q.jh) Q.ih aw with e'|e'|e'|e'|e'
        · exact wj e'
        · rw [e'] at tog
          rw [e] at Q
          exact Q.L4.toStage113.apart i j ai aj Q.mi Q.mj Q.ij Q.e
            (show S.mem (A+d-i-j) from S.via tog (by omega))
        · rw [e'] at tog
          exact Q.dj (show S.mem (A+d-h-j) from S.via tog (by omega))
        · exact wx e'
        · exact wd e'
      obtain ⟨mid,_⟩ := S.midIso115 t Q.L4 Q.mj iso sgW
      rw [e] at Q
      exact S.gap (S.via (S.add Q.e ux) (by omega))
    · exact e
  have Qe : S.mem (A+d-i-j) := by have := Q.e;rw [ed] at this;exact this
  have nxij : ¬S.Together (A+x) i j := fun tx =>
    Q.L4.toStage113.apart i j ai aj Q.mi Q.mj Q.ij tx Qe
  obtain ⟨mh,θ,_,crh,eh⟩ := S.dIso115 f eA cx Q.mh (S.oeIsoH115 Q)
  obtain ⟨nH,vH,wH⟩ := S.xWord115 f Q.mh (by
    intro w' aw uw
    rcases S.rowsOuter115 f Q.mh Q.mi Q.mj Q.ih Q.jh Q.ij aw with e'|e'|e'|e'|e'
    · exact .inl e'
    · rw [e'] at uw;exact (Q.xi (show S.mem (A+x-h-i) from S.via uw (by omega))).elim
    · rw [e'] at uw;exact (Q.xj (show S.mem (A+x-h-j) from S.via uw (by omega))).elim
    · rw [e'] at uw;exact (S.noLoop rh.1 x uw).elim
    · exact .inr e')
  have onlyJ : ∀ w', S.Atom w' → S.Uses (A-j+x) w' → w'=j ∨ w'=d := by
    intro w' aw uw
    rcases S.rowsOuter115 f Q.mj Q.mi Q.mh Q.ij (Ne.symm Q.jh) Q.ih aw with e'|e'|e'|e'|e'
    · exact .inl e'
    · rw [e'] at uw;exact (nxij (show S.mem (A+x-i-j) from S.via uw (by omega))).elim
    · rw [e'] at uw;exact (Q.xj (show S.mem (A+x-h-j) from S.via uw (by omega))).elim
    · rw [e'] at uw;exact (S.noLoop rj.1 x uw).elim
    · exact .inr e'
  obtain ⟨nJ,vJ,wJ⟩ := S.xWord115 f Q.mj onlyJ
  -- u_h < α_h
  have uh : nH+1<mh+1 := by
    apply Classical.byContradiction
    intro le
    have dm := S.diffMult ah.1 (show mh+1≤nH+1 by omega)
    have n1 := nextMult x θ
    have u : S.Uses (mult x (θ+1)) d := S.via (S.add dm (S.mult_mem f.hk.1 vH)) (by omega)
    have := S.critLe115 cx f.hk (S.dx115 f) u
    omega
  -- v_j < v_h
  have vjh : vJ<vH := by
    apply Classical.byContradiction
    intro le
    have dm := S.diffMult f.hk.1 (show vH≤vJ by omega)
    have nj := nextMult j nJ
    have u : S.Uses (mult h (nH+1)) j := S.via (S.add (S.mult_mem aj.1 nJ) dm) (by omega)
    have := S.critLe115 crh aj Q.jh u
    omega
  -- v_h < α_d
  obtain ⟨αd0,crd0⟩ := S.criticalExists f.hk f.hj (S.dx115 f).symm
  have αd2 := S.critTwo115 f.hk crd0
  obtain ⟨αd,rfl⟩ : ∃ a', αd0=a'+1 := ⟨αd0-1,by omega⟩
  have crd : S.Critical d (αd+1) := crd0
  have vhd : vH<αd+1 := by
    apply Classical.byContradiction
    intro le
    have sp := mult_split d (αd+1) (vH-(αd+1))
    rw [show αd+1+(vH-(αd+1))=vH by omega] at sp
    have nh := nextMult h nH
    have only : ∀ w', S.Atom w' → S.Uses (mult d (αd+1)) w' → w'=d ∨ w'=h := by
      intro w' aw uw
      have u2 : S.Uses (A-h+x) w' := S.usesOf115
        (show A-h+x=(mult h nH+mult d (vH-(αd+1)))+mult d (αd+1) by omega)
        (S.add (S.mult_mem ah.1 nH) (S.mult_mem f.hk.1 _)) uw
      rcases S.rowsOuter115 f Q.mh Q.mi Q.mj Q.ih Q.jh Q.ij aw with e'|e'|e'|e'|e'
      · exact .inr e'
      · rw [e'] at u2;exact (Q.xi (show S.mem (A+x-h-i) from S.via u2 (by omega))).elim
      · rw [e'] at u2;exact (Q.xj (show S.mem (A+x-h-j) from S.via u2 (by omega))).elim
      · rw [e'] at u2;exact (S.noLoop rh.1 x u2).elim
      · exact .inl e'
    obtain ⟨r',crh',eq'⟩ := S.twoCrit114 f.hk ah hx.2.symm crd only
    have rr' : r'=mh := by have := S.criticalUnique crh' crh;omega
    subst rr'
    have sp3 := mult_split x (k-θ-1) (θ+1)
    rw [show k-θ-1+(θ+1)=k by omega] at sp3
    have n1 := nextMult x θ
    have ux' : S.Uses (mult d (αd+1)) x :=
      S.via (S.add (S.mult_mem f.hj.1 (k-θ-1)) f.hk.1) (by omega)
    rcases only x f.hj ux' with e'|e'
    · exact S.dx115 f e'.symm
    · exact hx.1 e'.symm
  -- u_j ≥ α_j
  have dm1 := S.diffMult f.hk.1 (show vJ≤vH by omega)
  have nh := nextMult h nH
  have uj : S.Uses (mult j (nJ+1)) h := S.via (S.add (S.mult_mem ah.1 nH) dm1) (by omega)
  have geJ := S.critLe115 crj ah (Ne.symm Q.jh) uj
  -- u_j = α_j
  have eqJ : nJ=m+1 := by
    apply Classical.byContradiction
    intro ne
    have sp := mult_split j (m+1+1) (nJ-(m+1+1))
    rw [show m+1+1+(nJ-(m+1+1))=nJ by omega] at sp
    have nj := nextMult j nJ
    have only : ∀ w', S.Atom w' → S.Uses (mult j (m+1+1)) w' → w'=j ∨ w'=d := by
      intro w' aw uw
      have u2 : S.Uses (A-j+x) w' := S.usesOf115
        (show A-j+x=(mult j (nJ-(m+1+1))+mult d vJ)+mult j (m+1+1) by omega)
        (S.add (S.mult_mem aj.1 _) (S.mult_mem f.hk.1 vJ)) uw
      exact onlyJ w' aw u2
    obtain ⟨r',crd',eq'⟩ := S.twoCrit114 aj f.hk jx.2 crj only
    have rr' : r'+1=αd+1 := S.criticalUnique crd' crd
    have sq := mult_split d vH (r'+1+vJ-vH)
    rw [show vH+(r'+1+vJ-vH)=r'+1+vJ by omega] at sq
    have sq2 := mult_split d (r'+1) vJ
    have u : S.Uses (mult h (nH+1)) j :=
      S.via (S.add (S.mult_mem aj.1 (nJ-(m+1+1))) (S.mult_mem f.hk.1 (r'+1+vJ-vH))) (by omega)
    have := S.critLe115 crh aj Q.jh u
    omega
  subst eqJ
  -- v_j < s
  have nx := nextMult x k
  have nj := nextMult j (m+1)
  have vjs : vJ<s := by
    apply Classical.byContradiction
    intro le
    have sq := mult_split d s (vJ-s)
    rw [show s+(vJ-s)=vJ by omega] at sq
    have sp := mult_split x (k+1-r) r
    rw [show k+1-r+r=k+1 by omega] at sp
    have u : S.Uses (mult x (k+1-r)) i :=
      S.via (S.add (S.mult_mem aj.1 (m+1)) (S.mult_mem f.hk.1 (vJ-s))) (by omega)
    have := S.critLe115 cx ai ix.1 u
    omega
  -- the d coefficient of Y_ij vanishes
  have sv : s=vJ+1 := by
    apply Classical.byContradiction
    intro ne
    have sq := mult_split d (vJ+1+1) (s-(vJ+1+1))
    rw [show vJ+1+1+(s-(vJ+1+1))=s by omega] at sq
    have d2 := nextMult d (vJ+1)
    have d1 := nextMult d vJ
    have sp := mult_split x (k+1-r) r
    rw [show k+1-r+r=k+1 by omega] at sp
    have u : S.mem (S.F-A+i+j-d) :=
      S.via (S.add (S.mult_mem f.hj.1 (k+1-r)) (S.mult_mem f.hk.1 (s-(vJ+1+1)))) (by omega)
    exact S.gap (S.via (S.add u Qe) (by omega))
  subst sv
  have yEq : S.F-A+i+j=mult x (k+1-r) := by
    have sp := mult_split x (k+1-r) r
    rw [show k+1-r+r=k+1 by omega] at sp
    have d1 := nextMult d vJ
    omega
  -- the pure reflection forces complementary rows i,j and r = 1
  have sc : A-j=S.F-(A-i) := by
    apply Classical.byContradiction
    intro sc
    have o2 := Q.L4.toStage113.mirror i j ai aj Q.mi Q.mj Q.ij sc
    have sg := S.shortSingle cx (show k+1-r<k+1 by omega)
    rw [← yEq] at sg
    have := S.occSingle115 (g:=g) t sg
    omega
  have r1 : r=1 := by
    have e1 : mult x (k+1-r)=mult x k := by omega
    rw [multNat115,multNat115] at e1
    have := Int.eq_of_mul_eq_mul_right (show x≠0 by have := f.hj.2.1;omega) e1
    omega
  subst r1
  have m1 : mult x 1=x := by rw [nextMult,zeroMult];omega
  -- p_i + j avoids d, hence v_h = v_j + 1 and p_i + j = u_h h
  have uWi : S.Uses (S.F-(A-i)+d) j := S.via (S.add uWj ai.1) (by omega)
  have vv : vH=vJ+1 := by
    apply Classical.byContradiction
    intro ne
    have sq := mult_split d (vJ+1+1) (vH-(vJ+1+1))
    rw [show vJ+1+1+(vH-(vJ+1+1))=vH by omega] at sq
    have d2 := nextMult d (vJ+1)
    have d1 := nextMult d vJ
    have u : S.Uses (A-i+j) d :=
      S.via (S.add (S.mult_mem ah.1 (nH+1)) (S.mult_mem f.hk.1 (vH-(vJ+1+1)))) (by omega)
    exact S.gap (S.via (S.add u uWi) (by omega))
  subst vv
  have pij : A-i+j=mult h (nH+1) := by
    have d1 := nextMult d vJ
    omega
  have eI : S.Entry (A-i) j h := ⟨ri,aj,by rw [pij];exact S.shortSingle crh uh⟩
  have cvI := S.colValue114 ah crh eI
  -- θ_h = 0, so p_h + d = D_h
  have θ0 : θ=0 := by
    apply Classical.byContradiction
    intro θp
    have m' := ri.1.2 (mult x θ) (S.mult_mem f.hj.1 θ) (S.multPos115 f.hj (by omega))
    have nh' := nextMult h mh
    exact Q.dj (show S.mem (A+d-h-j) from S.via m' (by omega))
  subst θ0
  rw [zeroMult] at eh
  have eH : S.Entry (A-h) d h := ⟨rh,f.hk,by
    have nh' := nextMult h mh
    rw [show A-h+d=mult h mh by omega]
    exact S.shortSingle crh (by omega)⟩
  exact S.oeJcount115 t Q ux ud sc eI eH

/-- E86 count_one §4 in an orientation. -/
theorem oeMain115 (t : S.LargeAS l g) {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀)
    {k : Nat} (eA : A=mult x k) (cx : S.Critical x (k+1))
    {r s : Nat} (pr : 0<r) (rk : r<k) (ps : 0<s) (w : i+mult x r=j+mult d s) : False := by
  have f := Q.L4.toStage113.toTriad113
  obtain ⟨ux,ud⟩ := S.oeUses115 f eA pr rk ps w
  rcases Q.L4.toStage113.shape with ⟨y,ay,yd,sg⟩|⟨i',j',mi',mj',ij',bW,_,_⟩
  · rcases S.rowsOuter115 f Q.mh Q.mi Q.mj Q.ih Q.jh Q.ij ay with e|e|e|e|e
    · rw [e] at sg;exact S.oeH115 t Q sg
    · rw [e] at sg;exact S.oeI115 Q ud sg
    · rw [e] at sg;exact S.oeJ115 t Q eA cx pr rk ps w sg
    · rw [e] at sg;exact S.oeX115 t Q sg
    · exact yd e
  · exact S.oeTwo115 t Q ux ud mi' mj' ij' bW

/-- E86 count_one §§4–5: exactly one edge in total is impossible. -/
theorem oneEdge115 (t : S.LargeAS l g) {e₀ : Int} (Q : S.OneEdge115 g a b c x d A i j h e₀) :
    False := by
  have f := Q.L4.toStage113.toTriad113
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  rcases S.orient115 t Q eA cx with ⟨r,s,pr,rk,ps,w⟩|⟨r,s,pr,rk,ps,w⟩
  · exact S.oeMain115 t Q eA cx pr rk ps w
  · exact S.oeMain115 t (S.oeSwap115 Q) eA cx pr rk ps w

end
end P20.NS
