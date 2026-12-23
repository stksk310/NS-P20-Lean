module

public import P20.ThreeInput.Col115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s o : Int}

/-! E87 col_empty_v2: W = (α_a−2) a₁ with the column c₁ empty.  "All J-returns are
two-supported" becomes a six-column count (`emptyTwo2_115`). -/

structure CX115 (g : List Int) (a b c x d A a₁ b₁ c₁ : Int)
    (k r s mb θ L B μ αd mc D u v j w : Nat) : Prop where
  V : S.CW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc
  pD : 0<D
  Ds : D≤s
  wC : S.F-A+a₁+b₁=mult c₁ mc+mult d D
  eC : mult c₁ (mc+1)=a₁+mult x r+mult d (s-D)
  pu : 0<u
  umc : u≤mc
  Dv : D<v
  vα : v≤αd
  ex : A+x=mult c₁ u+mult d v
  eab : A+x=a₁+mult b₁ j+mult d w
  jL : j+L=mb
  j2 : 2≤j
  eB : B=r+θ+1
  ws : w+1=s
  wv : w<v

theorem cxAll115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (sgW : S.Single (S.F-A+d) a₁) :
    ∃ k r s mb θ L B μ αd mc D u v j w,
      S.CX115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc D u v j w := by
  obtain ⟨k,r,s,mb,θ,L,B,μ,αd,mc,V⟩ := S.cwW115 t Q sgW
  obtain ⟨D,pD,Ds,wC,eC⟩ := S.cwHc115 t V
  obtain ⟨u,v,pu,umc,Dv,vα,ex⟩ := S.cwCx115 t V pD wC eC
  obtain ⟨j,w,eab,jL,j2,eB,ws,wv⟩ := S.cwAB115 t V pD wC pu umc Dv vα ex
  exact ⟨k,r,s,mb,θ,L,B,μ,αd,mc,D,u,v,j,w,V,pD,Ds,wC,eC,pu,umc,Dv,vα,ex,eab,jL,j2,eB,ws,wv⟩

/-- The colour of b₁ differs from those of a₁ and c₁. -/
theorem cxDist115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁) :
    A-b₁≠S.F-(A-a₁) ∧ A-b₁≠S.F-(A-c₁) := by
  have f := Q.L4.toStage113.toTriad113
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  have sA : S.Single A x := by rw [eA];exact S.shortSingle cx (by omega)
  have ac := S.rowAtom114 f Q.mc
  have cx' := S.rowOut115 f Q.mc
  refine ⟨fun e => ?_,fun e => ?_⟩
  · have u := (S.shC115 t Q) c₁ ac |>.mpr (by simp)
    rw [show S.F-A+a₁+b₁=A by omega] at u
    exact cx'.1 (sA c₁ ac u)
  · have u := (S.shA115 t Q) d f.hk |>.mpr (by simp)
    rw [show S.F-A+b₁+c₁=A by omega] at u
    exact S.dx115 f (sA d f.hk u)

/-- With a heavy colour (two exclusive columns), a second colour owning an exclusive column,
and an empty column z, there are six columns. -/
theorem emptyTwo2_115 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    {p q e z : Int} (hp2 : 2≤num g (S.exclusive113 p)) (eq : S.exclusive113 q e)
    (n1 : q≠p) (n2 : q≠S.F-p) (hz : S.Atom z) (zx : z≠x)
    (emp : ∀ q i, ¬S.Entry q i z) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have ei := S.triEntry113 f f.ha (.inl rfl)
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ei,by simpa using n⟩
  obtain ⟨c₁',c₂',e1,e2,n12⟩ := S.twoExcl115 hp2 t.nd
  obtain ⟨r₀,mr₀,a1,a2,a3,a4⟩ := S.apart113 t p q
  have hr₀ := (t.complete.2 r₀).mp mr₀
  obtain ⟨y,my,yx,q',k',hq,e3⟩ := S.other113 t vis nc tri hr₀
  have nx' (y' p' : Int) (e : S.exclusive113 p' y') : x≠y' := fun hh =>
    S.notExclusive113 t tri _ (hh ▸ e)
  have colNe (c' z' p' q'' k'' : Int) (ec : S.exclusive113 p' c') (ez : S.Entry q'' k'' z')
      (h1 : q''≠p') (h2 : q''≠S.F-p') : c'≠z' := by
    intro hh
    rw [hh] at ec
    rcases ec.2.2 _ _ ez with e|e
    · exact h1 e
    · exact h2 e
  have empNe (c' p' : Int) (ec : S.exclusive113 p' c') : c'≠z := by
    intro hh
    obtain ⟨q₀,i₀,_,e₀⟩ := ec.2.1
    exact emp q₀ i₀ (hh ▸ e₀)
  have yz : y≠z := fun hh => emp q' k' (hh ▸ e3)
  exact S.sixCols115 t f.hj e1.1 e2.1 eq.1 ((t.atoms y).mp my) hz
    (nx' _ _ e1) (nx' _ _ e2) (nx' _ _ eq) (Ne.symm yx) (Ne.symm zx)
    n12 (S.disCol115 e1 eq n1 n2)
    (colNe _ _ _ _ _ e1 e3 (by rcases hq with h|h <;> omega) (by rcases hq with h|h <;> omega))
    (empNe _ _ e1)
    (S.disCol115 e2 eq n1 n2)
    (colNe _ _ _ _ _ e2 e3 (by rcases hq with h|h <;> omega) (by rcases hq with h|h <;> omega))
    (empNe _ _ e2)
    (colNe _ _ _ _ _ eq e3 (by rcases hq with h|h <;> omega) (by rcases hq with h|h <;> omega))
    (empNe _ _ eq) yz

/-- With c₁'s column empty, no J-return is heavy. -/
theorem ceNoHeavy115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (emp : ∀ q i, ¬S.Entry q i c₁) {i r' j' : Int} (mi : Row115 a₁ b₁ c₁ i)
    (h1 : r'=A-i ∨ r'=S.F-(A-i)) (aj : S.Atom j') (d1 : ¬(r'=A-i ∧ j'=i))
    (c1 : 3≤S.occ g (r'+j')) : False := by
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have nc := S.crossFree113 t
  have mi' : Row115 a b c i := by rcases mi with e|e|e <;> rw [e] <;> first
    | exact Q.ma | exact Q.mb | exact Q.mc
  have ai := S.rowAtom114 f mi'
  have hp2 := S.heavyExcl115 t (S.visibleAll113 t) nc f.hj (S.triEntry113 f ai mi')
    (by rw [show A-i+i=A by omega];exact n) h1 ((t.atoms j').mpr aj) d1 c1
  obtain ⟨dAB,dBC⟩ := S.cxDist115 t Q
  have ac := S.rowAtom114 f Q.mc
  have cx' := S.rowOut115 f Q.mc
  have ab' := Q.ab
  have bc' := Q.bc
  rcases mi with e|e|e
  · obtain ⟨y,ey,_⟩ := S.rowExcl115 t nc f n Q.mb
    exact S.emptyTwo2_115 t f n hp2 ey (by rw [e];exact fun h => ab' (by omega))
      (by rw [e];exact dAB) ac cx'.1 emp
  · obtain ⟨y,ey,_⟩ := S.rowExcl115 t nc f n Q.ma
    exact S.emptyTwo2_115 t f n hp2 ey (by rw [e];exact fun h => ab' (by omega))
      (by rw [e];exact fun h => dAB (by omega)) ac cx'.1 emp
  · obtain ⟨y,ey,_⟩ := S.rowExcl115 t nc f n Q.mb
    exact S.emptyTwo2_115 t f n hp2 ey (by rw [e];exact fun h => bc' (by omega))
      (by rw [e];exact dBC) ac cx'.1 emp

/-- First consequences: w = 0, j = α_b−1, H-b = A, and the column d is exclusive to b₁. -/
theorem ceFirst115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int}
    {k r s mb θ L B μ αd mc D u v j w : Nat}
    (X : S.CX115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc D u v j w)
    (emp : ∀ q i, ¬S.Entry q i c₁) :
    w=0 ∧ j=mb ∧ A-c₁=S.F-(A-a₁) ∧ S.exclusive113 (A-b₁) d := by
  have V := X.V
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have n := Q.L4.toStage113.count
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ax := S.rowOut115 f Q.ma
  have bx := S.rowOut115 f Q.mb
  have ra := (f.rows a₁ aa).mpr Q.ma
  have eab := X.eab
  have jL := X.jL
  have j2 := X.j2
  have w0 : w=0 := by
    apply Classical.byContradiction
    intro z
    have pb := predMult b₁ (show 0<j by omega)
    have pd := predMult d (show 0<w by omega)
    have ua : S.Uses (A-b₁+x) a₁ := S.via (S.add (S.mult_mem ab.1 (j-1)) (S.mult_mem f.hk.1 w))
      (by omega)
    have ub : S.Uses (A-b₁+x) b₁ := S.via (S.add (S.add aa.1 (S.mult_mem ab.1 (j-1-1)))
      (S.mult_mem f.hk.1 w)) (by have := predMult b₁ (show 0<j-1 by omega);omega)
    have ud : S.Uses (A-b₁+x) d := S.via (S.add (S.add aa.1 (S.mult_mem ab.1 (j-1)))
      (S.mult_mem f.hk.1 (w-1))) (by omega)
    exact S.ceNoHeavy115 t Q emp (i:=b₁) (.inr (.inl rfl)) (.inl rfl) f.hj
      (fun h => bx.1 h.2.symm) (S.occThree113 t aa ab f.hk ua ub ud Q.ab bx.2 ax.2)
  subst w0
  rw [zeroMult] at eab
  have sg := S.shortSingle V.crb (show j<mb+1 by omega)
  have eE : S.Entry (A-a₁) x b₁ := ⟨ra,f.hj,by rw [show A-a₁+x=mult b₁ j by omega];exact sg⟩
  have ev := S.colValue114 ab V.crb eE
  have jm : j=mb := by
    apply Classical.byContradiction
    intro ne
    have sp := mult_split b₁ j (mb-j)
    rw [show j+(mb-j)=mb by omega] at sp
    have := S.multPos115 ab (show 0<mb-j by omega)
    omega
  subst jm
  have L0 : L=0 := by omega
  have sc : A-c₁=S.F-(A-a₁) := by
    rcases S.shB115 t Q with e|bB
    · exact e
    · have wB := V.wB
      rw [L0,zeroMult] at wB
      have u := (bB b₁ ab).mpr (by simp)
      rw [show S.F-A+a₁+c₁=mult x B by omega] at u
      exact (bx.1 (S.shortSingle V.cx (show B<k+1 by have := V.Bk;omega) b₁ ab u)).elim
  obtain ⟨dAB,_⟩ := S.cxDist115 t Q
  obtain ⟨y,ey,yx⟩ := S.rowExcl115 t (S.crossFree113 t) f n Q.mb
  have ay := ey.1
  rcases S.rowsOuter115 f Q.mb Q.ma Q.mc Q.ab (Ne.symm Q.bc) Q.ac ay with e|e|e|e|e
  · rw [e] at ey
    rcases ey.2.2 _ _ eE with h|h
    · exact (Q.ab (by omega)).elim
    · exact (dAB (by omega)).elim
  · rw [e] at ey
    rcases ey.2.2 _ _ V.eQ with h|h
    · exact (dAB (by omega)).elim
    · exact (Q.ab (by omega)).elim
  · rw [e] at ey
    obtain ⟨q₀,i₀,_,e₀⟩ := ey.2.1
    exact (emp q₀ i₀ e₀).elim
  · exact (yx e).elim
  · rw [e] at ey
    exact ⟨rfl,rfl,sc,ey⟩

set_option maxHeartbeats 2000000 in
/-- E87 col_empty_v2 §3: the reflections around p_c+a force 2d = D_a + (k-T-r) x. -/
theorem ceFin115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int}
    {k r s mb θ L B μ αd mc D u v j w : Nat}
    (X : S.CX115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc D u v j w)
    (emp : ∀ q i, ¬S.Entry q i c₁) : False := by
  obtain ⟨w0,jm,sc,exD⟩ := S.ceFirst115 t X emp
  have V := X.V
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ax := S.rowOut115 f Q.ma
  have bx := S.rowOut115 f Q.mb
  have cx' := S.rowOut115 f Q.mc
  have ra := (f.rows a₁ aa).mpr Q.ma
  have rc := (f.rows c₁ ac).mpr Q.mc
  obtain ⟨dAB,dBC⟩ := S.cxDist115 t Q
  have eA := V.eA
  have eW := V.eW
  have wA := V.wA
  have eb := V.eb
  have θk := V.θk
  have rk := V.rk
  have ex := X.ex
  have eab := X.eab
  have Dv := X.Dv
  have vα := X.vα
  subst w0
  rw [zeroMult,jm] at eab
  have s1 : s=1 := by have := X.ws;omega
  have D1 : D=1 := by have := X.Ds;have := X.pD;omega
  subst s1
  subst D1
  have d1 : mult d 1=d := by rw [nextMult,zeroMult];omega
  have refl {p i j : Int} (u1 : S.Uses (p+i) j) (u2 : S.Uses (S.F-p+j) i) : False :=
    S.gap (S.via (S.add u1 u2) (by omega))
  -- (f) p_c + a does not use d
  have noD : ¬S.Uses (A-c₁+a₁) d := fun u2 => by
    have pa := predMult a₁ V.pμ
    have u1 : S.Uses (S.F-(A-c₁)+d) a₁ := S.via (S.add (S.mult_mem aa.1 (μ-1)) ac.1) (by omega)
    exact refl u1 (by rw [show S.F-(S.F-(A-c₁))+a₁=A-c₁+a₁ by omega];exact u2)
  -- (g) u ≥ 2
  have u2 : 2≤u := by
    apply Classical.byContradiction
    intro z
    have u1 : u=1 := by have := X.pu;omega
    rw [u1] at ex
    have c1 : mult c₁ 1=c₁ := by rw [nextMult,zeroMult];omega
    have pv := predMult d (show 0<v by omega)
    have pv2 := predMult d (show 0<v-1 by omega)
    have spx := mult_split x r (k-r)
    rw [show r+(k-r)=k by omega] at spx
    have pk := predMult x (show 0<k-r by omega)
    exact noD (S.via (S.add (S.add (S.mult_mem f.hk.1 (v-1-1)) ab.1)
      (S.mult_mem f.hj.1 (k-r-1))) (by omega))
  -- (h) p_a + c does not use x
  have noX : ¬S.Uses (A-a₁+c₁) x := fun u3 => by
    have pc := predMult c₁ (show 0<u by omega)
    have pc2 := predMult c₁ (show 0<u-1 by omega)
    have u1 : S.Uses (A-c₁+x) c₁ := S.via (S.add (S.mult_mem ac.1 (u-1-1))
      (S.mult_mem f.hk.1 v)) (by omega)
    exact refl u1 (by rw [show S.F-(A-c₁)+c₁=A-a₁+c₁ by omega];exact u3)
  -- (i) p_a + c does not use b
  have noB : ¬S.Uses (A-a₁+c₁) b₁ := fun u3 => by
    have u1 : S.Uses (S.F-(A-a₁)+b₁) c₁ := S.via ((S.shC115 t Q c₁ ac).mpr (by simp)) (by omega)
    exact refl u1 (by rw [show S.F-(S.F-(A-a₁))+c₁=A-a₁+c₁ by omega];exact u3)
  -- (k) p_a + c uses a
  have uA : S.Uses (A-a₁+c₁) a₁ := by
    apply Classical.byContradiction
    intro no
    have sg : S.Single (A-a₁+c₁) d := by
      intro z az uz
      rcases S.rowsOuter115 f Q.ma Q.mb Q.mc (Ne.symm Q.ab) (Ne.symm Q.ac) Q.bc az
        with e|e|e|e|e
      · rw [e] at uz;exact (no uz).elim
      · rw [e] at uz;exact (noB uz).elim
      · rw [e] at uz;exact (S.noLoop ra.1 c₁ uz).elim
      · rw [e] at uz;exact (noX uz).elim
      · exact e
    rcases exD.2.2 _ _ ⟨ra,ac,sg⟩ with h|h
    · exact Q.ab (by omega)
    · exact dAB (by omega)
  -- (l) p_c + a does not use c
  have noC : ¬S.Uses (A-c₁+a₁) c₁ := fun u3 => by
    have u1 : S.Uses (S.F-(A-c₁)+c₁) a₁ := by
      rw [show S.F-(A-c₁)+c₁=A-a₁+c₁ by omega];exact uA
    exact refl u1 (by rw [show S.F-(S.F-(A-c₁))+a₁=A-c₁+a₁ by omega];exact u3)
  -- (m),(n) p_c + a = N b + T x
  have onlyBX : ∀ z, S.Atom z → S.Uses (A-c₁+a₁) z → z=b₁ ∨ z=x := by
    intro z az uz
    rcases S.rowsOuter115 f Q.ma Q.mb Q.mc (Ne.symm Q.ab) (Ne.symm Q.ac) Q.bc az
      with e|e|e|e|e
    · rw [e] at uz;exact (S.noLoop rc.1 a₁ uz).elim
    · exact .inl e
    · rw [e] at uz;exact (noC uz).elim
    · exact .inr e
    · rw [e] at uz;exact (noD uz).elim
  obtain ⟨N,T,wN⟩ := S.twoWord113 (i:=b₁) (y:=x) (rc.1.2 a₁ aa.1 aa.2.1) onlyBX
  have sp := mult_split x θ (k-θ)
  rw [show θ+(k-θ)=k by omega] at sp
  have cb : mult b₁ (mb+1)=mult x (k-θ)+d := by omega
  have nk := nextMult x k
  have pT : 0<T := by
    apply Classical.byContradiction
    intro z
    have z0 : T=0 := by omega
    rw [z0,zeroMult] at wN
    by_cases le : N≤mb
    · have sg := S.shortSingle V.crb (show N<mb+1 by omega)
      have ev := S.colValue114 ab V.crb ⟨rc,aa,by rw [show A-c₁+a₁=mult b₁ N by omega];exact sg⟩
      have a2 : mult a₁ 2=a₁+a₁ := by rw [nextMult,nextMult,zeroMult];omega
      have sa := S.shortSingle V.cra (show 2<μ+1+1 by have := V.pμ;omega)
      exact Q.ac (sa c₁ ac (S.via f.hj.1 (by omega))).symm
    · have spb := mult_split b₁ (mb+1) (N-(mb+1))
      rw [show mb+1+(N-(mb+1))=N by omega] at spb
      exact noD (S.via (S.add (S.mult_mem ab.1 (N-(mb+1))) (S.mult_mem f.hj.1 (k-θ)))
        (by omega))
  have pN : 0<N := by
    apply Classical.byContradiction
    intro z
    have z0 : N=0 := by omega
    rw [z0,zeroMult] at wN
    by_cases le : T≤k
    · have sg := S.shortSingle V.cx (show T<k+1 by omega)
      have ev := S.colValue114 f.hj V.cx ⟨rc,aa,by rw [show A-c₁+a₁=mult x T by omega];exact sg⟩
      exact Q.ac (by omega)
    · have spx := mult_split x (k+1) (T-(k+1))
      rw [show k+1+(T-(k+1))=T by omega] at spx
      exact S.noLoop rc.1 a₁ (S.via (S.add (S.mult_mem f.hj.1 (T-(k+1)))
        (S.mult_mem ab.1 mb)) (by omega))
  -- (o) N = 1
  have N1 : N=1 := by
    apply Classical.byContradiction
    intro ne
    have pb := predMult b₁ pN
    have pb2 := predMult b₁ (show 0<N-1 by omega)
    have pt := predMult x pT
    have ub : S.Uses (A-b₁+a₁) b₁ := S.via (S.add (S.add (S.mult_mem ab.1 (N-1-1)) ac.1)
      (S.mult_mem f.hj.1 T)) (by omega)
    have uc : S.Uses (A-b₁+a₁) c₁ := S.via (S.add (S.mult_mem ab.1 (N-1))
      (S.mult_mem f.hj.1 T)) (by omega)
    have ux : S.Uses (A-b₁+a₁) x := S.via (S.add (S.add (S.mult_mem ab.1 (N-1)) ac.1)
      (S.mult_mem f.hj.1 (T-1))) (by omega)
    exact S.ceNoHeavy115 t Q emp (i:=b₁) (.inr (.inl rfl)) (.inl rfl) aa
      (fun h => Q.ab h.2) (S.occThree113 t ab ac f.hj ub uc ux Q.bc cx'.1 bx.1)
  subst N1
  have b1 : mult b₁ 1=b₁ := by rw [nextMult,zeroMult];omega
  -- (p) 2d = D_a + (k-T-r) x
  have nμ := nextMult a₁ μ
  have d2 : mult d 2=d+d := by rw [nextMult,d1]
  have α2 : 2≤αd := by omega
  by_cases le : T+r≤k
  · have spx := mult_split x (T+r) (k-(T+r))
    rw [show T+r+(k-(T+r))=k by omega] at spx
    have spx2 := mult_split x T r
    have sg := S.shortSingle V.crd (show 2<αd+1 by omega)
    exact (S.rowOut115 f Q.ma).2 (sg a₁ aa (S.via (S.add (S.mult_mem aa.1 μ)
      (S.mult_mem f.hj.1 (k-(T+r)))) (by omega)))
  · have spx := mult_split x k (T+r-k)
    rw [show k+(T+r-k)=T+r by omega] at spx
    have spx2 := mult_split x T r
    have sg := S.shortSingle V.cra (show μ+1<μ+1+1 by omega)
    exact (S.rowOut115 f Q.ma).2 (sg d f.hk (S.via (S.add f.hk.1
      (S.mult_mem f.hj.1 (T+r-k))) (by omega))).symm

end
end P20.NS
