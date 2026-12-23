module

public import P20.ThreeInput.Final115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s o : Int}

/-! E86 count_xclose: W = μ x is impossible.  The final step replaces the gcd argument of
the paper (S ∩ gZ = ⟨x,c⟩) by a direct comparison: with b+c = x+2d and C_d = μx+2c,
either 2b sits below a short multiple of x, or α_b = 2. -/

structure XC115 (g : List Int) (a b c x d A a₁ b₁ c₁ : Int) (k μ : Nat) : Prop where
  Q : S.Shape115 g a b c x d A a₁ b₁ c₁
  eA : A=mult x k
  cx : S.Critical x (k+1)
  pμ : 0<μ
  μk : μ<k
  eW : S.F-A+d=mult x μ

theorem xcNoD115 {a₁ b₁ c₁ : Int} {k μ : Nat} (X : S.XC115 g a b c x d A a₁ b₁ c₁ k μ)
    {t₁ : Int} (mt : Row115 a b c t₁) : ¬S.Uses (A-t₁+x) d := by
  have f := X.Q.L4.toStage113.toTriad113
  have at1 := S.rowAtom114 f mt
  have pm := predMult x X.pμ
  have eW := X.eW
  exact fun u => S.gap (S.via (S.add u (S.add (S.mult_mem f.hj.1 (μ-1)) at1.1)) (by omega))

/-- p_c+x = D_c, so C_c = C_x, and α_c ≥ 3. -/
theorem xcC115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k μ : Nat}
    (X : S.XC115 g a b c x d A a₁ b₁ c₁ k μ) :
    ∃ nc : Nat, 0<nc ∧ S.Critical c₁ (nc+1+1) ∧ A-c₁+x=mult c₁ (nc+1) := by
  have Q := X.Q
  have f := Q.L4.toStage113.toTriad113
  have ac := S.rowAtom114 f Q.mc
  have rc := (f.rows c₁ ac).mpr Q.mc
  have sg : S.Single (A-c₁+x) c₁ := by
    intro w aw uw
    rcases S.rowsOuter115 f Q.mc Q.ma Q.mb Q.ac Q.bc Q.ab aw with e|e|e|e|e
    · exact e
    · rw [e] at uw;exact (Q.xac (show S.mem (A+x-a₁-c₁) from S.via uw (by omega))).elim
    · rw [e] at uw;exact (Q.xbc (show S.mem (A+x-b₁-c₁) from S.via uw (by omega))).elim
    · rw [e] at uw;exact (S.noLoop rc.1 x uw).elim
    · rw [e] at uw;exact (S.xcNoD115 X Q.mc uw).elim
  obtain ⟨nc,cr,e⟩ := S.colWord115 ac rc f.hj sg
  refine ⟨nc,?_,cr,e⟩
  apply Classical.byContradiction
  intro z
  have z0 : nc=0 := by omega
  subst z0
  rw [nextMult,zeroMult] at e
  exact t.no c₁ x ac f.hj (by rw [show c₁-x=A-c₁ by omega];exact rc)

structure XW115 (g : List Int) (a b c x d A a₁ b₁ c₁ : Int) (k μ r s M D nc αd θ mb : Nat) :
    Prop where
  X : S.XC115 g a b c x d A a₁ b₁ c₁ k μ
  pr : 0<r
  rk : r<k
  ps : 0<s
  wA : S.F-A+b₁+c₁=mult x r+mult d s
  pD : 0<D
  wC : S.F-A+a₁+b₁=mult c₁ M+mult d D
  pnc : 0<nc
  crc : S.Critical c₁ (nc+1+1)
  ec : A-c₁+x=mult c₁ (nc+1)
  crd : S.Critical d (αd+1)
  θk : θ<k
  crb : S.Critical b₁ (mb+1)
  eb : A+d=mult b₁ (mb+1)+mult x θ

theorem xcW115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k μ : Nat}
    (X : S.XC115 g a b c x d A a₁ b₁ c₁ k μ) :
    ∃ r s M D nc αd θ mb, S.XW115 g a b c x d A a₁ b₁ c₁ k μ r s M D nc αd θ mb := by
  have Q := X.Q
  have f := Q.L4.toStage113.toTriad113
  have ac := S.rowAtom114 f Q.mc
  obtain ⟨r,s,pr,rk,ps,wA⟩ := S.yWord115 f X.eA X.cx Q.ma (S.shA115 t Q)
  obtain ⟨M,D,_,_,pD,_,wC,_,_⟩ := S.pickBoth ac f.hk (S.shC115 t Q)
  obtain ⟨nc,pnc,crc,ec⟩ := S.xcC115 t X
  obtain ⟨n0,crd0⟩ := S.criticalExists f.hk f.hj (S.dx115 f).symm
  have n2 := S.critTwo115 f.hk crd0
  obtain ⟨αd,rfl⟩ : ∃ a', n0=a'+1 := ⟨n0-1,by omega⟩
  obtain ⟨mb,θ,θk,crb,eb⟩ := S.dIso115 f X.eA X.cx Q.mb (S.shIsoB115 Q)
  exact ⟨r,s,M,D,nc,αd,θ,mb,X,pr,rk,ps,wA,pD,wC,pnc,crc,ec,crd0,θk,crb,eb⟩

set_option maxHeartbeats 1000000 in
/-- E86 count_xclose §1: M ≤ α_c, D < α_d, s < D and μ < r. -/
theorem xcIneq115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k μ r s M D nc αd θ mb : Nat}
    (V : S.XW115 g a b c x d A a₁ b₁ c₁ k μ r s M D nc αd θ mb) :
    M≤nc+1 ∧ D<αd+1 ∧ s<D ∧ μ<r := by
  have X := V.X
  have Q := X.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ax := S.rowOut115 f Q.ma
  have bx := S.rowOut115 f Q.mb
  have cx' := S.rowOut115 f Q.mc
  have bC := S.shC115 t Q
  have eA := X.eA
  have eW := X.eW
  have rk := V.rk
  have wA := V.wA
  have wC := V.wC
  have ec := V.ec
  have nc2 := nextMult c₁ (nc+1)
  have nk := nextMult x k
  have h1 : M≤nc+1 := by
    apply Classical.byContradiction
    intro lt
    have sp := mult_split c₁ (nc+1+1) (M-(nc+1+1))
    rw [show nc+1+1+(M-(nc+1+1))=M by omega] at sp
    have u : S.Uses (S.F-A+a₁+b₁) x := S.via (S.add (S.add (S.mult_mem ac.1 (M-(nc+1+1)))
      (S.mult_mem f.hk.1 D)) (S.mult_mem f.hj.1 k)) (by omega)
    have := (bC x f.hj).mp u
    simp at this
    rcases this with e|e
    · exact cx'.1 e.symm
    · exact S.dx115 f e.symm
  have h2 : D<αd+1 := by
    apply Classical.byContradiction
    intro le
    have sp := mult_split d (αd+1) (D-(αd+1))
    rw [show αd+1+(D-(αd+1))=D by omega] at sp
    have only : ∀ w, S.Atom w → S.Uses (mult d (αd+1)) w → w=d ∨ w=c₁ := by
      intro w aw uw
      have u2 : S.Uses (S.F-A+a₁+b₁) w := S.usesOf115
        (show S.F-A+a₁+b₁=(mult c₁ M+mult d (D-(αd+1)))+mult d (αd+1) by omega)
        (S.add (S.mult_mem ac.1 M) (S.mult_mem f.hk.1 _)) uw
      have := (bC w aw).mp u2
      simp at this
      rcases this with e|e
      · exact .inr e
      · exact .inl e
    obtain ⟨r',crc',eq'⟩ := S.twoCrit114 f.hk ac cx'.2.symm V.crd only
    have rr : r'=nc+1 := by have := S.criticalUnique crc' V.crc;omega
    subst rr
    have ux : S.Uses (mult d (αd+1)) x := S.via (S.mult_mem f.hj.1 k) (by omega)
    rcases only x f.hj ux with e|e
    · exact S.dx115 f e.symm
    · exact cx'.1 e.symm
  have h3 : s<D := by
    apply Classical.byContradiction
    intro le
    have sp := mult_split d D (s-D)
    rw [show D+(s-D)=s by omega] at sp
    have nM := nextMult c₁ M
    have u : S.Uses (mult c₁ (M+1)) a₁ :=
      S.via (S.add (S.mult_mem f.hj.1 r) (S.mult_mem f.hk.1 (s-D))) (by omega)
    have le2 := S.critLe115 V.crc aa Q.ac u
    have eM : M=nc+1 := by omega
    subst eM
    have sp2 := mult_split x (k+1-r) r
    rw [show k+1-r+r=k+1 by omega] at sp2
    have u2 : S.Uses (mult x (k+1-r)) a₁ := S.via (S.mult_mem f.hk.1 (s-D)) (by omega)
    have := S.critLe115 X.cx aa ax.1 u2
    have := V.pr
    omega
  refine ⟨h1,h2,h3,?_⟩
  apply Classical.byContradiction
  intro le
  have sp := mult_split x r (μ-r)
  rw [show r+(μ-r)=μ by omega] at sp
  have ns := nextMult d s
  have u : S.Uses (mult d (s+1)) b₁ := S.via (S.add (S.mult_mem f.hj.1 (μ-r)) ac.1) (by omega)
  have := S.critLe115 V.crd ab bx.2 u
  omega

/-- E86 count_xclose §1: the rows a₁,c₁ are complementary. -/
theorem xcSc115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k μ r s M D nc αd θ mb : Nat}
    (V : S.XW115 g a b c x d A a₁ b₁ c₁ k μ r s M D nc αd θ mb) : A-c₁=S.F-(A-a₁) := by
  have X := V.X
  have Q := X.Q
  have f := Q.L4.toStage113.toTriad113
  have ab := S.rowAtom114 f Q.mb
  have bx := S.rowOut115 f Q.mb
  obtain ⟨_,_,_,μr⟩ := S.xcIneq115 t V
  rcases S.shB115 t Q with sc|bB
  · exact sc
  obtain ⟨L,B,pL,pB,Bk,wB⟩ := S.wordB115 Q X.eA X.cx bB
  obtain ⟨_,ge⟩ := S.fin1_115 t Q X.eA X.cx V.θk V.crb V.eb wB V.wA V.ps
  have eA := X.eA
  have eW := X.eW
  have spl := mult_split x (k+μ-B) B
  rw [show k+μ-B+B=k+μ by omega] at spl
  have spk := mult_split x k μ
  have pl := predMult b₁ pL
  have u : S.Uses (mult x (k+μ-B)) b₁ :=
    S.via (S.add Q.ed (S.mult_mem ab.1 (L-1))) (by omega)
  have := S.critLe115 X.cx ab bx.1 u
  omega

set_option maxHeartbeats 2000000 in
/-- E86 count_xclose §2 first half: C_x = a₁ + (n+1) b₁, C_b = (r+1)x + d, s = 1, α_b ≥ 3. -/
theorem xcA115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k μ r s M D nc αd θ mb : Nat}
    (V : S.XW115 g a b c x d A a₁ b₁ c₁ k μ r s M D nc αd θ mb) :
    ∃ n : Nat, 0<n ∧ A+x=a₁+mult b₁ (n+1) ∧ mult b₁ (n+1+1)=mult x (r+1)+d ∧ s=1 ∧
      r+θ+1≤k := by
  have X := V.X
  have Q := X.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ra := (f.rows a₁ aa).mpr Q.ma
  have ax := S.rowOut115 f Q.ma
  have bx := S.rowOut115 f Q.mb
  have sc := S.xcSc115 t V
  obtain ⟨_,_,h3,_⟩ := S.xcIneq115 t V
  have eA := X.eA
  have wA := V.wA
  have wC := V.wC
  have eb := V.eb
  have pr := V.pr
  have rk := V.rk
  have θk := V.θk
  have ps := V.ps
  obtain ⟨_,ge⟩ := S.fin1_115 t Q eA X.cx θk V.crb eb (L:=0) (B:=k)
    (by rw [zeroMult];omega) wA V.ps
  have onlyAB : ∀ w, S.Atom w → S.Uses (A+x-a₁-b₁) w → w=a₁ ∨ w=b₁ := by
    intro w aw uw
    have u2 : S.Uses (A-a₁+x) w := S.usesOf115 (show A-a₁+x=b₁+(A+x-a₁-b₁) by omega) ab.1 uw
    rcases S.rowsOuter115 f Q.ma Q.mb Q.mc (Ne.symm Q.ab) (Ne.symm Q.ac) Q.bc aw
      with e|e|e|e|e
    · exact .inl e
    · exact .inr e
    · rw [e] at u2;exact (Q.xac (show S.mem (A+x-a₁-c₁) from S.via u2 (by omega))).elim
    · rw [e] at u2;exact (S.noLoop ra.1 x u2).elim
    · rw [e] at u2;exact (S.xcNoD115 X Q.ma u2).elim
  obtain ⟨m,n,wx⟩ := S.twoWord113 (i:=a₁) (y:=b₁) Q.ex onlyAB
  have m0 : m=0 := by
    apply Classical.byContradiction
    intro mp
    have pa := predMult a₁ (show 0<m by omega)
    have spx := mult_split x r (k-1-r)
    rw [show r+(k-1-r)=k-1 by omega] at spx
    have pk := predMult x (show 0<k by omega)
    have spd := mult_split d s (D-s)
    rw [show s+(D-s)=D by omega] at spd
    have nb0 := nextMult b₁ n
    exact S.gap (S.via (S.add (S.add (S.add (S.add (S.mult_mem aa.1 (m-1))
      (S.mult_mem ab.1 (n+1))) (S.mult_mem f.hj.1 (k-1-r))) (S.mult_mem ac.1 M))
      (S.mult_mem f.hk.1 (D-s))) (by omega))
  subst m0
  rw [zeroMult] at wx
  have nb1 := nextMult b₁ n
  have nb2 := nextMult b₁ (n+1)
  have nr := nextMult x r
  have eB : mult b₁ (n+1+1)=mult x (r+1)+mult d s := by omega
  clear onlyAB wC
  have geB := S.critLe115 V.crb f.hj bx.1.symm
    (show S.Uses (mult b₁ (n+1+1)) x from S.via (S.add (S.mult_mem f.hj.1 r)
      (S.mult_mem f.hk.1 s)) (by omega))
  have ltB : n<mb := by
    apply Classical.byContradiction
    intro le
    have spθ := mult_split x (k-θ) θ
    rw [show k-θ+θ=k by omega] at spθ
    have dm := S.diffMult ab.1 (show mb+1≤n+1 by omega)
    have nθ := nextMult x θ
    have u : S.Uses (mult x (θ+1)) a₁ := S.via (S.add f.hk.1 dm) (by omega)
    have := S.critLe115 X.cx aa ax.1 u
    omega
  have emb : mb=n+1 := by omega
  subst emb
  have s1 : s=1 := by
    apply Classical.byContradiction
    intro ne
    have spk := mult_split x (r+1+θ) (k-r-1-θ)
    rw [show r+1+θ+(k-r-1-θ)=k by omega] at spk
    have spr := mult_split x (r+1) θ
    have pd := predMult d (show 0<s by omega)
    have pd2 := predMult d (show 0<s-1 by omega)
    have sg := S.shortSingle X.cx (show k-r-1-θ<k+1 by omega)
    have u : S.Uses (mult x (k-r-1-θ)) d := S.via (S.mult_mem f.hk.1 (s-1-1)) (by omega)
    exact S.dx115 f (sg d f.hk u)
  subst s1
  have d1 : mult d 1=d := by rw [nextMult,zeroMult];omega
  have n1 : 0<n := by
    apply Classical.byContradiction
    intro z
    have z0 : n=0 := by omega
    subst z0
    have b1 : mult b₁ (0+1)=b₁ := by rw [nextMult,zeroMult];omega
    exact t.no b₁ x ab f.hj (by rw [show b₁-x=A-a₁ by omega];exact ra)
  exact ⟨n,n1,by omega,by omega,rfl,ge⟩

set_option maxHeartbeats 2000000 in
/-- E86 count_xclose §2 second half: M = α_c − 1, D = 2, r = μ+1. -/
theorem xcB115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k μ r M D nc αd θ mb : Nat}
    (V : S.XW115 g a b c x d A a₁ b₁ c₁ k μ r 1 M D nc αd θ mb) :
    M=nc ∧ D=2 ∧ r=μ+1 := by
  have X := V.X
  have Q := X.Q
  have f := Q.L4.toStage113.toTriad113
  have ac := S.rowAtom114 f Q.mc
  have cx' := S.rowOut115 f Q.mc
  have sc := S.xcSc115 t V
  obtain ⟨h1,h2,h3,μr⟩ := S.xcIneq115 t V
  have eA := X.eA
  have eW := X.eW
  have wA := V.wA
  have wC := V.wC
  have ec := V.ec
  have rk := V.rk
  have μk := X.μk
  have d1 : mult d 1=d := by rw [nextMult,zeroMult];omega
  have nc1 := nextMult c₁ (nc+1)
  have nk := nextMult x k
  have nM2 := nextMult c₁ (M+1)
  have nM1 := nextMult c₁ M
  have key : mult x (k+1)+mult x (r-μ-1)=mult c₁ (M+1+1)+mult d (D-2) := by
    have spμ := mult_split x μ (k-μ)
    rw [show μ+(k-μ)=k by omega] at spμ
    have spr := mult_split x (k+1) (r-μ-1)
    rw [show k+1+(r-μ-1)=k-μ+r by omega] at spr
    have spr2 := mult_split x (k-μ) r
    have spD := mult_split d 2 (D-2)
    rw [show 2+(D-2)=D by omega] at spD
    have d2 : mult d 2=d+d := by rw [nextMult,d1]
    omega
  clear wA wC eW
  by_cases cM : nc≤M
  · have spM := mult_split c₁ (nc+1+1) (M-nc)
    rw [show nc+1+1+(M-nc)=M+1+1 by omega] at spM
    have key2 : mult x (r-μ-1)=mult c₁ (M-nc)+mult d (D-2) := by omega
    clear key spM
    have sg := S.shortSingle X.cx (show r-μ-1<k+1 by omega)
    have e1 : M-nc=0 := by
      apply Classical.byContradiction
      intro z
      have pc := predMult c₁ (show 0<M-nc by omega)
      have u : S.Uses (mult x (r-μ-1)) c₁ :=
        S.via (S.add (S.mult_mem ac.1 (M-nc-1)) (S.mult_mem f.hk.1 (D-2))) (by omega)
      exact cx'.1 (sg c₁ ac u)
    have e2 : D-2=0 := by
      apply Classical.byContradiction
      intro z
      have pd := predMult d (show 0<D-2 by omega)
      have u : S.Uses (mult x (r-μ-1)) d :=
        S.via (S.add (S.mult_mem ac.1 (M-nc)) (S.mult_mem f.hk.1 (D-2-1))) (by omega)
      exact S.dx115 f (sg d f.hk u)
    rw [e1,e2,zeroMult,zeroMult] at key2
    have e3 : r-μ-1=0 := by
      apply Classical.byContradiction
      intro z
      have := S.multPos115 f.hj (show 0<r-μ-1 by omega)
      omega
    exact ⟨by omega,by omega,by omega⟩
  · have spM := mult_split c₁ (M+1+1) (nc-M)
    rw [show M+1+1+(nc-M)=nc+1+1 by omega] at spM
    have sg := S.shortSingle V.crd (show D-2<αd+1 by omega)
    have pc := predMult c₁ (show 0<nc-M by omega)
    have u : S.Uses (mult d (D-2)) c₁ :=
      S.via (S.add (S.mult_mem f.hj.1 (r-μ-1)) (S.mult_mem ac.1 (nc-M-1))) (by omega)
    exact (cx'.2 (sg c₁ ac u)).elim

set_option maxHeartbeats 2000000 in
/-- E86 count_xclose §3, shortened: p_a+c = D_d gives C_d = μx + 2c, and with b+c = x+2d
the d-multiples collide with C_b. -/
theorem xcFin115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k μ nc αd θ mb : Nat}
    (V : S.XW115 g a b c x d A a₁ b₁ c₁ k μ (μ+1) 1 nc 2 nc αd θ mb) {n : Nat} (n1 : 0<n)
    (wx : A+x=a₁+mult b₁ (n+1)) (eB : mult b₁ (n+1+1)=mult x (μ+1+1)+d)
    (ge : μ+1+θ+1≤k) : False := by
  have X := V.X
  have Q := X.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ra := (f.rows a₁ aa).mpr Q.ma
  have bx := S.rowOut115 f Q.mb
  have sc := S.xcSc115 t V
  have eA := X.eA
  have eW := X.eW
  have wA := V.wA
  have wC := V.wC
  have ec := V.ec
  have pnc := V.pnc
  have μk := X.μk
  have d1 : mult d 1=d := by rw [nextMult,zeroMult];omega
  have d2 : mult d 2=d+d := by rw [nextMult,d1]
  have nc1 := nextMult c₁ (nc+1)
  have ncm := nextMult c₁ nc
  have nk := nextMult x k
  have e3 : a₁+c₁=mult x (k-μ)+d := by
    have spμ := mult_split x μ (k-μ)
    rw [show μ+(k-μ)=k by omega] at spμ
    omega
  have e4 : b₁+c₁=x+d+d := by omega
  have sg : S.Single (A-a₁+c₁) d := by
    intro w aw uw
    have refl (u2 : S.Uses (A-c₁+w) c₁) : False :=
      S.gap (S.via (S.add uw u2) (by omega))
    rcases S.rowsOuter115 f Q.ma Q.mb Q.mc (Ne.symm Q.ab) (Ne.symm Q.ac) Q.bc aw
      with e|e|e|e|e
    · rw [e] at refl
      have spc := mult_split c₁ (nc-1) 3
      rw [show nc-1+3=nc+1+1 by omega] at spc
      have c3 : mult c₁ 3=c₁+c₁+c₁ := by
        rw [nextMult,nextMult,nextMult,zeroMult];omega
      have spk := mult_split x (k+1) (k-μ-1)
      rw [show k+1+(k-μ-1)=k+(k-μ) by omega] at spk
      have spk2 := mult_split x k (k-μ)
      exact (refl (S.via (S.add (S.add (S.mult_mem f.hj.1 (k-μ-1)) (S.mult_mem ac.1 (nc-1)))
        f.hk.1) (by omega))).elim
    · rw [e] at refl
      exact (refl (S.via ((S.shC115 t Q) c₁ ac |>.mpr (by simp)) (by omega))).elim
    · rw [e] at uw;exact (S.noLoop ra.1 c₁ uw).elim
    · rw [e] at refl
      exact (refl (S.via (S.mult_mem ac.1 nc) (by omega))).elim
    · exact e
  obtain ⟨nd',_,ed'⟩ := S.colWord115 f.hk ra ac sg
  have nd2 := nextMult d (nd'+1)
  have eCd : mult d (nd'+1+1)=mult x μ+c₁+c₁ := by
    have spμ := mult_split x μ (k-μ)
    rw [show μ+(k-μ)=k by omega] at spμ
    omega
  clear sg wA wC
  have nd1 : 0<nd' := by
    apply Classical.byContradiction
    intro z
    have z0 : nd'=0 := by omega
    subst z0
    have : mult d (0+1)=d := by rw [nextMult,zeroMult];omega
    exact t.no d c₁ f.hk ac (by rw [show d-c₁=A-a₁ by omega];exact ra)
  have nμ1 := nextMult x μ
  have nμ2 := nextMult x (μ+1)
  by_cases n2 : 2≤nd'
  · have spd := mult_split d (nd'-2) 4
    rw [show nd'-2+4=nd'+1+1 by omega] at spd
    have d4 : mult d 4=d+d+d+d := by rw [nextMult,nextMult,nextMult,nextMult,zeroMult];omega
    have u : S.Uses (mult x (μ+1+1)) b₁ :=
      S.via (S.add (S.mult_mem f.hk.1 (nd'-2)) ab.1) (by omega)
    have := S.critLe115 X.cx ab bx.1 u
    omega
  · have e1 : nd'=1 := by omega
    subst e1
    have d3 : mult d (1+1+1)=d+d+d := by rw [nextMult,nextMult,nextMult,zeroMult];omega
    have spb := mult_split b₁ n 2
    rw [show n+2=n+1+1 by omega] at spb
    have b2 : mult b₁ 2=b₁+b₁ := by rw [nextMult,nextMult,zeroMult];omega
    have := S.multPos115 ab n1
    omega

/-- E86 count_xclose: W = μ x is impossible. -/
theorem xclose115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (sgW : S.Single (S.F-A+d) x) : False := by
  obtain ⟨μ,k,pμ,μk,eW,eA,cx⟩ := Q.L4.col sgW
  obtain ⟨r,s,M,D,nc,αd,θ,mb,V⟩ := S.xcW115 t (k:=k) (μ:=μ) ⟨Q,eA,cx,pμ,μk,eW⟩
  obtain ⟨n,n1,wx,eB,s1,ge⟩ := S.xcA115 t V
  subst s1
  obtain ⟨eM,eD,er⟩ := S.xcB115 t V
  subst eM
  subst eD
  subst er
  exact S.xcFin115 t V n1 wx eB ge

end
end P20.NS
