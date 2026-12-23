module

public import P20.ThreeInput.NCol115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s o : Int}

/-! E87 col.md: the shape W = (α_a−2) a₁.  Coefficients of H, the critical multiple of c₁,
the column c₁, the word C_x = u c₁ + v d, and the common §2 of ncol_c / col_empty_v2. -/

theorem threeSum115 {e₁ e₂ e₃ : Int} (w : List Int) (h : ∀ z ∈ w, z=e₁ ∨ z=e₂ ∨ z=e₃) :
    ∃ i j k : Nat, w.sum=mult e₁ i+mult e₂ j+mult e₃ k := by
  induction w with
  | nil => exact ⟨0,0,0,rfl⟩
  | cons z w ih =>
    obtain ⟨i,j,k,eq⟩ := ih (fun t ht => h t (by simp [ht]))
    rw [List.sum_cons,eq]
    rcases h z (by simp) with rfl|rfl|rfl
    · exact ⟨i+1,j,k,by rw [nextMult];omega⟩
    · exact ⟨i,j+1,k,by rw [nextMult];omega⟩
    · exact ⟨i,j,k+1,by rw [nextMult];omega⟩

theorem threeWord115 {e₁ e₂ e₃ u : Int} (mem : S.mem u)
    (only : ∀ z, S.Atom z → S.Uses u z → z=e₁ ∨ z=e₂ ∨ z=e₃) :
    ∃ i j k : Nat, u=mult e₁ i+mult e₂ j+mult e₃ k := by
  obtain ⟨w,hw⟩ := S.factor mem
  obtain ⟨i,j,k,eq⟩ := threeSum115 (e₁:=e₁) (e₂:=e₂) (e₃:=e₃) w (by
    intro z mz
    exact only z (hw.1 z mz) ((S.fullSupport (hw.1 z mz)).mpr ⟨w,hw,mz⟩))
  exact ⟨i,j,k,hw.2.symm.trans eq⟩

/-- The data of E87 col.md. -/
structure CW115 (g : List Int) (a b c x d A a₁ b₁ c₁ : Int)
    (k r s mb θ L B μ αd mc : Nat) : Prop where
  Q : S.Shape115 g a b c x d A a₁ b₁ c₁
  eA : A=mult x k
  cx : S.Critical x (k+1)
  pr : 0<r
  rk : r<k
  ps : 0<s
  wA : S.F-A+b₁+c₁=mult x r+mult d s
  θk : θ<k
  crb : S.Critical b₁ (mb+1)
  eb : A+d=mult b₁ (mb+1)+mult x θ
  Bk : B≤k
  wB : S.F-A+a₁+c₁=mult b₁ L+mult x B
  pμ : 0<μ
  eW : S.F-A+d=mult a₁ μ
  cra : S.Critical a₁ (μ+1+1)
  eQ : S.Entry (S.F-(A-a₁)) d a₁
  crd : S.Critical d (αd+1)
  crc : S.Critical c₁ (mc+1)

theorem cwW115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (sgW : S.Single (S.F-A+d) a₁) :
    ∃ k r s mb θ L B μ αd mc, S.CW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc := by
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ac := S.rowAtom114 f Q.mc
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  obtain ⟨r,s,pr,rk,ps,wA⟩ := S.yWord115 f eA cx Q.ma (S.shA115 t Q)
  obtain ⟨mb,θ,θk,crb,eb⟩ := S.dIso115 f eA cx Q.mb (S.shIsoB115 Q)
  obtain ⟨μ,eW,pμ,cra,eQ⟩ := Q.L4.row a₁ aa Q.ma sgW
  obtain ⟨n0,crd0⟩ := S.criticalExists f.hk f.hj (S.dx115 f).symm
  have n2 := S.critTwo115 f.hk crd0
  obtain ⟨αd,rfl⟩ : ∃ a', n0=a'+1 := ⟨n0-1,by omega⟩
  obtain ⟨n1,crc0⟩ := S.criticalExists ac f.hj (S.rowOut115 f Q.mc).1.symm
  have n3 := S.critTwo115 ac crc0
  obtain ⟨mc,rfl⟩ : ∃ a', n1=a'+1 := ⟨n1-1,by omega⟩
  have cra' : S.Critical a₁ (μ+1+1) := cra
  rcases S.shB115 t Q with sc|bB
  · exact ⟨k,r,s,mb,θ,0,k,μ,αd,mc,Q,eA,cx,pr,rk,ps,wA,θk,crb,eb,by omega,
      by rw [zeroMult];omega,pμ,eW,cra',eQ,crd0,crc0⟩
  · obtain ⟨L,B,_,_,Bk,wB⟩ := S.wordB115 Q eA cx bB
    exact ⟨k,r,s,mb,θ,L,B,μ,αd,mc,Q,eA,cx,pr,rk,ps,wA,θk,crb,eb,Bk,wB,pμ,eW,cra',eQ,crd0,crc0⟩

/-- s < α_d: otherwise C_d ⊂ H-a is supported on {d,x} and C_d = C_x. -/
theorem cwS115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k r s mb θ L B μ αd mc : Nat}
    (V : S.CW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc) : s≤αd := by
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ad := (S.rowOut115 f Q.ma).2
  have wA := V.wA
  apply Classical.byContradiction
  intro lt
  have sp := mult_split d (s-(αd+1)) (αd+1)
  rw [show s-(αd+1)+(αd+1)=s by omega] at sp
  have only : ∀ z, S.Atom z → S.Uses (mult d (αd+1)) z → z=d ∨ z=x := by
    intro z az uz
    have u2 := S.usesOf115 (show S.F-A+b₁+c₁=(mult x r+mult d (s-(αd+1)))+mult d (αd+1) by omega)
      (S.add (S.mult_mem f.hj.1 r) (S.mult_mem f.hk.1 _)) uz
    have := (S.shA115 t Q z az).mp u2
    simp at this
    rcases this with e|e
    · exact .inr e
    · exact .inl e
  obtain ⟨r',cr',eq'⟩ := S.twoCrit114 f.hk f.hj (S.dx115 f) V.crd only
  have := S.criticalUnique cr' V.cx
  have e1 : r'=k := by omega
  rw [e1] at cr' eq'
  exact ad (S.colTwin114 f.hj only cr' eq' (S.triEntry113 f aa Q.ma)).1

/-- Any word H = M c₁ + D d has D ≤ s. -/
theorem cwDle115 {a₁ b₁ c₁ : Int} {k r s mb θ L B μ αd mc : Nat}
    (V : S.CW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc) {M D : Nat}
    (e : S.F-A+a₁+b₁+c₁=mult c₁ M+mult d D) : D≤s := by
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ac := S.rowAtom114 f Q.mc
  have wA := V.wA
  have eW := V.eW
  have eA := V.eA
  have rk := V.rk
  apply Classical.byContradiction
  intro lt
  have sp := mult_split x r (k-r)
  rw [show r+(k-r)=k by omega] at sp
  have pa := predMult a₁ V.pμ
  have spd := mult_split d (s+1) (D-(s+1))
  rw [show s+1+(D-(s+1))=D by omega] at spd
  have ns := nextMult d s
  exact S.gap (S.via (S.add (S.add (S.add (S.mult_mem f.hj.1 (k-r)) (S.mult_mem aa.1 (μ-1)))
    (S.mult_mem ac.1 M)) (S.mult_mem f.hk.1 (D-(s+1)))) (by omega))

/-- Every word of H-c₁ is D_c + D d with 1 ≤ D ≤ s, and C_c = a₁ + r x + (s-D) d. -/
theorem cwWordC115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k r s mb θ L B μ αd mc : Nat}
    (V : S.CW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc) {M D : Nat}
    (e : S.F-A+a₁+b₁=mult c₁ M+mult d D) :
    M=mc ∧ 0<D ∧ D≤s ∧ mult c₁ (mc+1)=a₁+mult x r+mult d (s-D) := by
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ac := S.rowAtom114 f Q.mc
  have cx' := S.rowOut115 f Q.mc
  have wA := V.wA
  have sα := S.cwS115 t V
  have nM := nextMult c₁ M
  have le : D≤s := S.cwDle115 V (M:=M+1) (D:=D) (by omega)
  have spd := mult_split d D (s-D)
  rw [show D+(s-D)=s by omega] at spd
  have eM : mult c₁ (M+1)=a₁+mult x r+mult d (s-D) := by omega
  have ge : mc≤M := by
    apply Classical.byContradiction
    intro lt
    have sg := S.shortSingle V.crc (show M+1<mc+1 by omega)
    exact Q.ac (sg a₁ aa (S.via (S.add (S.mult_mem f.hj.1 r) (S.mult_mem f.hk.1 (s-D)))
      (by omega)))
  have eq : M=mc := by
    apply Classical.byContradiction
    intro ne
    have sp := mult_split c₁ (M-mc-1) (mc+1)
    rw [show M-mc-1+(mc+1)=M by omega] at sp
    have only : ∀ z, S.Atom z → S.Uses (mult c₁ (mc+1)) z → z=c₁ ∨ z=d := by
      intro z az uz
      have u2 := S.usesOf115 (show S.F-A+a₁+b₁=(mult c₁ (M-mc-1)+mult d D)+mult c₁ (mc+1) by
        omega) (S.add (S.mult_mem ac.1 _) (S.mult_mem f.hk.1 _)) uz
      have := (S.shC115 t Q z az).mp u2
      simpa using this
    obtain ⟨r',cr',eq'⟩ := S.twoCrit114 ac f.hk cx'.2 V.crc only
    have := S.criticalUnique cr' V.crd
    have e1 : r'=αd := by omega
    rw [e1] at eq'
    have spd2 := mult_split d (αd+1) D
    have sp2 := mult_split c₁ (M-mc) (mc+1)
    rw [show M-mc+(mc+1)=M+1 by omega] at sp2
    have := S.cwDle115 V (M:=M-mc) (D:=αd+1+D) (by omega)
    omega
  subst eq
  refine ⟨rfl,?_,le,eM⟩
  apply Classical.byContradiction
  intro z
  have z0 : D=0 := by omega
  rw [z0,zeroMult] at e
  have sg := S.shortSingle V.crc (show M<M+1 by omega)
  have u := (S.shC115 t Q d f.hk).mpr (by simp)
  exact cx'.2 (sg d f.hk (by rw [show S.F-A+a₁+b₁=mult c₁ M by omega] at u;exact u)).symm

theorem cwHc115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k r s mb θ L B μ αd mc : Nat}
    (V : S.CW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc) :
    ∃ D : Nat, 0<D ∧ D≤s ∧ S.F-A+a₁+b₁=mult c₁ mc+mult d D ∧
      mult c₁ (mc+1)=a₁+mult x r+mult d (s-D) := by
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have ac := S.rowAtom114 f Q.mc
  obtain ⟨M,D,_,_,_,_,w,_,_⟩ := S.pickBoth ac f.hk (S.shC115 t Q)
  obtain ⟨eM,pD,le,eC⟩ := S.cwWordC115 t V w
  subst eM
  exact ⟨D,pD,le,w,eC⟩

/-- K_c ⊆ {d}. -/
theorem cwKc115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k r s mb θ L B μ αd mc : Nat}
    (V : S.CW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc) {q i : Int}
    (e : S.Entry q i c₁) : i=d := by
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have ac := S.rowAtom114 f Q.mc
  obtain ⟨D,pD,_,wC,_⟩ := S.cwHc115 t V
  have ev := S.colValue114 ac V.crc e
  have ai := e.2.1
  have pd := predMult d pD
  have qd := e.1.1.2 d f.hk.1 f.hk.2.1
  have u : S.Uses (S.F-A+a₁+b₁) i := S.via (S.add qd (S.mult_mem f.hk.1 (D-1))) (by omega)
  have := (S.shC115 t Q i ai).mp u
  simp at this
  rcases this with h|h
  · rw [h] at ev
    have m2 := S.critTwo115 ac V.crc
    have pm := predMult c₁ (show 0<mc by omega)
    exact (e.1.1.1 (S.via (S.mult_mem ac.1 (mc-1)) (by omega))).elim
  · exact h

/-- C_x = u c₁ + v d with 1 ≤ u < α_c and D < v < α_d. -/
theorem cwCx115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k r s mb θ L B μ αd mc : Nat}
    (V : S.CW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc) {D : Nat}
    (pD : 0<D) (wC : S.F-A+a₁+b₁=mult c₁ mc+mult d D)
    (eC : mult c₁ (mc+1)=a₁+mult x r+mult d (s-D)) :
    ∃ u v : Nat, 0<u ∧ u≤mc ∧ D<v ∧ v≤αd ∧ A+x=mult c₁ u+mult d v := by
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ac := S.rowAtom114 f Q.mc
  have ad := (S.rowOut115 f Q.ma).2
  have cx' := S.rowOut115 f Q.mc
  have ra := (f.rows a₁ aa).mpr Q.ma
  have rc := (f.rows c₁ ac).mpr Q.mc
  have eA := V.eA
  have onlyCD : ∀ z, S.Atom z → S.Uses (A-c₁+x) z → z=c₁ ∨ z=d := by
    intro z az uz
    rcases S.rowsOuter115 f Q.mc Q.ma Q.mb Q.ac Q.bc Q.ab az with e|e|e|e|e
    · exact .inl e
    · rw [e] at uz;exact (Q.xac (S.via uz (by omega))).elim
    · rw [e] at uz;exact (Q.xbc (S.via uz (by omega))).elim
    · rw [e] at uz;exact (S.noLoop rc.1 x uz).elim
    · exact .inr e
  obtain ⟨u',v,wx⟩ := S.twoWord113 (i:=c₁) (y:=d) (rc.1.2 x f.hj.1 f.hj.2.1) onlyCD
  have nu := nextMult c₁ u'
  have mx : S.mem A := by rw [eA];exact S.mult_mem f.hj.1 k
  have pr1 := predMult x V.pr
  refine ⟨u'+1,v,by omega,?_,?_,?_,by omega⟩
  · apply Classical.byContradiction
    intro lt
    have sp := mult_split c₁ (mc+1) (u'+1-(mc+1))
    rw [show mc+1+(u'+1-(mc+1))=u'+1 by omega] at sp
    exact ra.1.1 (S.via (S.add (S.add (S.mult_mem ac.1 (u'+1-(mc+1))) (S.mult_mem f.hj.1 (r-1)))
      (S.add (S.mult_mem f.hk.1 (s-D)) (S.mult_mem f.hk.1 v))) (by omega))
  · apply Classical.byContradiction
    intro le
    have spc := mult_split c₁ (u'+1) (mc-(u'+1))
    have hu : u'+1≤mc := by
      apply Classical.byContradiction
      intro lt
      have sp := mult_split c₁ (mc+1) (u'+1-(mc+1))
      rw [show mc+1+(u'+1-(mc+1))=u'+1 by omega] at sp
      exact ra.1.1 (S.via (S.add (S.add (S.mult_mem ac.1 (u'+1-(mc+1))) (S.mult_mem f.hj.1 (r-1)))
        (S.add (S.mult_mem f.hk.1 (s-D)) (S.mult_mem f.hk.1 v))) (by omega))
    rw [show u'+1+(mc-(u'+1))=mc by omega] at spc
    have spd := mult_split d v (D-v)
    rw [show v+(D-v)=D by omega] at spd
    have u : S.Uses (S.F-A+a₁+b₁) x := S.via (S.add (S.add (S.mult_mem ac.1 (mc-(u'+1)))
      (S.mult_mem f.hk.1 (D-v))) mx) (by omega)
    have := (S.shC115 t Q x f.hj).mp u
    simp at this
    rcases this with e|e
    · exact cx'.1 e.symm
    · exact S.dx115 f e.symm
  · apply Classical.byContradiction
    intro lt
    have sp := mult_split d (v-(αd+1)) (αd+1)
    rw [show v-(αd+1)+(αd+1)=v by omega] at sp
    have only : ∀ z, S.Atom z → S.Uses (mult d (αd+1)) z → z=d ∨ z=c₁ := by
      intro z az uz
      have u2 := S.usesOf115 (show A-c₁+x=(mult c₁ u'+mult d (v-(αd+1)))+mult d (αd+1) by
        omega) (S.add (S.mult_mem ac.1 _) (S.mult_mem f.hk.1 _)) uz
      rcases onlyCD z az u2 with e|e
      · exact .inr e
      · exact .inl e
    obtain ⟨r',cr',eq'⟩ := S.twoCrit114 f.hk ac cx'.2.symm V.crd only
    have := S.criticalUnique cr' V.crc
    have e1 : r'=mc := by omega
    rw [e1] at eq'
    have ua : S.Uses (mult d (αd+1)) a₁ := S.via (S.add (S.mult_mem f.hj.1 r)
      (S.mult_mem f.hk.1 (s-D))) (by omega)
    rcases only a₁ aa ua with e|e
    · exact ad e
    · exact Q.ac e

/-- E87 ncol_c / col_empty_v2 §2: the ab-word of C_x is a₁ + j b₁ + (s-1) d with
j = α_b-1-L ≥ 2 and B = r+θ+1. -/
theorem cwAB115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} {k r s mb θ L B μ αd mc : Nat}
    (V : S.CW115 g a b c x d A a₁ b₁ c₁ k r s mb θ L B μ αd mc) {D u v : Nat}
    (pD : 0<D) (wC : S.F-A+a₁+b₁=mult c₁ mc+mult d D)
    (pu : 0<u) (umc : u≤mc) (Dv : D<v) (vα : v≤αd) (ex : A+x=mult c₁ u+mult d v) :
    ∃ j w : Nat, A+x=a₁+mult b₁ j+mult d w ∧ j+L=mb ∧ 2≤j ∧ B=r+θ+1 ∧ w+1=s ∧ w<v := by
  have Q := V.Q
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have ax := S.rowOut115 f Q.ma
  have ad := (S.rowOut115 f Q.ma).2
  have cx' := S.rowOut115 f Q.mc
  have eA := V.eA
  have eb := V.eb
  have θk := V.θk
  have wB := V.wB
  have wA := V.wA
  have eW := V.eW
  have Bk := V.Bk
  have rk := V.rk
  obtain ⟨Lmb,rB⟩ := S.fin1_115 t Q eA V.cx θk V.crb eb wB wA V.ps
  have sA : S.Single A x := by rw [eA];exact S.shortSingle V.cx (by omega)
  have only : ∀ z, S.Atom z → S.Uses (A+x-a₁-b₁) z → z=a₁ ∨ z=b₁ ∨ z=d := by
    intro z az uz
    rcases S.rowsOuter115 f Q.ma Q.mb Q.mc (Ne.symm Q.ab) (Ne.symm Q.ac) Q.bc az
      with e|e|e|e|e
    · exact .inl e
    · exact .inr (.inl e)
    · rw [e] at uz;exact (Q.xac (S.via (S.add uz ab.1) (by omega))).elim
    · rw [e] at uz
      exact (ax.1 (sA a₁ aa (S.via (S.add uz ab.1) (by omega)))).elim
    · exact .inr (.inr e)
  obtain ⟨i',j',w,wx⟩ := S.threeWord115 Q.ex only
  have ni := nextMult a₁ i'
  have nj := nextMult b₁ j'
  have sp := mult_split x θ (k-θ)
  rw [show θ+(k-θ)=k by omega] at sp
  have cb : mult b₁ (mb+1)=mult x (k-θ)+d := by omega
  have nk := nextMult x k
  -- j ≤ mb
  have jb : j'+1≤mb := by
    apply Classical.byContradiction
    intro lt
    have spb := mult_split b₁ (mb+1) (j'+1-(mb+1))
    rw [show mb+1+(j'+1-(mb+1))=j'+1 by omega] at spb
    have spx := mult_split x (k-θ) (θ+1)
    rw [show k-θ+(θ+1)=k+1 by omega] at spx
    have sg := S.shortSingle V.cx (show θ+1<k+1 by omega)
    exact ax.1 (sg a₁ aa (S.via (S.add (S.add (S.mult_mem aa.1 i') (S.mult_mem ab.1 (j'+1-(mb+1))))
      (S.mult_mem f.hk.1 (w+1))) (by have := nextMult d w;omega)))
  -- w < v
  have wv : w<v := by
    apply Classical.byContradiction
    intro le
    have spd := mult_split d v (w-v)
    rw [show v+(w-v)=w by omega] at spd
    have sg := S.shortSingle V.crc (show u<mc+1 by omega)
    exact Q.ac (sg a₁ aa (S.via (S.add (S.add (S.mult_mem aa.1 i') (S.mult_mem ab.1 (j'+1)))
      (S.mult_mem f.hk.1 (w-v))) (by omega)))
  -- i ≤ μ+1
  have iμ : i'≤μ := by
    apply Classical.byContradiction
    intro lt
    have spa := mult_split a₁ (μ+1) (i'-μ)
    rw [show μ+1+(i'-μ)=i'+1 by omega] at spa
    have nμ := nextMult a₁ μ
    have spc := mult_split c₁ u (mc-u)
    rw [show u+(mc-u)=mc by omega] at spc
    have ndD := nextMult d D
    have key : mult d v=mult a₁ (i'-μ)+mult b₁ j'+mult c₁ (mc-u)+mult d (D+1+w) := by
      have := mult_split d (D+1) w
      omega
    have pa := S.multPos115 aa (show 0<i'-μ by omega)
    have nb := S.multNonneg115 ab j'
    have nc := S.multNonneg115 ac (mc-u)
    have gt : D+1+w<v := by
      apply Classical.byContradiction
      intro le
      have := S.multLe115 f.hk (show v≤D+1+w by omega)
      omega
    have spv := mult_split d (D+1+w) (v-(D+1+w))
    rw [show D+1+w+(v-(D+1+w))=v by omega] at spv
    have pa2 := predMult a₁ (show 0<i'-μ by omega)
    have sg := S.shortSingle V.crd (show v-(D+1+w)<αd+1 by omega)
    exact ad (sg a₁ aa (S.via (S.add (S.add (S.mult_mem aa.1 (i'-μ-1)) (S.mult_mem ab.1 j'))
      (S.mult_mem ac.1 (mc-u))) (by omega)))
  -- (2): i a + (w+1) d = (θ+1) x + (α_b - j) b
  have e2 : mult a₁ (i'+1)+mult d (w+1)=mult x (θ+1)+mult b₁ (mb-j') := by
    have spb := mult_split b₁ (j'+1) (mb-j')
    rw [show j'+1+(mb-j')=mb+1 by omega] at spb
    have spx := mult_split x (θ+1) (k-θ)
    rw [show θ+1+(k-θ)=k+1 by omega] at spx
    have := nextMult d w
    have := nextMult x θ
    omega
  -- L ≤ mb-j-1
  have Lj : L+j'+1≤mb := by
    apply Classical.byContradiction
    intro lt
    have spb := mult_split b₁ (mb-j') (L-(mb-j'))
    rw [show mb-j'+(L-(mb-j'))=L by omega] at spb
    have spx := mult_split x (θ+1) (B-(θ+1))
    rw [show θ+1+(B-(θ+1))=B by omega] at spx
    have pd := nextMult d w
    exact S.shNd115 Q (S.via (S.add (S.add (S.add (S.mult_mem ab.1 (L-(mb-j'))) (S.mult_mem f.hj.1 (B-(θ+1))))
      (S.mult_mem aa.1 (i'+1))) (S.mult_mem f.hk.1 w)) (by omega))
  -- second identity: (i-1) a + (B-r-θ-1) x = (mb-j-L) b + (s-1-w) d
  have e3 : mult a₁ i'+mult x (B-r-θ-1)+mult d (w+1)=mult b₁ (mb-j'-1-L)+mult d s := by
    have spb := mult_split b₁ L (mb-j'-1-L)
    rw [show L+(mb-j'-1-L)=mb-j'-1 by omega] at spb
    have nb := nextMult b₁ (mb-j'-1)
    rw [show mb-j'-1+1=mb-j' by omega] at nb
    have spx := mult_split x (θ+1) (B-r-θ-1)
    have spx2 := mult_split x r (θ+1+(B-r-θ-1))
    rw [show θ+1+(B-r-θ-1)=B-r by omega, show r+(B-r)=B by omega] at spx2
    rw [show θ+1+(B-r-θ-1)=B-r by omega] at spx
    omega
  -- w+1 ≥ s
  have ws : s≤w+1 := by
    apply Classical.byContradiction
    intro lt
    have spd := mult_split d (w+1) (s-(w+1))
    rw [show w+1+(s-(w+1))=s by omega] at spd
    have pd := predMult d (show 0<s-(w+1) by omega)
    have spx := mult_split x (B-r-θ-1) (k-(B-r-θ-1))
    rw [show B-r-θ-1+(k-(B-r-θ-1))=k by omega] at spx
    have spa := mult_split a₁ i' (μ-i')
    rw [show i'+(μ-i')=μ by omega] at spa
    exact S.gap (S.via (S.add (S.add (S.add (S.mult_mem f.hj.1 (k-(B-r-θ-1)))
      (S.mult_mem aa.1 (μ-i'))) (S.mult_mem ab.1 (mb-j'-1-L)))
      (S.mult_mem f.hk.1 (s-(w+1)-1))) (by omega))
  have spd := mult_split d s (w+1-s)
  rw [show s+(w+1-s)=w+1 by omega] at spd
  have e4 : mult b₁ (mb-j'-1-L)=mult a₁ i'+mult x (B-r-θ-1)+mult d (w+1-s) := by omega
  have sg := S.shortSingle V.crb (show mb-j'-1-L<mb+1 by omega)
  have i0 : i'=0 := by
    apply Classical.byContradiction
    intro z
    have pa := predMult a₁ (show 0<i' by omega)
    exact Q.ab (sg a₁ aa (S.via (S.add (S.add (S.mult_mem aa.1 (i'-1))
      (S.mult_mem f.hj.1 (B-r-θ-1))) (S.mult_mem f.hk.1 (w+1-s))) (by omega)))
  have b0 : B-r-θ-1=0 := by
    apply Classical.byContradiction
    intro z
    have pa := predMult x (show 0<B-r-θ-1 by omega)
    exact (S.rowOut115 f Q.mb).1 (sg x f.hj (S.via (S.add (S.add (S.mult_mem aa.1 i')
      (S.mult_mem f.hj.1 (B-r-θ-1-1))) (S.mult_mem f.hk.1 (w+1-s))) (by omega)) |>.symm)
  have d0 : w+1-s=0 := by
    apply Classical.byContradiction
    intro z
    have pa := predMult d (show 0<w+1-s by omega)
    exact (S.rowOut115 f Q.mb).2 (sg d f.hk (S.via (S.add (S.add (S.mult_mem aa.1 i')
      (S.mult_mem f.hj.1 (B-r-θ-1))) (S.mult_mem f.hk.1 (w+1-s-1))) (by omega)) |>.symm)
  rw [i0,b0,d0,zeroMult,zeroMult,zeroMult] at e4
  have j0 : mb-j'-1-L=0 := by
    apply Classical.byContradiction
    intro z
    have := S.multPos115 ab (show 0<mb-j'-1-L by omega)
    omega
  subst i0
  have a1 : mult a₁ (0+1)=a₁ := by rw [nextMult,zeroMult];omega
  -- j ≥ 2
  have j2 : 1≤j' := by
    apply Classical.byContradiction
    intro z
    have z0 : j'=0 := by omega
    subst z0
    have b1 : mult b₁ (0+1)=b₁ := by rw [nextMult,zeroMult];omega
    have spd2 := mult_split d (w+1) (v-w-1)
    rw [show w+1+(v-w-1)=v by omega] at spd2
    have nw := nextMult d w
    have u : S.Uses (S.F-A+a₁+b₁) a₁ := S.via (S.add (S.add (S.mult_mem aa.1 (μ-1))
      (S.mult_mem ac.1 u)) (S.mult_mem f.hk.1 (v-w-1))) (by have := predMult a₁ V.pμ;omega)
    have := (S.shC115 t Q a₁ aa).mp u
    simp at this
    rcases this with e|e
    · exact Q.ac e
    · exact ad e
  exact ⟨j'+1,w,by omega,by omega,by omega,by omega,by omega,wv⟩

end
end P20.NS
