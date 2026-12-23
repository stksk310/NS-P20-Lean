module

public import P20.ThreeInput.Path115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u : Int}

theorem usesOf115 {w s : Int} (e : v=w+s) (hw : S.mem w) (us : S.Uses s y) : S.Uses v y :=
  S.via (S.add hw us) (by omega)

theorem dx115 (f : S.Triad113 a b c x d A) : d≠x := by
  have := f.nd
  simp at this
  exact fun e => this.2.2.2 e.symm

theorem multPos115 (hy : S.Atom y) {n : Nat} (pn : 0<n) : 0<mult y n := posMult hy.2.1 pn

theorem multNonneg115 (hy : S.Atom y) (n : Nat) : 0≤mult y n := S.pos (S.mult_mem hy.1 n)

theorem rowOut115 (f : S.Triad113 a b c x d A) (m : Row115 a b c y) : y≠x ∧ y≠d := by
  have nd := f.nd
  simp at nd
  rcases m with e|e|e <;> rw [e]
  · exact ⟨nd.1.2.2.1,nd.1.2.2.2⟩
  · exact ⟨nd.2.1.2.1,nd.2.1.2.2⟩
  · exact ⟨nd.2.2.1.1,nd.2.2.1.2⟩

theorem rowsOuter115 (f : S.Triad113 a b c x d A) (ms : Row115 a b c y) (m1 : Row115 a b c i)
    (m2 : Row115 a b c j) (n1 : i≠y) (n2 : j≠y) (n12 : i≠j) (hw : S.Atom v) :
    v=y ∨ v=i ∨ v=j ∨ v=x ∨ v=d := by
  have nd := S.sub3_114 f
  simp at nd
  rcases f.gen v hw with e|e|e|e|e
  · rcases cover115 ⟨nd.1.1,nd.1.2,nd.2⟩ ms m1 m2 n1 n2 n12 (.inr (.inr e)) with e'|e'|e'
    · exact .inl e'
    · exact .inr (.inl e')
    · exact .inr (.inr (.inl e'))
  · rcases cover115 ⟨nd.1.1,nd.1.2,nd.2⟩ ms m1 m2 n1 n2 n12 (.inl e) with e'|e'|e'
    · exact .inl e'
    · exact .inr (.inl e')
    · exact .inr (.inr (.inl e'))
  · rcases cover115 ⟨nd.1.1,nd.1.2,nd.2⟩ ms m1 m2 n1 n2 n12 (.inr (.inl e)) with e'|e'|e'
    · exact .inl e'
    · exact .inr (.inl e')
    · exact .inr (.inr (.inl e'))
  · exact .inr (.inr (.inr (.inl e)))
  · exact .inr (.inr (.inr (.inr e)))

/-- The reflection H-y of the pair s₁ s₂ joined on the side o is supported on y and the
other outer atom o', and really uses o'. -/
theorem hSide115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    {o o' : Int} (side : (o=x ∧ o'=d) ∨ (o=d ∧ o'=x))
    (ms : Row115 a b c y) (m1 : Row115 a b c i) (m2 : Row115 a b c j)
    (n1 : i≠y) (n2 : j≠y) (n12 : i≠j) (tog : S.Together (A+o) i j) :
    (∀ w, S.Atom w → S.Uses (S.F-A+y+i+j-y) w → w=y ∨ w=o') ∧
    ∃ n₁ n₂ : Nat, S.F-A+y+i+j=mult y (n₁+1)+mult o' (n₂+1) := by
  have ay := S.rowAtom114 f ms
  have ai := S.rowAtom114 f m1
  have aj := S.rowAtom114 f m2
  have ry := (f.rows y ay).mpr ms
  have ri := (f.rows i ai).mpr m1
  have rj := (f.rows j aj).mpr m2
  have qy := S.reflect t.asym ry
  have qi := S.reflect t.asym ri
  have qj := S.reflect t.asym rj
  obtain ⟨ao,ao'⟩ := S.outerAtom115 f (u:=o) (r:=o') side
  have oo : o≠o' := by
    have := S.dx115 f
    rcases side with ⟨e1,e2⟩|⟨e1,e2⟩
    · rw [e1,e2];exact Ne.symm this
    · rw [e1,e2];exact this
  have only : ∀ w, S.Atom w → S.Uses (S.F-A+y+i+j-y) w → w=y ∨ w=o' := by
    intro w hw uw
    rcases S.rowsOuter115 f ms m1 m2 n1 n2 n12 hw with e|e|e|e|e
    · exact .inl e
    · rw [e] at uw;exact (qj.1.1 (S.via uw (by omega))).elim
    · rw [e] at uw;exact (qi.1.1 (S.via uw (by omega))).elim
    all_goals
      by_cases wo : w=o
      · rw [wo] at uw;exact (S.gap (S.via (S.add uw tog) (by omega))).elim
      right
      rcases side with ⟨e1,e2⟩|⟨e1,e2⟩
      · rw [e2];rw [e1] at wo;first | exact (wo e).elim | exact e
      · rw [e2];rw [e1] at wo;first | exact (wo e).elim | exact e
  refine ⟨only,?_⟩
  have mem : S.mem (S.F-A+y+i+j-y) := S.via (qi.1.2 j aj.1 aj.2.1) (by omega)
  -- the reflection uses o'
  have uo' : S.Uses (S.F-A+y+i+j-y) o' := by
    apply Classical.byContradiction
    intro no
    have sg : S.occ g (S.F-A+y+i+j-y)≤1 := by
      have := numAtMost (q:=S.Uses (S.F-A+y+i+j-y)) t.nd [y] (by
        intro w mw uw
        rcases only w ((t.atoms _).mp mw) uw with e|e
        · simp [e]
        · rw [e] at uw;exact (no uw).elim)
      unfold occ;simpa using this
    by_cases same : A-j=S.F-(A-i)
    · -- then the reflection is A itself, which uses x
      have eA : S.F-A+y+i+j-y=A := by omega
      obtain ⟨k,eA',cx⟩ := S.rowPower115 f
      have kp : 0<k := by
        apply Classical.byContradiction;intro k0
        have : A=0 := by rw [eA',show k=0 by omega];rfl
        have := S.pfPositive ri.1;have := ai.2.1;omega
      have ub : S.Uses A x := S.via (S.mult_mem f.hj.1 (k-1)) (by
        have := nextMult x (k-1)
        rw [show k-1+1=k by omega] at this;omega)
      rw [← eA] at ub
      rcases only x f.hj ub with e|e
      · exact ((S.rowOut115 f ms).1 e.symm).elim
      · rw [e] at ub;exact no ub
    have two := S.mirrorTwo113 t vis nc f.hj (S.triEntry113 f ai m1) (by simpa using n) aj n12
      (by rw [show A-i+i-j=A-j by omega];exact rj) (by omega)
    rw [show S.F-(A-i)+j=S.F-A+y+i+j-y by omega] at two
    omega
  obtain ⟨n₁,n₂,e⟩ := S.twoWord113 (i:=y) (y:=o') (S.via uo' (by omega) : S.mem (S.F-A+y+i+j-y-o'))
    (fun w hw uw => only w hw (S.usesMore uw (S.via ao'.1 (by omega))))
  exact ⟨n₁,n₂,by rw [nextMult,nextMult];omega⟩

/-- Step G of E86 count_xpath: H-h compared with C_h forces the j and d parts to vanish. -/
theorem stepG115 (f : S.Triad113 a b c x d A) (ah : S.Atom h) (aj : S.Atom j)
    (hd : h≠d) (jh : j≠h) (jx : j≠x)
    {H : Int} {Lh vh Lj vj vv M mh0 θ k : Nat}
    (eH1 : H=mult h (Lh+1)+mult x (vh+1)) (eH2 : H=mult j (Lj+1)+mult d (vj+1))
    (Cx : mult x (k+1)=mult h (vv+1)+mult j M) (vhk : vh+1≤k) (Lhm : Lh≤mh0)
    (vvm : vv<mh0) (Mle : M≤Lj+1) (θk : θ<k)
    (onlyH : ∀ w, S.Atom w → S.Uses (H-h) w → w=h ∨ w=x)
    (crh : S.Critical h (mh0+1)) (Ch : mult h (mh0+1)=mult x (k-θ)+d) :
    Lj+1=M ∧ vj=0 := by
  have dx := S.dx115 f
  have s1 := mult_split h (Lh+1) (vv+1)
  have s2 := mult_split j M (Lj+1-M)
  rw [show M+(Lj+1-M)=Lj+1 by omega] at s2
  have s3 := mult_split x (vh+1) (k-vh)
  rw [show vh+1+(k-vh)=k+1 by omega] at s3
  have nd := nextMult d vj
  have eN : mult h (Lh+1+(vv+1))=mult x (k-vh)+mult j (Lj+1-M)+mult d (vj+1) := by omega
  have ud : S.Uses (mult h (Lh+1+(vv+1))) d :=
    S.via (S.add (S.mult_mem f.hj.1 (k-vh)) (S.add (S.mult_mem aj.1 (Lj+1-M))
      (S.mult_mem f.hk.1 vj))) (by omega)
  have ge := S.critLe115 crh f.hk (Ne.symm hd) ud
  have s4 := mult_split h (mh0+1) (Lh+1+(vv+1)-(mh0+1))
  rw [show mh0+1+(Lh+1+(vv+1)-(mh0+1))=Lh+1+(vv+1) by omega] at s4
  generalize ee : Lh+1+(vv+1)-(mh0+1) = e at s4
  have eLh : e≤Lh := by omega
  have star : mult h e+mult x (k-θ)=mult x (k-vh)+(mult j (Lj+1-M)+mult d vj) := by omega
  apply Classical.byContradiction
  intro hR
  obtain ⟨w,hw,wh,wx,uw⟩ : ∃ w, S.Atom w ∧ w≠h ∧ w≠x ∧
      S.Uses (mult j (Lj+1-M)+mult d vj) w := by
    by_cases jp : 0<Lj+1-M
    · refine ⟨j,aj,jh,jx,?_⟩
      have := nextMult j (Lj+1-M-1)
      rw [show Lj+1-M-1+1=Lj+1-M by omega] at this
      exact S.via (S.add (S.mult_mem aj.1 (Lj+1-M-1)) (S.mult_mem f.hk.1 vj)) (by omega)
    · have vp : 0<vj := by omega
      refine ⟨d,f.hk,Ne.symm hd,dx,?_⟩
      have := nextMult d (vj-1)
      rw [show vj-1+1=vj by omega] at this
      exact S.via (S.add (S.mult_mem aj.1 (Lj+1-M)) (S.mult_mem f.hk.1 (vj-1))) (by omega)
  by_cases vθ : vh≤θ
  · have s5 := mult_split x (k-θ) (θ-vh)
    rw [show k-θ+(θ-vh)=k-vh by omega] at s5
    have ue : S.Uses (mult h e) w := S.usesOf115
      (show mult h e=mult x (θ-vh)+(mult j (Lj+1-M)+mult d vj) by omega)
      (S.mult_mem f.hj.1 _) uw
    have := S.critLe115 crh hw wh ue
    omega
  · have s5 := mult_split x (k-vh) (vh-θ)
    rw [show k-vh+(vh-θ)=k-θ by omega] at s5
    have s6 := mult_split h e (Lh-e)
    rw [show e+(Lh-e)=Lh by omega] at s6
    have s7 := mult_split x (vh-θ) (θ+1)
    rw [show vh-θ+(θ+1)=vh+1 by omega] at s7
    have nh := nextMult h Lh
    have eH : H-h=(mult h (Lh-e)+mult x (θ+1))+(mult j (Lj+1-M)+mult d vj) := by omega
    rcases onlyH w hw (S.usesOf115 eH (S.add (S.mult_mem ah.1 _) (S.mult_mem f.hj.1 _)) uw)
      with e1|e1
    · exact wh e1
    · exact wx e1

set_option maxHeartbeats 1000000 in
/-- The core of E86 count_xpath, after the words of A-h+x are fixed with u ≤ v. -/
theorem xpathCore115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) {k : Nat} (eA : A=mult x k)
    (cx : S.Critical x (k+1))
    (mh : Row115 a b c h) (mi : Row115 a b c i) (mj : Row115 a b c j)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (thi : S.Together (A+x) h i) (thj : S.Together (A+x) h j)
    {mh0 θ : Nat} (θk : θ<k) (crh : S.Critical h (mh0+1))
    (eAd : A+d=mult h (mh0+1)+mult x θ)
    (hz : z=h ∨ z=d)
    (onlyP : ∀ w, S.Atom w → S.Uses (A-h+x) w → w=i ∨ w=j ∨ w=z)
    {L M uu vv : Nat} (pL : 0<L) (pM : 0<M) (ei : A-h+x=mult i L+mult z uu)
    (ej : A-h+x=mult j M+mult z vv) (le : uu≤vv)
    (lightI : S.occ g (A-i+x)≤2)
    (occAll : ∀ w, S.Atom w → ∃ q k, S.Entry q k w) : False := by
  have ai := S.rowAtom114 f mi
  have aj := S.rowAtom114 f mj
  have ah := S.rowAtom114 f mh
  have azd : S.Atom z := by
    rcases hz with e|e
    · rw [e];exact ah
    · rw [e];exact f.hk
  obtain ⟨oix,oid⟩ := S.outside114 f mi
  obtain ⟨ojx,ojd⟩ := S.outside114 f mj
  obtain ⟨ohx,ohd⟩ := S.outside114 f mh
  have rh := (f.rows h ah).mpr mh
  have ri := (f.rows i ai).mpr mi
  have rj := (f.rows j aj).mpr mj
  -- C_h = (k-θ)x + d uses x and d
  have Ch : mult h (mh0+1)=mult x (k-θ)+d := by
    have := mult_split x θ (k-θ)
    rw [show θ+(k-θ)=k by omega] at this
    omega
  have Chd : S.Uses (mult h (mh0+1)) d := S.via (S.mult_mem f.hj.1 (k-θ)) (by omega)
  have Chx : S.mem (mult h (mh0+1)-x-d) := by
    have := nextMult x (k-θ-1)
    rw [show k-θ-1+1=k-θ by omega] at this
    exact S.via (S.mult_mem f.hj.1 (k-θ-1)) (by omega)
  -- Step B: L is the critical index of i
  obtain ⟨α,crα⟩ := S.criticalExists ai aj (Ne.symm ij)
  have αp := crα.1.1
  have cri : S.Critical i (α-1+1) := by rw [show α-1+1=α by omega];exact crα
  have uij : S.Uses (mult i L) j := by
    have := nextMult j (M-1)
    rw [show M-1+1=M by omega] at this
    have dz := S.diffMult azd.1 le
    exact S.via (S.add (S.mult_mem aj.1 (M-1)) dz) (by omega)
  have geL := S.critLe115 cri aj (Ne.symm ij) uij
  have L2 : 2≤L := by
    apply Classical.byContradiction
    intro h1
    have e1 : L=1 := by omega
    rw [e1] at uij
    exact ij (S.atomOnly ai j aj (by simpa [mult,line] using uij)).symm
  -- p_i + x = h + (L-1) i + uu z
  have epi : A-i+x=h+mult i (L-1)+mult z uu := by
    have := nextMult i (L-1)
    rw [show L-1+1=L by omega] at this
    omega
  have uih : S.Uses (A-i+x) h := S.via (S.add (S.mult_mem ai.1 (L-1)) (S.mult_mem azd.1 uu))
    (by omega)
  have uii : S.Uses (A-i+x) i := by
    have := nextMult i (L-2)
    rw [show L-2+1=L-1 by omega] at this
    exact S.via (S.add (S.add ah.1 (S.mult_mem ai.1 (L-2))) (S.mult_mem azd.1 uu)) (by omega)
  have onlyPi := S.onlyTwo114 t lightI ah ai uih uii hi
  have Lα : L=α := by
    apply Classical.byContradiction
    intro ne
    have lt : α<L := by omega
    have sub : S.mem (A-i+x-mult i α) := by
      have := mult_split i α (L-1-α)
      rw [show α+(L-1-α)=L-1 by omega] at this
      exact S.via (S.add (S.add ah.1 (S.mult_mem ai.1 (L-1-α))) (S.mult_mem azd.1 uu))
        (by omega)
    have onlyC : ∀ w, S.Atom w → S.Uses (mult i (α-1+1)) w → w=i ∨ w=h := by
      intro w hw uw
      rw [show α-1+1=α by omega] at uw
      rcases onlyPi w hw (S.usesMore uw sub) with e|e
      · exact .inr e
      · exact .inl e
    obtain ⟨r0,cr0,eq0⟩ := S.twoCrit114 ai ah (Ne.symm hi) cri onlyC
    have r0e := Nat.succ.inj (S.criticalUnique cr0 crh)
    rw [r0e] at eq0
    have ud : S.Uses (mult i (α-1+1)) d := by rw [eq0];exact Chd
    rcases onlyC d f.hk ud with e|e
    · exact oid e.symm
    · exact ohd e.symm
  subst Lα
  -- Step C: the column of i is the row h; C_i uses h
  have Cih : S.Uses (mult i L) h := by
    obtain ⟨q,k',e⟩ := occAll i ai
    have v0 := S.colValue114 ai cri e
    have uk : S.Uses (A-i+x) k' := S.via (S.add (e.1.1.2 h ah.1 ah.2.1) (S.mult_mem azd.1 uu))
      (by omega)
    rcases onlyPi k' e.2.1 uk with e1|e1
    · rw [e1] at e v0
      have := nextMult i (L-1)
      rw [show L-1+1=L by omega] at this
      exact S.via (e.1.1.2 i ai.1 ai.2.1) (by omega)
    · rw [e1] at e v0
      exfalso
      apply S.noLoop e.1.1 i
      exact S.via (S.usesPow ai (show 0<L-1 by omega)) (by omega)
  -- Step D: z = h
  have zh : z=h := by
    rcases hz with e|e
    · exact e
    exfalso
    have u0 : uu=0 := by
      apply Classical.byContradiction
      intro up
      have ud : S.Uses (A-i+x) d := by
        rw [e] at epi
        have := nextMult d (uu-1)
        rw [show uu-1+1=uu by omega] at this
        exact S.via (S.add (S.add ah.1 (S.mult_mem ai.1 (L-1))) (S.mult_mem f.hk.1 (uu-1)))
          (by omega)
      rcases onlyPi d f.hk ud with e1|e1
      · exact ohd e1.symm
      · exact oid e1.symm
    rw [u0] at ei
    simp [mult,line] at ei
    have uph : S.Uses (A-h+x) h := by rw [ei];simpa [mult,line] using Cih
    rcases onlyP h ah uph with e1|e1|e1
    · exact hi e1
    · exact hj e1
    · rw [e] at e1;exact ohd e1
  rw [zh] at ei ej onlyP epi
  clear hz azd
  -- C_x = (uu+1)h + C_i = (vv+1)h + M j
  have Cx1 : A+x=mult h (uu+1)+mult i L := by rw [nextMult];omega
  have Cx2 : A+x=mult h (vv+1)+mult j M := by rw [nextMult];omega
  -- γ < α_h
  have γh : vv+1<mh0+1 := by
    apply Classical.byContradiction
    intro ge
    have d1 := S.diffMult ah.1 (show mh0+1≤vv+1 by omega)
    have uAd : S.Uses A d := S.via (S.add (S.add d1 (S.mult_mem aj.1 M)) Chx) (by omega)
    exact S.dx115 f (f.pure d f.hk uAd)
  -- C_i does not use d
  have noDi : ¬S.Uses (mult i L) d := by
    intro u
    rcases onlyP d f.hk (S.usesOf115 (show A-h+x=mult h uu+mult i L by omega)
      (S.mult_mem ah.1 uu) u) with e|e|e
    · exact oid e.symm
    · exact ojd e.symm
    · exact ohd e.symm
  -- Step E: i and j are joined on the d side
  have tdij : S.Together (A+d) i j := by
    apply Classical.byContradiction
    intro nt
    have iso : S.isoD115 A x d i := by
      intro w hw wx wd wi tw
      rcases S.rowsOuter115 f mh mi mj (Ne.symm hi) (Ne.symm hj) ij hw with e|e|e|e|e
      · rw [e] at tw
        exact S.disjoint113 t nc f ai ah mi mh (Ne.symm hi) (S.togSymm115 thi) tw
      · exact wi e
      · rw [e] at tw;exact nt tw
      · exact wx e
      · exact wd e
    obtain ⟨m,θ',θ'k,cr',eq'⟩ := S.dIso115 f eA cx mi iso
    have me := S.criticalUnique cr' crα
    rw [me] at eq'
    have sp := mult_split x θ' (k-θ')
    rw [show θ'+(k-θ')=k by omega] at sp
    exact noDi (S.via (S.mult_mem f.hj.1 (k-θ')) (by omega))
  -- the reflection H = F-A+h+i+j, read from the three rows
  obtain ⟨onlyHh,Lh,vh,eHh⟩ := S.hSide115 t vis nc f n (o:=d) (o':=x) (.inr ⟨rfl,rfl⟩)
    mh mi mj (Ne.symm hi) (Ne.symm hj) ij tdij
  obtain ⟨onlyHi,Li,vi,eHi⟩ := S.hSide115 t vis nc f n (o:=x) (o':=d) (.inl ⟨rfl,rfl⟩)
    mi mh mj hi (Ne.symm ij) hj thj
  obtain ⟨_,Lj,vj,eHj⟩ := S.hSide115 t vis nc f n (o:=x) (o':=d) (.inl ⟨rfl,rfl⟩)
    mj mh mi hj ij hi thi
  have eHi' : S.F-A+h+i+j=mult i (Li+1)+mult d (vi+1) := by omega
  have eHj' : S.F-A+h+i+j=mult j (Lj+1)+mult d (vj+1) := by omega
  clear eHi eHj
  -- Step F: bounds
  have LiL : Li+1≤L := by
    apply Classical.byContradiction
    intro lt
    have sp := mult_split i L (Li-L)
    rw [show L+(Li-L)=Li by omega] at sp
    have ni := nextMult i Li
    rcases onlyHi j aj (S.usesOf115 (show S.F-A+i+h+j-i=(mult i (Li-L)+mult d (vi+1))+mult i L
      by omega) (S.add (S.mult_mem ai.1 _) (S.mult_mem f.hk.1 _)) uij) with e|e
    · exact ij e.symm
    · exact ojd e
  have uAxi : S.Uses (A+x) i := S.via (S.add thi ah.1) (by omega)
  have vhk : vh+1≤k := by
    apply Classical.byContradiction
    intro lt
    have sp := mult_split x (k+1) (vh-k)
    rw [show k+1+(vh-k)=vh+1 by omega] at sp
    have nh := nextMult h Lh
    have nx := nextMult x k
    rcases onlyHh i ai (S.usesOf115 (show S.F-A+h+i+j-h=(mult h Lh+mult x (vh-k))+(A+x)
      by omega) (S.add (S.mult_mem ah.1 _) (S.mult_mem f.hj.1 _)) uAxi) with e|e
    · exact hi e.symm
    · exact oix e
  have Lhm : Lh≤mh0 := by
    apply Classical.byContradiction
    intro lt
    have sp := mult_split h (mh0+1) (Lh-(mh0+1))
    rw [show mh0+1+(Lh-(mh0+1))=Lh by omega] at sp
    have nh := nextMult h Lh
    rcases onlyHh d f.hk (S.usesOf115 (show S.F-A+h+i+j-h=(mult h (Lh-(mh0+1))+mult x (vh+1))
      +mult h (mh0+1) by omega) (S.add (S.mult_mem ah.1 _) (S.mult_mem f.hj.1 _)) Chd) with e|e
    · exact ohd e.symm
    · exact S.dx115 f e
  have onlyH : ∀ w, S.Atom w → S.Uses (S.F-A+h+i+j-h) w → w=h ∨ w=x := onlyHh
  have CxM : mult x (k+1)=mult h (vv+1)+mult j M := by rw [nextMult];omega
  -- C_i = C_j-shift: mult i L = mult j M + (vv-uu) h
  have sh := mult_split h uu (vv-uu)
  rw [show uu+(vv-uu)=vv by omega] at sh
  have eij : mult i L=mult j M+mult h (vv-uu) := by omega
  have spi := mult_split i (Li+1) (L-(Li+1))
  rw [show Li+1+(L-(Li+1))=L by omega] at spi
  rcases Nat.lt_trichotomy vi vj with lt|eq|gt
  · -- C_i would use d
    have sp := mult_split d (vi+1) (vj-vi)
    rw [show vi+1+(vj-vi)=vj+1 by omega] at sp
    have nd := nextMult d (vj-vi-1)
    rw [show vj-vi-1+1=vj-vi by omega] at nd
    have ud : S.Uses (mult i (Li+1)) d := S.via (S.add (S.mult_mem aj.1 (Lj+1))
      (S.mult_mem f.hk.1 (vj-vi-1))) (by omega)
    have := S.critLe115 cri f.hk oid.symm ud
    rw [show Li+1=L by omega] at ud
    exact noDi ud
  · subst eq
    have Mle : M≤Lj+1 := by
      apply Classical.byContradiction
      intro lt
      have sp := mult_split j (Lj+1) (M-(Lj+1))
      rw [show Lj+1+(M-(Lj+1))=M by omega] at sp
      have nj := nextMult j (M-(Lj+1)-1)
      rw [show M-(Lj+1)-1+1=M-(Lj+1) by omega] at nj
      have uj : S.Uses (mult i (L-(Li+1))) j := S.via (S.add (S.mult_mem aj.1 (M-(Lj+1)-1))
        (S.mult_mem ah.1 (vv-uu))) (by omega)
      have := S.critLe115 cri aj (Ne.symm ij) uj
      omega
    obtain ⟨e1,e2⟩ := S.stepG115 f ah aj ohd (Ne.symm hj) ojx eHh eHj' CxM vhk Lhm
      (by omega) Mle θk onlyH crh Ch
    subst e2
    rw [← e1] at eij
    have eM : mult i (Li+1)=mult j M := by rw [← e1];omega
    have nj := nextMult j (M-1)
    rw [show M-1+1=M by omega] at nj
    have uj : S.Uses (mult i (Li+1)) j := S.via (S.mult_mem aj.1 (M-1)) (by omega)
    have := S.critLe115 cri aj (Ne.symm ij) uj
    rw [show Li+1=L by omega] at eM
    -- C_i = M j uses h; its residue lives on j and h
    have only2 : ∀ w, S.Atom w → S.Uses (mult i L-h) w → w=j ∨ w=h := by
      intro w hw uw
      have uC := S.usesMore uw (S.via ah.1 (show h=mult i L-(mult i L-h) by omega))
      rcases onlyP w hw (S.usesOf115 (show A-h+x=mult h uu+mult i L by omega)
        (S.mult_mem ah.1 uu) uC) with e|e|e
      · exfalso
        rw [e] at uw
        have ni := nextMult i (L-1)
        rw [show L-1+1=L by omega] at ni
        have := S.critLe115 cri ah hi (S.via uw (by omega) : S.Uses (mult i (L-1)) h)
        omega
      · exact .inl e
      · exact .inr e
    obtain ⟨m,l',em⟩ := S.twoWord113 (i:=j) (y:=h) Cih only2
    by_cases mM : M≤m
    · have := S.multLe115 aj mM
      have := S.multNonneg115 ah l'
      have := ah.2.1
      omega
    · have sp := mult_split j m (M-m)
      rw [show m+(M-m)=M by omega] at sp
      have nj2 := nextMult j (M-m-1)
      rw [show M-m-1+1=M-m by omega] at nj2
      have nh := nextMult h l'
      have uh : S.Uses (mult h (l'+1)) j := by
        show S.mem (mult h (l'+1)-j)
        have e3 : mult j (M-m-1)=mult h (l'+1)-j := by omega
        rw [← e3];exact S.mult_mem aj.1 (M-m-1)
      have := S.critLe115 crh aj (Ne.symm hj) uh
      have sp2 := mult_split h (mh0+1) (l'+1-(mh0+1))
      rw [show mh0+1+(l'+1-(mh0+1))=l'+1 by omega] at sp2
      exact noDi (S.via (S.add (S.add (S.mult_mem aj.1 m) (S.mult_mem ah.1 (l'+1-(mh0+1)))) Chd)
        (by omega))
  · -- vi > vj
    have sp := mult_split d (vj+1) (vi-vj)
    rw [show vj+1+(vi-vj)=vi+1 by omega] at sp
    by_cases big : Lj+1≤M
    · have spj := mult_split j (Lj+1) (M-(Lj+1))
      rw [show Lj+1+(M-(Lj+1))=M by omega] at spj
      have nd := nextMult d (vi-vj-1)
      rw [show vi-vj-1+1=vi-vj by omega] at nd
      have ud : S.Uses (mult i (L-(Li+1))) d := S.via (S.add (S.add (S.mult_mem f.hk.1 (vi-vj-1))
        (S.mult_mem aj.1 (M-(Lj+1)))) (S.mult_mem ah.1 (vv-uu))) (by omega)
      have := S.critLe115 cri f.hk oid.symm ud
      omega
    · obtain ⟨e1,_⟩ := S.stepG115 f ah aj ohd (Ne.symm hj) ojx eHh eHj' CxM vhk Lhm
        (by omega) (by omega) θk onlyH crh Ch
      omega

/-- E86 count_xpath: on the x side of the triple column there is no two-edge path
h-i, h-j without the edge i-j. -/
theorem xpath115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (mh : Row115 a b c h) (mi : Row115 a b c i) (mj : Row115 a b c j)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (thi : S.Together (A+x) h i) (thj : S.Together (A+x) h j)
    (nij : ¬S.Together (A+x) i j) : False := by
  have ai := S.rowAtom114 f mi
  have aj := S.rowAtom114 f mj
  have ah := S.rowAtom114 f mh
  obtain ⟨oix,oid⟩ := S.outside114 f mi
  obtain ⟨ojx,ojd⟩ := S.outside114 f mj
  obtain ⟨ohx,ohd⟩ := S.outside114 f mh
  have rh := (f.rows h ah).mpr mh
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  -- h is isolated on the d side
  have iso : S.isoD115 A x d h := by
    intro w hw wx wd wh tw
    rcases S.rowsOuter115 f mh mi mj (Ne.symm hi) (Ne.symm hj) ij hw with e|e|e|e|e
    · exact wh e
    · rw [e] at tw;exact S.disjoint113 t nc f ah ai mh mi hi thi tw
    · rw [e] at tw;exact S.disjoint113 t nc f ah aj mh mj hj thj tw
    · exact wx e
    · exact wd e
  obtain ⟨mh0,θ,θk,crh,eAd⟩ := S.dIso115 f eA cx mh iso
  have xg : x∈g := (t.atoms x).mpr f.hj
  have heavy := S.pathHeavy115 t vis nc f n f.hj mh mi mj hi hj ij thi thj nij
  have light (y : Int) (my : Row115 a b c y) (hy : h≠y) : S.occ g (A-y+x)≤2 := by
    apply Classical.byContradiction
    intro c2
    exact S.costHH115 t vis nc f n mh my (.inl rfl) (.inl rfl) xg xg
      (fun e => hy (by omega)) heavy (by omega)
  have occAll := S.occupied115 t vis nc f n mh (.inl rfl) xg heavy
  have ui : S.Uses (A-h+x) i := S.via thi (by omega)
  have uj : S.Uses (A-h+x) j := S.via thj (by omega)
  have nx : ¬S.Uses (A-h+x) x := S.noLoop rh.1 x
  obtain ⟨z,hz,onlyP⟩ : ∃ z, (z=h ∨ z=d) ∧
      ∀ w, S.Atom w → S.Uses (A-h+x) w → w=i ∨ w=j ∨ w=z := by
    by_cases uh : S.Uses (A-h+x) h
    · refine ⟨h,.inl rfl,?_⟩
      intro w hw uw
      rcases S.rowsOuter115 f mh mi mj (Ne.symm hi) (Ne.symm hj) ij hw with e|e|e|e|e
      · exact .inr (.inr e)
      · exact .inl e
      · exact .inr (.inl e)
      · rw [e] at uw;exact (nx uw).elim
      · rw [e] at uw
        exfalso
        have := S.occFour114 (g:=g) t ai aj ah f.hk ui uj uh uw (by
          simp [ij,Ne.symm hi,Ne.symm hj,oid,ojd,ohd])
        exact S.rowFour115 t vis nc f n mh (.inl rfl) xg this
    · refine ⟨d,.inr rfl,?_⟩
      intro w hw uw
      rcases S.rowsOuter115 f mh mi mj (Ne.symm hi) (Ne.symm hj) ij hw with e|e|e|e|e
      · rw [e] at uw;exact (uh uw).elim
      · exact .inl e
      · exact .inr (.inl e)
      · rw [e] at uw;exact (nx uw).elim
      · exact .inr (.inr e)
  have az : S.Atom z := by
    rcases hz with e|e
    · rw [e];exact ah
    · rw [e];exact f.hk
  -- the two words of A-h+x
  have word (y y' : Int) (ay : S.Atom y) (yy : y≠y') (uy : S.Uses (A-h+x) y)
      (no : ¬S.Uses (A-h+x-y) y')
      (on : ∀ w, S.Atom w → S.Uses (A-h+x) w → w=y ∨ w=y' ∨ w=z) :
      ∃ L u : Nat, 0<L ∧ A-h+x=mult y L+mult z u := by
    obtain ⟨L,u,e⟩ := S.twoWord113 (i:=y) (y:=z) uy (by
      intro w hw uw
      rcases on w hw (S.usesMore uw (S.via ay.1 (by omega))) with e|e|e
      · exact .inl e
      · rw [e] at uw;exact (no uw).elim
      · exact .inr e)
    exact ⟨L+1,u,by omega,by rw [nextMult];omega⟩
  have noij : ¬S.Uses (A-h+x-i) j := fun e => nij (S.via (S.add e ah.1) (by omega))
  have noji : ¬S.Uses (A-h+x-j) i := fun e => nij (S.via (S.add e ah.1) (by omega))
  obtain ⟨L,uu,pL,ei⟩ := word i j ai ij ui noij onlyP
  obtain ⟨M,vv,pM,ej⟩ := word j i aj (Ne.symm ij) uj noji (fun w hw uw => by
    rcases onlyP w hw uw with e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e))
  by_cases le : uu≤vv
  · exact S.xpathCore115 t vis nc f n eA cx mh mi mj hi hj ij thi thj θk crh eAd hz onlyP
      pL pM ei ej le (light i mi hi) occAll
  · exact S.xpathCore115 t vis nc f n eA cx mh mj mi hj hi (Ne.symm ij) thj thi θk crh eAd hz
      (fun w hw uw => by
        rcases onlyP w hw uw with e|e|e
        · exact .inr (.inl e)
        · exact .inl e
        · exact .inr (.inr e))
      pM pL ej ei (by omega) (light j mj hj) occAll

end
end P20.NS
