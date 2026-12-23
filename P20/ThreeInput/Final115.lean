module

public import P20.ThreeInput.Six115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s o : Int}

/-! E86 count_final §§1–2: coefficients of H and the three remaining shapes of W. -/

/-- H − b₁ avoids d (the d-edge a₁c₁). -/
theorem shNd115 {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁) :
    ¬S.Uses (S.F-A+a₁+c₁) d := fun u => S.gap (S.via (S.add u Q.ed) (by omega))

/-- b₁ is isolated on the d side. -/
theorem shIsoB115 {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁) :
    S.isoD115 A x d b₁ := by
  have f := Q.L4.toStage113.toTriad113
  intro w aw wx wd wb tog
  rcases S.rowsOuter115 f Q.mb Q.ma Q.mc Q.ab (Ne.symm Q.bc) Q.ac aw with e|e|e|e|e
  · exact wb e
  · rw [e] at tog;exact Q.dab (S.togSymm115 tog)
  · rw [e] at tog;exact Q.dbc tog
  · exact wx e
  · exact wd e

set_option maxHeartbeats 1000000 in
/-- E86 count_final (2): L < α_b − 1 and B ≥ r + θ + 1. -/
theorem fin1_115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    {k : Nat} (eA : A=mult x k) (cx : S.Critical x (k+1))
    {mb θ : Nat} (θk : θ<k) (crb : S.Critical b₁ (mb+1)) (eb : A+d=mult b₁ (mb+1)+mult x θ)
    {L B r s : Nat} (wB : S.F-A+a₁+c₁=mult b₁ L+mult x B)
    (wA : S.F-A+b₁+c₁=mult x r+mult d s) (ps : 0<s) : L<mb ∧ r+θ+1≤B := by
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have bA := S.shA115 t Q
  have nd := S.shNd115 Q
  have ax := S.rowOut115 f Q.ma
  have bx := S.rowOut115 f Q.mb
  have spθ := mult_split x (k-θ) θ
  rw [show k-θ+θ=k by omega] at spθ
  -- L ≤ mb
  have le : L≤mb := by
    apply Classical.byContradiction
    intro lt
    have dm := S.diffMult ab.1 (show mb+1≤L by omega)
    exact nd (S.via (S.add (S.add dm (S.mult_mem f.hj.1 B)) (S.mult_mem f.hj.1 (k-θ)))
      (by omega))
  have spL := mult_split b₁ L (mb-L)
  rw [show L+(mb-L)=mb by omega] at spL
  have nb := nextMult b₁ mb
  have pd := predMult d ps
  -- r + θ + 1 ≤ B
  have ge : r+θ+1≤B := by
    apply Classical.byContradiction
    intro lt
    have sp1 := mult_split x (k-θ) B
    by_cases c1 : r≤k-θ+B
    · have sp2 := mult_split x r (k-θ+B-r)
      rw [show r+(k-θ+B-r)=k-θ+B by omega] at sp2
      have u : S.Uses (mult x (k-θ+B-r)) a₁ :=
        S.via (S.add (S.mult_mem f.hk.1 (s-1)) (S.mult_mem ab.1 (mb-L))) (by omega)
      have := S.critLe115 cx aa ax.1 u
      omega
    · have sp2 := mult_split x (k-θ+B) (r-(k-θ+B))
      rw [show k-θ+B+(r-(k-θ+B))=r by omega] at sp2
      have := S.multNonneg115 f.hj (r-(k-θ+B))
      have := S.multNonneg115 f.hk (s-1)
      have := S.multNonneg115 ab (mb-L)
      have := aa.2.1
      omega
  refine ⟨?_,ge⟩
  apply Classical.byContradiction
  intro eq
  have eL : L=mb := by omega
  subst eL
  have sp3 := mult_split x (k+1) (B-θ-1)
  rw [show k+1+(B-θ-1)=k-θ+B by omega] at sp3
  have sp4 := mult_split x (k-θ) B
  have nk := nextMult x k
  have u : S.Uses (S.F-A+b₁+c₁) b₁ :=
    S.via (S.add (S.add Q.ex (S.mult_mem f.hj.1 (B-θ-1))) f.hk.1) (by omega)
  have := (bA b₁ ab).mp u
  simp at this
  rcases this with e|e
  · exact bx.1 e
  · exact bx.2 e

/-- E86 count_final §2: W does not use c₁. -/
theorem fin2c115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁) :
    ¬S.Uses (S.F-A+d) c₁ := by
  have f := Q.L4.toStage113.toTriad113
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  intro uW
  have uY := (S.shC115 t Q) c₁ (S.rowAtom114 f Q.mc) |>.mpr (by simp)
  exact S.crit2_115 t f eA cx Q.mc Q.mb Q.ma (Ne.symm Q.bc) (Ne.symm Q.ac) (Ne.symm Q.ab) uW
    (S.via uY (by omega)) (S.shIsoB115 Q)

/-- The words of H − b₁ when it is supported on {b₁,x}: L b₁ + B x with L,B ≥ 1, B ≤ k. -/
theorem wordB115 {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    {k : Nat} (eA : A=mult x k) (cx : S.Critical x (k+1)) (bB : S.Both b₁ x (S.F-A+a₁+c₁)) :
    ∃ L B : Nat, 0<L ∧ 0<B ∧ B≤k ∧ S.F-A+a₁+c₁=mult b₁ L+mult x B := by
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ax := S.rowOut115 f Q.ma
  have nk := nextMult x k
  have noA (B : Nat) (le : k+1≤B) (L : Nat) (w : S.F-A+a₁+c₁=mult b₁ L+mult x B) : False := by
    have dm := S.diffMult f.hj.1 le
    have u : S.Uses (S.F-A+a₁+c₁) a₁ :=
      S.via (S.add (S.add (S.mult_mem ab.1 L) dm) (S.add Q.ex ab.1)) (by omega)
    have := (bB a₁ aa).mp u
    simp at this
    rcases this with e|e
    · exact Q.ab e
    · exact ax.1 e
  obtain ⟨A₁,B₁,C₁,D₁,pB,pC,w1,w2,alt⟩ := S.pickBoth ab f.hj bB
  rcases alt with ⟨e1,e2⟩|⟨e1,e2⟩
  · subst e1
    subst e2
    refine ⟨A₁,B₁,pC,pB,?_,w1⟩
    apply Classical.byContradiction
    intro lt
    exact noA B₁ (by omega) A₁ w1
  · subst e1
    subst e2
    have ub := (bB b₁ ab).mpr (by simp)
    rw [w1,zeroMult,Int.zero_add] at ub
    have := S.critLe115 cx ab (S.rowOut115 f Q.mb).1 ub
    exact (noA B₁ (by omega) 0 w1).elim

set_option maxHeartbeats 2000000 in
/-- E86 count_final §2: W = μ b₁ is impossible. -/
theorem fin2b115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁)
    (sgW : S.Single (S.F-A+d) b₁) : False := by
  have f := Q.L4.toStage113.toTriad113
  have aa := S.rowAtom114 f Q.ma
  have ab := S.rowAtom114 f Q.mb
  have ac := S.rowAtom114 f Q.mc
  have bx := S.rowOut115 f Q.mb
  have cx' := S.rowOut115 f Q.mc
  have rc := (f.rows c₁ ac).mpr Q.mc
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  obtain ⟨mid,m,pm,crb,eW⟩ := S.midIso115 t Q.L4 Q.mb (S.shIsoB115 Q) sgW
  have uW : S.Uses (S.F-A+d) b₁ := by rw [eW];exact S.usesPow ab pm
  rcases S.shB115 t Q with sc|bB
  · have m2 : mult b₁ 2=mult b₁ 1+b₁ := nextMult b₁ 1
    have m1 : mult b₁ 1=mult b₁ 0+b₁ := nextMult b₁ 0
    rw [zeroMult] at m1
    have u : S.Uses (mult b₁ 2) a₁ := S.via ac.1 (by omega)
    have := S.critLe115 crb aa Q.ab u
    omega
  have uY : S.Uses (S.F-A+c₁+a₁) b₁ := S.via ((bB b₁ ab).mpr (by simp)) (by omega)
  obtain ⟨φ,m',φk,crc,ec⟩ := S.crit2Word115 t f eA Q.mb Q.mc Q.ma Q.bc Q.ab.symm
    Q.ac.symm uW uY
  obtain ⟨L,B,pL,pB,Bk,wB⟩ := S.wordB115 Q eA cx bB
  obtain ⟨r,s,pr,rk,ps,wA⟩ := S.yWord115 f eA cx Q.ma (S.shA115 t Q)
  obtain ⟨mb,θ,θk,crb',eb⟩ := S.dIso115 f eA cx Q.mb (S.shIsoB115 Q)
  obtain ⟨_,ge⟩ := S.fin1_115 t Q eA cx θk crb' eb wB wA ps
  -- l = k-φ > B
  have lB : B<k-φ := by
    apply Classical.byContradiction
    intro le
    have spL := predMult b₁ pL
    have spB := mult_split x (k-φ) (B-(k-φ))
    rw [show k-φ+(B-(k-φ))=B by omega] at spB
    have nc := nextMult c₁ m'
    have u : S.Uses (S.F-A+a₁+c₁) c₁ := S.via (S.add (S.add (S.mult_mem ab.1 (L-1))
      (S.mult_mem f.hj.1 (B-(k-φ)))) (S.mult_mem ac.1 m')) (by omega)
    have := (bB c₁ ac).mp u
    simp at this
    rcases this with e|e
    · exact Q.bc e.symm
    · exact cx'.1 e
  -- the x-word of c₁
  obtain ⟨n,v,ex⟩ := S.xWord115 f Q.mc (by
    intro w aw uw
    rcases S.rowsOuter115 f Q.mc Q.ma Q.mb Q.ac Q.bc Q.ab aw with e|e|e|e|e
    · exact .inl e
    · rw [e] at uw;exact (Q.xac (show S.mem (A+x-a₁-c₁) from S.via uw (by omega))).elim
    · rw [e] at uw;exact (Q.xbc (show S.mem (A+x-b₁-c₁) from S.via uw (by omega))).elim
    · rw [e] at uw;exact (S.noLoop rc.1 x uw).elim
    · exact .inr e)
  have un : n+1<m'+1 := by
    apply Classical.byContradiction
    intro le
    exact S.critCx115 f eA cx ab bx.1 ac φk ec ex (by omega)
  -- the midpoint relation
  have spc := mult_split c₁ (n+1) (m'-n-1)
  rw [show n+1+(m'-n-1)=m' by omega] at spc
  have nc := nextMult c₁ m'
  have spl := mult_split x (r+1) (k-φ-r-1)
  rw [show r+1+(k-φ-r-1)=k-φ by omega] at spl
  have nr := nextMult x r
  have nk := nextMult x k
  have key : mult d s+mult c₁ (m'-n-1)=mult d v+mult x (k-φ-r-1) := by omega
  have sg := S.shortSingle cx (show k-φ-r-1<k+1 by omega)
  have px := S.multPos115 f.hj (show 0<k-φ-r-1 by omega)
  by_cases vs : v≤s
  · have spd := mult_split d v (s-v)
    rw [show v+(s-v)=s by omega] at spd
    by_cases c0 : m'-n-1=0
    · rw [c0,zeroMult] at key
      have ps' : 0<s-v := by
        apply Classical.byContradiction
        intro z
        rw [show s-v=0 by omega,zeroMult] at spd
        omega
      have u : S.Uses (mult x (k-φ-r-1)) d :=
        S.via (S.mult_mem f.hk.1 (s-v-1)) (by have := predMult d ps';omega)
      exact S.dx115 f (sg d f.hk u)
    · have u : S.Uses (mult x (k-φ-r-1)) c₁ := S.via (S.add (S.mult_mem f.hk.1 (s-v))
        (S.mult_mem ac.1 (m'-n-1-1))) (by have := predMult c₁ (show 0<m'-n-1 by omega);omega)
      exact cx'.1 (sg c₁ ac u)
  · have spd := mult_split d s (v-s)
    rw [show s+(v-s)=v by omega] at spd
    have pdv := predMult d (show 0<v-s by omega)
    have sgc := S.shortSingle crc (show m'-n-1<m'+1 by omega)
    have u : S.Uses (mult c₁ (m'-n-1)) d :=
      S.via (S.add (S.mult_mem f.hk.1 (v-s-1)) (S.mult_mem f.hj.1 (k-φ-r-1))) (by omega)
    exact cx'.2 (sgc d f.hk u).symm

/-- E86 count_final §2 + E87 combine: LastCase114 reduces to the three shapes
W = μ x, W = μ a₁ and U(W) = {a₁,b₁}. -/
theorem finReduce115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (hX : ∀ a₁ b₁ c₁, S.Shape115 g a b c x d A a₁ b₁ c₁ → S.Single (S.F-A+d) x → False)
    (hA : ∀ a₁ b₁ c₁, S.Shape115 g a b c x d A a₁ b₁ c₁ → S.Single (S.F-A+d) a₁ → False)
    (hAB : ∀ a₁ b₁ c₁, S.Shape115 g a b c x d A a₁ b₁ c₁ → S.Both a₁ b₁ (S.F-A+d) → False) :
    False := by
  have f := L4.toStage113.toTriad113
  obtain ⟨a₁,b₁,c₁,Q⟩ := S.shape115 t L4
  have nc := S.fin2c115 t Q
  rcases L4.toStage113.shape with ⟨y,ay,yd,sg⟩|⟨i,j,mi,mj,ij,bW,_,_⟩
  · rcases S.rowsOuter115 f Q.ma Q.mb Q.mc (Ne.symm Q.ab) (Ne.symm Q.ac) Q.bc ay
      with e|e|e|e|e
    · rw [e] at sg;exact hA a₁ b₁ c₁ Q sg
    · rw [e] at sg;exact S.fin2b115 t Q sg
    · rw [e] at sg;exact nc (S.singlePos115 L4.pos.1 L4.pos.2.1 sg)
    · rw [e] at sg;exact hX a₁ b₁ c₁ Q sg
    · exact yd e
  · have ui : S.Uses (S.F-A+d) i := (bW i (S.rowAtom114 f mi)).mpr (by simp)
    have uj : S.Uses (S.F-A+d) j := (bW j (S.rowAtom114 f mj)).mpr (by simp)
    have ic : i≠c₁ := fun e => nc (e ▸ ui)
    have jc : j≠c₁ := fun e => nc (e ▸ uj)
    rcases cover115 (S.rowsNd115 f) Q.mc Q.ma Q.mb Q.ac Q.bc Q.ab mi
      with e1|e1|e1
    · exact (ic e1).elim
    · rcases cover115 (S.rowsNd115 f) Q.mc Q.ma Q.mb Q.ac Q.bc Q.ab mj
        with e2|e2|e2
      · exact (jc e2).elim
      · exact (ij (e1.trans e2.symm)).elim
      · subst e1;subst e2;exact hAB i j c₁ Q bW
    · rcases cover115 (S.rowsNd115 f) Q.mc Q.ma Q.mb Q.ac Q.bc Q.ab mj
        with e2|e2|e2
      · exact (jc e2).elim
      · subst e1;subst e2
        apply hAB j i c₁ Q
        intro w aw
        rw [bW w aw]
        simp [or_comm]
      · exact (ij (e1.trans e2.symm)).elim

end
end P20.NS
