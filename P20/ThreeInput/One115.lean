module

public import P20.ThreeInput.DPath115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s o : Int}

theorem rowsNd115 (f : S.Triad113 a b c x d A) : a≠b ∧ a≠c ∧ b≠c := by
  have nd := S.sub3_114 f
  simp at nd
  exact ⟨nd.1.1,nd.1.2,nd.2⟩

/-- Three edges among three distinct rows give all three edges in the order a,b,c. -/
theorem allPairs115 (f : S.Triad113 a b c x d A)
    (mh : Row115 a b c h) (mi : Row115 a b c i) (mj : Row115 a b c j)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (e1 : S.Together v h i) (e2 : S.Together v h j) (e3 : S.Together v i j)
    {s t : Int} (ms : Row115 a b c s) (mt : Row115 a b c t) (st : s≠t) :
    S.Together v s t := by
  have nd := S.rowsNd115 f
  rcases cover115 nd mh mi mj (Ne.symm hi) (Ne.symm hj) ij ms with es|es|es <;>
  rcases cover115 nd mh mi mj (Ne.symm hi) (Ne.symm hj) ij mt with et|et|et <;>
  rw [es,et] <;> rw [es,et] at st
  all_goals first
    | exact (st rfl).elim
    | exact e1 | exact e2 | exact e3
    | exact S.togSymm115 e1 | exact S.togSymm115 e2 | exact S.togSymm115 e3

/-- E86: at most one edge on the x side (no triangle, no two-edge path). -/
theorem oneX115 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (mh : Row115 a b c h) (mi : Row115 a b c i) (mj : Row115 a b c j)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (thi : S.Together (A+x) h i) (thj : S.Together (A+x) h j) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  by_cases tij : S.Together (A+x) i j
  · have nd := S.rowsNd115 f
    exact S.triX115 t vis nc f n
      (S.allPairs115 f mh mi mj hi hj ij thi thj tij (.inl rfl) (.inr (.inl rfl)) nd.1)
      (S.allPairs115 f mh mi mj hi hj ij thi thj tij (.inr (.inl rfl)) (.inr (.inr rfl)) nd.2.2)
      (S.allPairs115 f mh mi mj hi hj ij thi thj tij (.inl rfl) (.inr (.inr rfl)) nd.2.1)
  · exact S.xpath115 t vis nc f n mh mi mj hi hj ij thi thj tij

/-- E86: at most one edge on the d side. -/
theorem oneD115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (mh : Row115 a b c h) (mi : Row115 a b c i) (mj : Row115 a b c j)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (thi : S.Together (A+d) h i) (thj : S.Together (A+d) h j) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have f := L4.toStage113.toTriad113
  by_cases tij : S.Together (A+d) i j
  · have nd := S.rowsNd115 f
    exact S.triD115 t vis nc L4.toStage113 L4.col
      (S.allPairs115 f mh mi mj hi hj ij thi thj tij (.inl rfl) (.inr (.inl rfl)) nd.1)
      (S.allPairs115 f mh mi mj hi hj ij thi thj tij (.inr (.inl rfl)) (.inr (.inr rfl)) nd.2.2)
      (S.allPairs115 f mh mi mj hi hj ij thi thj tij (.inl rfl) (.inr (.inr rfl)) nd.2.1)
  · exact S.dpath115 t L4 mh mi mj hi hj ij thi thj tij

/-- Two distinct edges on one side share a vertex; so two edges on a side coincide. -/
theorem sameEdge115 (f : S.Triad113 a b c x d A)
    (oneE : ∀ h i j, Row115 a b c h → Row115 a b c i → Row115 a b c j → h≠i → h≠j → i≠j →
      S.Together v h i → S.Together v h j → False)
    {s t s' t' : Int} (ms : Row115 a b c s) (mt : Row115 a b c t) (ms' : Row115 a b c s')
    (mt' : Row115 a b c t') (st : s≠t) (st' : s'≠t')
    (e1 : S.Together v s t) (e2 : S.Together v s' t') :
    (s'=s ∧ t'=t) ∨ (s'=t ∧ t'=s) := by
  have nd := S.rowsNd115 f
  obtain ⟨w,mw,ws,wt⟩ := third114 (by simp [nd.1,nd.2.1,nd.2.2]) ms mt (Ne.symm st)
  have sw := Ne.symm ws
  have tw := Ne.symm wt
  rcases cover115 nd mw ms mt sw tw st ms' with a1|a1|a1 <;>
  rcases cover115 nd mw ms mt sw tw st mt' with a2|a2|a2
  · exact ((st' (a1.trans a2.symm))).elim
  · rw [a1,a2] at e2
    exact (oneE s w t ms mw mt sw st wt (S.togSymm115 e2) e1).elim
  · rw [a1,a2] at e2
    exact (oneE t w s mt mw ms tw (Ne.symm st) ws (S.togSymm115 e2) (S.togSymm115 e1)).elim
  · rw [a1,a2] at e2
    exact (oneE s w t ms mw mt sw st wt e2 e1).elim
  · exact ((st' (a1.trans a2.symm))).elim
  · exact .inl ⟨a1,a2⟩
  · rw [a1,a2] at e2
    exact (oneE t w s mt mw ms tw (Ne.symm st) ws e2 (S.togSymm115 e1)).elim
  · exact .inr ⟨a1,a2⟩
  · exact ((st' (a1.trans a2.symm))).elim

/-- A two-supported W forces a heavy return F-(A-t)+d for some row t (E86 count §3). -/
theorem wHeavy115 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A)
    {s s' : Int} (ms : Row115 a b c s) (ms' : Row115 a b c s') (ss : s≠s')
    (bW : S.Both s s' (S.F-A+d)) : ∃ t0, Row115 a b c t0 ∧ 3≤S.occ g (S.F-(A-t0)+d) := by
  have nd := S.sub3_114 f
  obtain ⟨t0,mt0,t0s,t0s'⟩ := third114 nd ms ms' (Ne.symm ss)
  obtain ⟨mW,_,_⟩ := S.common113 t f
  have at0 := S.rowAtom114 f mt0
  have uWs : S.Uses (S.F-A+d) s := (bW s (S.rowAtom114 f ms)).mpr (by simp)
  have uWs' : S.Uses (S.F-A+d) s' := (bW s' (S.rowAtom114 f ms')).mpr (by simp)
  refine ⟨t0,mt0,?_⟩
  rw [show S.F-(A-t0)+d=S.F-A+d+t0 by omega]
  exact S.occThree113 t (S.rowAtom114 f ms) (S.rowAtom114 f ms') at0
    (S.usesMore uWs (S.via at0.1 (by omega))) (S.usesMore uWs' (S.via at0.1 (by omega)))
    (S.via mW (by omega)) ss (Ne.symm t0s') (Ne.symm t0s)

/-- Two different row colours of the triple column cannot both own two exclusive columns. -/
theorem twoTwo115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) {p q : Int} (ne : q≠p) (co : q≠S.F-p)
    (hp : 2≤num g (S.exclusive113 p)) (hq : 2≤num g (S.exclusive113 q)) : False := by
  have ah := f.ha
  have ei := S.triEntry113 f f.ha (.inl rfl)
  have ni : S.inp g (A-a+a)=3 := by simpa using n
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ei,ni⟩
  obtain ⟨u₁,u₂,e1,e2,n12⟩ := S.twoExcl115 hp t.nd
  obtain ⟨w₁,w₂,e3,e4,n34⟩ := S.twoExcl115 hq t.nd
  obtain ⟨u,mu,ux,_,nu1,nu2⟩ := S.fourth114 t vis nc tri p q
  have nx (y : Int) (r : Int) (e : S.exclusive113 r y) : x≠y := fun h =>
    S.notExclusive113 t tri _ (h ▸ e)
  exact S.sixCols115 t f.hj e1.1 e2.1 e3.1 e4.1 ((t.atoms u).mp mu)
    (nx _ _ e1) (nx _ _ e2) (nx _ _ e3) (nx _ _ e4) (Ne.symm ux) n12
    (S.disCol115 e1 e3 ne co) (S.disCol115 e1 e4 ne co) (nu1 _ e1)
    (S.disCol115 e2 e3 ne co) (S.disCol115 e2 e4 ne co) (nu1 _ e2) n34 (nu2 _ e3) (nu2 _ e4)

/-- A colour with a mixed-to-mixed input owns an exclusive column. -/
theorem mmCol115 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) {u w : Int}
    (mu : u∈g) (mw : w∈g) (m : S.mm115 p u w) : ∃ y, S.exclusive113 p y := by
  obtain ⟨A1,A2⟩ := S.orbitMM115 t nc hp
  have one := S.mmOne115 t.nd mu mw m
  have nn (q : Int) : 0≤S.surplus113 g q := by
    unfold surplus113
    have u := totLe (l:=g) (w:=fun _ => 0) (v:=fun k => max 0 (S.val113 g q k-4))
      (fun _ _ => by omega)
    rw [totConst,Int.zero_mul] at u
    exact u
  have pos : 1≤num g (S.exclusive113 p) := by
    by_cases mid : p=S.F-p
    · have := A2 mid
      have two := S.mmCountTwo115 t mid mu mw m
      have := nn p
      omega
    · have := A1 mid
      have := nn p
      have := nn (S.F-p)
      omega
  obtain ⟨y,_,ey⟩ := (numPos (w:=S.exclusive113 p) t.nd).mp (by omega)
  exact ⟨y,ey⟩

/-- E86 count_one §2: if W and Y_sr both use the third row t₀, the critical multiple of s is
(k-φ)x + t₀, and s is not isolated on the d side. -/
theorem crit2_115 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A) {k : Nat}
    (eA : A=mult x k) (cx : S.Critical x (k+1))
    {t₀ : Int} (mt : Row115 a b c t₀) (ms : Row115 a b c s) (mr : Row115 a b c r)
    (ts : t₀≠s) (tr : t₀≠r) (sr : s≠r)
    (uW : S.Uses (S.F-A+d) t₀) (uY : S.Uses (S.F-A+s+r) t₀) : ¬S.isoD115 A x d s := by
  have as := S.rowAtom114 f ms
  have at0 := S.rowAtom114 f mt
  have rs := (f.rows s as).mpr ms
  obtain ⟨tx,td⟩ := S.outside114 f mt
  obtain ⟨sx,sd⟩ := S.outside114 f ms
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
  have ge := S.critLe115 cr at0 ts (S.via (S.mult_mem f.hj.1 (k-φ)) (by omega) :
    S.Uses (mult s (m+1)) t₀)
  have eqα : α-1+1=m+1 := by
    apply Classical.byContradiction
    intro ne
    apply S.twinX115 f ms cr
    intro w hw uw
    have sp2 := mult_split s (α-1+1) (m-(α-1+1))
    rw [show α-1+1+(m-(α-1+1))=m by omega] at sp2
    exact only w hw (S.usesOf115 (show A-s+t₀=(mult s (m-(α-1+1))+mult x φ)+mult s (α-1+1)
      by omega) (S.add (S.mult_mem as.1 _) (S.mult_mem f.hj.1 φ)) uw)
  intro iso
  obtain ⟨m',θ,θk,cr',eq'⟩ := S.dIso115 f eA cx ms iso
  have := S.criticalUnique cr' cr
  rw [this,eqα] at eq'
  have sp3 := mult_split x θ (k-θ)
  rw [show θ+(k-θ)=k by omega] at sp3
  by_cases h1 : θ≤φ
  · have sp4 := mult_split x (k-φ) (φ-θ)
    rw [show k-φ+(φ-θ)=k-θ by omega] at sp4
    have := S.atomOnly at0 d f.hk (S.via (S.mult_mem f.hj.1 (φ-θ)) (by omega))
    exact td this.symm
  · have sp4 := mult_split x (k-θ) (θ-φ)
    rw [show k-θ+(θ-φ)=k-φ by omega] at sp4
    have := S.atomOnly f.hk t₀ at0 (S.via (S.mult_mem f.hj.1 (θ-φ)) (by omega))
    exact td this

theorem sameCol115 (hz : S.Atom z) {q k q' k' : Int} (e : S.Entry q k z) (e' : S.Entry q' k' z) :
    q+k=q'+k' := by
  obtain ⟨_,_,n,c,w⟩ := (S.entryIff hz).mp e
  obtain ⟨_,_,n',c',w'⟩ := (S.entryIff hz).mp e'
  rw [w,w',Nat.succ.inj (S.criticalUnique c c')]

theorem inpThree115 (t : S.LargeAS l g) {k₁ k₂ k₃ V : Int} (a1 : S.Atom k₁) (a2 : S.Atom k₂)
    (a3 : S.Atom k₃) (p1 : S.P (V-k₁)) (p2 : S.P (V-k₂)) (p3 : S.P (V-k₃))
    (n12 : k₁≠k₂) (n23 : k₂≠k₃) (n13 : k₁≠k₃) : 3≤S.inp g V := by
  obtain ⟨L,_,m,e⟩ := selectNum t.nd (fun h => S.P (V-h))
  have le := subLength [k₁,k₂,k₃] L (by simp [n12,n23,n13]) (by
    intro i mi
    apply (m i).mpr
    simp at mi
    rcases mi with h|h|h <;> subst i
    · exact ⟨(t.atoms _).mpr a1,p1⟩
    · exact ⟨(t.atoms _).mpr a2,p2⟩
    exact ⟨(t.atoms _).mpr a3,p3⟩)
  simp at le
  unfold inp;omega

/-- Setup of the exception (1) of E86 count_one: R = A+o-s-t and F-R are pseudo-Frobenius. -/
theorem excSetup115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (ms : Row115 a b c s) (mt : Row115 a b c r) (sr : s≠r) (dc : A-r≠S.F-(A-s))
    (ne : ¬S.Together (A+o) s r) (nu : ¬S.Uses (S.F-A+s+r) o) :
    S.P (A+o-s-r) ∧ S.P (S.F-(A+o-s-r)) ∧
    ∀ q k, q+k=S.F-A+s+r → ¬S.pureReturn q k := by
  have hR : S.P (A+o-s-r) := by
    have nm : ¬S.mem (S.F-(A+o-s-r)) := fun m => nu (S.via m (by omega))
    refine ⟨t.asym _ ne nm,fun e => nm (by rw [e,Int.sub_self];exact S.zero)⟩
  refine ⟨hR,S.reflect t.asym hR,?_⟩
  intro q k e pr
  have f := L4.toStage113.toTriad113
  have occ2 := L4.toStage113.mirror s r (S.rowAtom114 f ms) (S.rowAtom114 f mt) ms mt sr dc
  obtain ⟨z,hz,sg⟩ := pr
  have := S.occSingle115 (g:=g) t sg
  rw [e] at this
  omega

theorem outerRow115 (f : S.Triad113 a b c x d A) (go : o=x ∨ o=d) (ms : Row115 a b c s) :
    S.Atom o ∧ o≠s := by
  obtain ⟨sx,sd⟩ := S.outside114 f ms
  rcases go with e|e
  · rw [e];exact ⟨f.hj,Ne.symm sx⟩
  · rw [e];exact ⟨f.hk,Ne.symm sd⟩

/-- Exception (1), both returns mixed: two row colours would own two exclusive columns each. -/
theorem excMixed115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (ms : Row115 a b c s) (mt : Row115 a b c r) (sr : s≠r) (dc : A-r≠S.F-(A-s))
    (go : o=x ∨ o=d) (ne : ¬S.Together (A+o) s r) (nu : ¬S.Uses (S.F-A+s+r) o)
    (ps : ¬S.pureReturn (A-s) o) (pt : ¬S.pureReturn (A-r) o) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have f := L4.toStage113.toTriad113
  have n := L4.toStage113.count
  obtain ⟨hR,_,npY⟩ := S.excSetup115 t L4 ms mt sr dc ne nu
  have as := S.rowAtom114 f ms
  have ar := S.rowAtom114 f mt
  obtain ⟨ao,os⟩ := S.outerRow115 f go ms
  have or' := (S.outerRow115 f go mt).2
  have og := (t.atoms o).mpr ao
  have m1 : S.mm115 (A-s) o r := ⟨or',by rw [show A-s+o-r=A+o-s-r by omega];exact hR,ps,
    npY _ _ (by omega)⟩
  have m2 : S.mm115 (A-r) o s := ⟨os,by rw [show A-r+o-s=A+o-s-r by omega];exact hR,pt,
    npY _ _ (by omega)⟩
  have x1 := S.mmExcl115 t vis nc f.hj (S.triEntry113 f as ms) (by simpa using n) og
    ((t.atoms r).mpr ar) m1
  have x2 := S.mmExcl115 t vis nc f.hj (S.triEntry113 f ar mt) (by simpa using n) og
    ((t.atoms s).mpr as) m2
  exact S.twoTwo115 t vis nc f n (fun e => sr (by omega)) dc x1 x2

set_option maxHeartbeats 1000000 in
/-- Exception (1), one return pure and one mixed: too many columns. -/
theorem excOne115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (ms : Row115 a b c s) (mt : Row115 a b c r) (sr : s≠r) (dc : A-r≠S.F-(A-s))
    (go : o=x ∨ o=d) (ne : ¬S.Together (A+o) s r) (nu : ¬S.Uses (S.F-A+s+r) o)
    (ps : S.pureReturn (A-s) o) (pt : ¬S.pureReturn (A-r) o) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have f := L4.toStage113.toTriad113
  have n := L4.toStage113.count
  obtain ⟨hR,_,npY⟩ := S.excSetup115 t L4 ms mt sr dc ne nu
  have as := S.rowAtom114 f ms
  have ar := S.rowAtom114 f mt
  have rs := (f.rows s as).mpr ms
  have rr := (f.rows r ar).mpr mt
  obtain ⟨ao,os⟩ := S.outerRow115 f go ms
  have or' := (S.outerRow115 f go mt).2
  have og := (t.atoms o).mpr ao
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  have ei := S.triEntry113 f as ms
  have ni : S.inp g (A-s+s)=3 := by simpa using n
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ei,ni⟩
  have nx (y : Int) (p' : Int) (e : S.exclusive113 p' y) : x≠y := fun h =>
    S.notExclusive113 t tri _ (h ▸ e)
  -- the column z₁ of the pure return
  obtain ⟨z₁,az₁,sg₁⟩ := ps
  have e₁ : S.Entry (A-s) o z₁ := ⟨rs,ao,sg₁⟩
  have eR : S.Entry (A+o-s-r) r z₁ := ⟨hR,ar,by rw [show A+o-s-r+r=A-s+o by omega];exact sg₁⟩
  have z₁x : x≠z₁ := by
    intro e
    rw [← e] at e₁
    have := S.colValue114 f.hj cx e₁
    exact os (by omega)
  have Rs1 : A+o-s-r≠A-s := fun e => or' (by omega)
  have Rs2 : A+o-s-r≠S.F-(A-s) := fun e => npY (A-s) o (by omega) ⟨z₁,az₁,sg₁⟩
  have nonEx (p' y : Int) (e : S.exclusive113 p' y) : y≠z₁ := by
    intro h
    rw [h] at e
    rcases e.2.2 _ _ e₁ with a1|a1 <;> rcases e.2.2 _ _ eR with a2|a2
    · exact Rs1 (by omega)
    · exact Rs2 (by omega)
    · exact Rs2 (by omega)
    · exact Rs1 (by omega)
  -- the colour of p_r owns two exclusive columns, the colour of R one
  have m2 : S.mm115 (A-r) o s := ⟨os,by rw [show A-r+o-s=A+o-s-r by omega];exact hR,pt,
    npY _ _ (by omega)⟩
  have x2 := S.mmExcl115 t vis nc f.hj (S.triEntry113 f ar mt) (by simpa using n) og
    ((t.atoms s).mpr as) m2
  obtain ⟨u₁,u₂,e1,e2,n12⟩ := S.twoExcl115 x2 t.nd
  obtain ⟨ys,eys,ysx⟩ := S.rowExcl115 t nc f n ms
  have mR : S.mm115 (A+o-s-r) s o := ⟨Ne.symm os,
    by rw [show A+o-s-r+s-o=A-r by omega];exact rr,
    fun h => pt (by
      obtain ⟨z,hz,sg⟩ := h
      exact ⟨z,hz,by rw [show A-r+o=A+o-s-r+s by omega];exact sg⟩),
    npY _ _ (by omega)⟩
  obtain ⟨yR,eyR⟩ := S.mmCol115 t nc hR ((t.atoms s).mpr as) og mR
  have dsr : A-r≠A-s := fun e => sr (by omega)
  have base := fun (y₆ : Int) (a6 : S.Atom y₆) (n16 : x≠y₆) (n26 : z₁≠y₆) (n36 : u₁≠y₆)
      (n46 : u₂≠y₆) (n56 : ys≠y₆) => S.sixCols115 t f.hj az₁ e1.1 e2.1 eys.1 a6 z₁x
    (nx _ _ e1) (nx _ _ e2) (nx _ _ eys) n16 (Ne.symm (nonEx _ _ e1)) (Ne.symm (nonEx _ _ e2))
    (Ne.symm (nonEx _ _ eys)) n26 n12 (S.disCol115 e1 eys (Ne.symm dsr) (fun e => dc (by omega)))
    n36 (S.disCol115 e2 eys (Ne.symm dsr) (fun e => dc (by omega))) n46 n56
  have nd := S.sub3_114 f
  obtain ⟨h₀,mh₀,h₀s,h₀r⟩ := third114 nd ms mt (Ne.symm sr)
  by_cases h3 : A-h₀≠S.F-(A-s) ∧ A-h₀≠S.F-(A-r)
  · obtain ⟨yh,eyh,_⟩ := S.rowExcl115 t nc f n mh₀
    exact base yh eyh.1 (nx _ _ eyh) (Ne.symm (nonEx _ _ eyh))
      (S.disCol115 e1 eyh (fun e => h₀r (by omega)) h3.2)
      (S.disCol115 e2 eyh (fun e => h₀r (by omega)) h3.2)
      (S.disCol115 eys eyh (fun e => h₀s (by omega)) h3.1)
  have inJ : ∀ q, (q=A-s ∨ q=S.F-(A-s) ∨ q=A-r ∨ q=S.F-(A-r)) → ∀ k, S.P (A-k) →
      (q=A-k → q=A-s ∨ q=S.F-(A-s) ∨ q=A-r ∨ q=S.F-(A-r)) := fun q h _ _ _ => h
  clear inJ
  by_cases cR : A+o-s-r=S.F-(A-r)
  · -- a colour outside J lives only in the column z₁, so R is outside J
    obtain ⟨r0,mr0,h1,h2,h3',h4⟩ := S.apart113 t (A-s) (A-r)
    have hr0 := (t.complete.2 r0).mp mr0
    obtain ⟨z,mz,q,k',hq,eq⟩ := S.visible113 t vis hr0
    have az := (t.atoms z).mp mz
    have q1 : q≠A-s := by rcases hq with e|e <;> omega
    have q2 : q≠S.F-(A-s) := by rcases hq with e|e <;> omega
    have q3 : q≠A-r := by rcases hq with e|e <;> omega
    have q4 : q≠S.F-(A-r) := by rcases hq with e|e <;> omega
    have zx : x≠z := by
      intro e
      rw [← e] at eq
      have v := S.colValue114 f.hj cx eq
      have rk := (f.rows k' eq.2.1).mp (by rw [show A-k'=q by omega];exact eq.1)
      rcases cover115 (S.rowsNd115 f) mh₀ ms mt (Ne.symm h₀s) (Ne.symm h₀r) sr rk with e|e|e
      · rw [e] at v
        have : q=A-h₀ := by omega
        by_cases c1 : A-h₀=S.F-(A-s)
        · exact q2 (by omega)
        · by_cases c2 : A-h₀=S.F-(A-r)
          · exact q4 (by omega)
          · exact (h3 ⟨c1,c2⟩).elim
      · exact q1 (by omega)
      · exact q3 (by omega)
    have zu (p' y : Int) (e : S.exclusive113 p' y) (h1 : q≠p') (h2 : q≠S.F-p') : y≠z := by
      intro h
      rw [h] at e
      rcases e.2.2 _ _ eq with a|a
      · exact h1 a
      · exact h2 a
    by_cases zz : z=z₁
    · rw [zz] at eq
      have v := S.sameCol115 az₁ eq e₁
      by_cases ko : k'=o
      · exact q1 (by omega)
      by_cases kr : k'=r
      · exact q4 (by omega)
      have i3 := S.inpThree115 t ao ar eq.2.1 (by rw [show A-s+o-o=A-s by omega];exact rs)
        (by rw [show A-s+o-r=A+o-s-r by omega];exact hR)
        (by rw [show A-s+o-k'=q by omega];exact eq.1) or' (Ne.symm kr) (Ne.symm ko)
      have i3' := S.threeInputs113 t nc az₁ e₁
      have tri₁ : S.Triple113 g z₁ := ⟨az₁,_,_,e₁,by omega⟩
      exact z₁x (S.only113 t nc tri tri₁)
    · exact base z az zx (Ne.symm zz) (zu _ _ e1 q3 q4) (zu _ _ e2 q3 q4) (zu _ _ eys q1 q2)
  · exact base yR eyR.1 (nx _ _ eyR) (Ne.symm (nonEx _ _ eyR))
      (S.disCol115 e1 eyR (fun e => or' (by omega)) cR)
      (S.disCol115 e2 eyR (fun e => or' (by omega)) cR)
      (S.disCol115 eys eyR Rs1 Rs2)

theorem posUses115 (hv : S.mem v) (pv : 0<v) : ∃ w, S.Atom w ∧ S.Uses v w := by
  obtain ⟨w,hw⟩ := S.factor hv
  cases w with
  | nil => have := hw.2;simp at this;omega
  | cons b w =>
    exact ⟨b,hw.1 b (by simp),(S.fullSupport (hw.1 b (by simp))).mpr ⟨_,hw,by simp⟩⟩

set_option maxHeartbeats 2000000 in
/-- Counting in the both-pure case of the exception (1): the five columns x, z₁, z₂, y_s, y_r. -/
theorem excCount115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (ms : Row115 a b c s) (mt : Row115 a b c r) (sr : s≠r) (dc : A-r≠S.F-(A-s))
    (go : o=x ∨ o=d) (ne : ¬S.Together (A+o) s r) (nu : ¬S.Uses (S.F-A+s+r) o)
    {z₁ z₂ : Int} (az₁ : S.Atom z₁) (sg₁ : S.Single (A-s+o) z₁)
    (az₂ : S.Atom z₂) (sg₂ : S.Single (A-r+o) z₂) :
    (∀ w, S.Atom w → ∃ q k, S.Entry q k w) ∧
    (∀ p', (p'=A-s ∨ p'=S.F-(A-s) ∨ p'=A-r ∨ p'=S.F-(A-r)) → ¬2≤num g (S.exclusive113 p')) ∧
    (∀ h₀, Row115 a b c h₀ → h₀≠s → h₀≠r → A-h₀=S.F-(A-s) ∨ A-h₀=S.F-(A-r)) := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have f := L4.toStage113.toTriad113
  have n := L4.toStage113.count
  obtain ⟨hR,_,npY⟩ := S.excSetup115 t L4 ms mt sr dc ne nu
  have as := S.rowAtom114 f ms
  have ar := S.rowAtom114 f mt
  have rs := (f.rows s as).mpr ms
  have rr := (f.rows r ar).mpr mt
  obtain ⟨ao,os⟩ := S.outerRow115 f go ms
  have or' := (S.outerRow115 f go mt).2
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  have ei := S.triEntry113 f as ms
  have ni : S.inp g (A-s+s)=3 := by simpa using n
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ei,ni⟩
  have nx (y : Int) (p' : Int) (e : S.exclusive113 p' y) : x≠y := fun h =>
    S.notExclusive113 t tri _ (h ▸ e)
  have e₁ : S.Entry (A-s) o z₁ := ⟨rs,ao,sg₁⟩
  have eR₁ : S.Entry (A+o-s-r) r z₁ := ⟨hR,ar,by rw [show A+o-s-r+r=A-s+o by omega];exact sg₁⟩
  have e₂ : S.Entry (A-r) o z₂ := ⟨rr,ao,sg₂⟩
  have eR₂ : S.Entry (A+o-s-r) s z₂ := ⟨hR,as,by rw [show A+o-s-r+s=A-r+o by omega];exact sg₂⟩
  have zx (z : Int) (q : Int) (e : S.Entry q o z) (hq : S.P q) (hq' : q≠A-o) : x≠z := by
    intro h
    rw [← h] at e
    have := S.colValue114 f.hj cx e
    exact hq' (by omega)
  have z₁x := zx z₁ _ e₁ rs (fun e => os (by omega))
  have z₂x := zx z₂ _ e₂ rr (fun e => or' (by omega))
  have z12 : z₁≠z₂ := by
    intro h
    rw [← h] at e₂
    have := S.sameCol115 az₁ e₁ e₂
    exact sr (by omega)
  have nonEx (z q₁ k₁ q₂ k₂ : Int) (e1 : S.Entry q₁ k₁ z) (e2 : S.Entry q₂ k₂ z)
      (h1 : q₂≠q₁) (h2 : q₂≠S.F-q₁) (p' y : Int) (ey : S.exclusive113 p' y) : y≠z := by
    intro h
    rw [h] at ey
    rcases ey.2.2 _ _ e1 with a1|a1 <;> rcases ey.2.2 _ _ e2 with a2|a2
    · exact h1 (by omega)
    · exact h2 (by omega)
    · exact h2 (by omega)
    · exact h1 (by omega)
  have n1 := nonEx z₁ _ _ _ _ e₁ eR₁ (fun e => or' (by omega))
    (fun e => npY (A-s) o (by omega) ⟨z₁,az₁,sg₁⟩)
  have n2 := nonEx z₂ _ _ _ _ e₂ eR₂ (fun e => os (by omega))
    (fun e => npY (A-r) o (by omega) ⟨z₂,az₂,sg₂⟩)
  obtain ⟨ys,eys,_⟩ := S.rowExcl115 t nc f n ms
  obtain ⟨yr,eyr,_⟩ := S.rowExcl115 t nc f n mt
  have dsr : A-r≠A-s := fun e => sr (by omega)
  have syr := S.disCol115 eys eyr dsr dc
  have six (w : Int) (aw : S.Atom w) (a1 : x≠w) (a2 : z₁≠w) (a3 : z₂≠w) (a4 : ys≠w)
      (a5 : yr≠w) : False :=
    S.sixCols115 t f.hj az₁ az₂ eys.1 eyr.1 aw z₁x z₂x (nx _ _ eys) (nx _ _ eyr) a1 z12
      (Ne.symm (n1 _ _ eys)) (Ne.symm (n1 _ _ eyr)) a2 (Ne.symm (n2 _ _ eys))
      (Ne.symm (n2 _ _ eyr)) a3 syr a4 a5
  refine ⟨?_,?_,?_⟩
  · intro w aw
    by_cases a1 : x=w
    · rw [← a1];exact ⟨_,_,ei⟩
    by_cases a2 : z₁=w
    · rw [← a2];exact ⟨_,_,e₁⟩
    by_cases a3 : z₂=w
    · rw [← a3];exact ⟨_,_,e₂⟩
    by_cases a4 : ys=w
    · rw [← a4];obtain ⟨q,k,_,e⟩ := eys.2.1;exact ⟨q,k,e⟩
    by_cases a5 : yr=w
    · rw [← a5];obtain ⟨q,k,_,e⟩ := eyr.2.1;exact ⟨q,k,e⟩
    exact (six w aw a1 a2 a3 a4 a5).elim
  · intro p' hp' two
    obtain ⟨u₁,u₂,e1,e2,n12⟩ := S.twoExcl115 two t.nd
    have cs : p'=A-s ∨ p'=S.F-(A-s) → False := by
      intro c
      have d1 : p'≠A-r := by rcases c with c|c <;> omega
      have d2 : p'≠S.F-(A-r) := by rcases c with c|c <;> omega
      exact S.sixCols115 t f.hj az₁ az₂ eyr.1 e1.1 e2.1 z₁x z₂x (nx _ _ eyr) (nx _ _ e1)
        (nx _ _ e2) z12 (Ne.symm (n1 _ _ eyr)) (Ne.symm (n1 _ _ e1)) (Ne.symm (n1 _ _ e2))
        (Ne.symm (n2 _ _ eyr)) (Ne.symm (n2 _ _ e1)) (Ne.symm (n2 _ _ e2))
        (S.disCol115 eyr e1 d1 d2) (S.disCol115 eyr e2 d1 d2) n12
    have cr : p'=A-r ∨ p'=S.F-(A-r) → False := by
      intro c
      have d1 : p'≠A-s := by rcases c with c|c <;> omega
      have d2 : p'≠S.F-(A-s) := by rcases c with c|c <;> omega
      exact S.sixCols115 t f.hj az₁ az₂ eys.1 e1.1 e2.1 z₁x z₂x (nx _ _ eys) (nx _ _ e1)
        (nx _ _ e2) z12 (Ne.symm (n1 _ _ eys)) (Ne.symm (n1 _ _ e1)) (Ne.symm (n1 _ _ e2))
        (Ne.symm (n2 _ _ eys)) (Ne.symm (n2 _ _ e1)) (Ne.symm (n2 _ _ e2))
        (S.disCol115 eys e1 d1 d2) (S.disCol115 eys e2 d1 d2) n12
    rcases hp' with c|c|c|c
    · exact cs (.inl c)
    · exact cs (.inr c)
    · exact cr (.inl c)
    · exact cr (.inr c)
  · intro h₀ mh₀ h₀s h₀r
    apply Classical.byContradiction
    intro c
    have c1 : A-h₀≠S.F-(A-s) := fun e => c (.inl e)
    have c2 : A-h₀≠S.F-(A-r) := fun e => c (.inr e)
    obtain ⟨yh,eyh,_⟩ := S.rowExcl115 t nc f n mh₀
    exact six yh eyh.1 (nx _ _ eyh) (Ne.symm (n1 _ _ eyh)) (Ne.symm (n2 _ _ eyh))
      (S.disCol115 eys eyh (fun e => h₀s (by omega)) c1)
      (S.disCol115 eyr eyh (fun e => h₀r (by omega)) c2)
