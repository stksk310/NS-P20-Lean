module

public import P20.ThreeInput.XPath115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s : Int}

theorem critTwo115 (hy : S.Atom y) {m : Nat} (cr : S.Critical y m) : 2≤m := by
  have mp := cr.1.1
  apply Classical.byContradiction
  intro lt
  have e1 : m=1 := by omega
  obtain ⟨_,w,hw,nw⟩ := cr.1
  cases w with
  | nil =>
    have := hw.2;rw [List.sum_nil,e1] at this;simp [mult,line] at this;have := hy.2.1;omega
  | cons b w =>
    have hb := hw.1 b (by simp)
    have ub : S.Uses (mult y m) b := (S.fullSupport hb).mpr ⟨_,hw,by simp⟩
    rw [e1] at ub
    have := S.atomOnly hy b hb (by simpa [mult,line] using ub)
    exact nw (by simp [this])

/-- A row whose critical multiple lives on the row and x only is impossible: the column x
would then be the column of that row alone. -/
theorem twinX115 (f : S.Triad113 a b c x d A) (mt : Row115 a b c y) {m : Nat}
    (cry : S.Critical y (m+1))
    (only : ∀ w, S.Atom w → S.Uses (mult y (m+1)) w → w=y ∨ w=x) : False := by
  have ay := S.rowAtom114 f mt
  obtain ⟨r,crx,eq⟩ := S.twoCrit114 ay f.hj (S.rowOut115 f mt).1 cry only
  obtain ⟨s',ms,st,_⟩ := S.otherRow114 f y
  have as := S.rowAtom114 f ms
  exact st (S.colTwin114 f.hj only crx eq (S.triEntry113 f as ms)).1

/-- A pure power of a row atom below its critical multiple is never a reflection F-A+s+s'. -/
theorem pureY115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (ms : Row115 a b c s) (ms' : Row115 a b c r) (ss : s≠r)
    (hy : S.Atom y) (yx : y≠x) {m : Nat} (pm : 0<m) (sg : S.Single (mult y m) y)
    (e : mult y m=S.F-A+s+r) : False := by
  have as := S.rowAtom114 f ms
  have ar := S.rowAtom114 f ms'
  have rr := (f.rows r ar).mpr ms'
  by_cases same : A-r=S.F-(A-s)
  · have eA : mult y m=A := by omega
    have uy := S.usesPow hy pm
    rw [eA] at uy
    exact yx (f.pure y hy uy)
  · have two := S.mirrorTwo113 t vis nc f.hj (S.triEntry113 f as ms) (by simpa using n) ar ss
      (by rw [show A-s+s-r=A-r by omega];exact rr) (by intro e;apply same;omega)
    have one := S.occSingle115 (g:=g) t sg
    rw [show S.F-(A-s)+r=mult y m by omega] at two
    omega

theorem exclSame115 (e1 : S.exclusive113 p y) (e2 : S.exclusive113 q y) :
    q=p ∨ q=S.F-p := by
  obtain ⟨q',k,hq,e⟩ := e1.2.1
  rcases e2.2.2 q' k e with h|h
  · rcases hq with h'|h'
    · exact .inl (by omega)
    · exact .inr (by omega)
  · rcases hq with h'|h'
    · exact .inr (by omega)
    · exact .inl (by omega)

/-- With a heavy return in the colour of the row h, no other row shares its critical
multiple with h alone (E86 count_dpath §1, by exclusive columns instead of the colour identity). -/
theorem twinH115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (mh : Row115 a b c h) (my : Row115 a b c y) (hy : h≠y)
    {r₁ g₁ : Int} (h1 : r₁=A-h ∨ r₁=S.F-(A-h)) (m1 : g₁∈g) (d1 : ¬(r₁=A-h ∧ g₁=h))
    (c1 : 3≤S.occ g (r₁+g₁)) {m : Nat} (cry : S.Critical y (m+1))
    (only : ∀ w, S.Atom w → S.Uses (mult y (m+1)) w → w=y ∨ w=h) : False := by
  have ah := S.rowAtom114 f mh
  have ay := S.rowAtom114 f my
  obtain ⟨r,crh,eq⟩ := S.twoCrit114 ay ah (Ne.symm hy) cry only
  have occAll := S.occupied115 t vis nc f n mh h1 m1 c1
  have only' : ∀ w, S.Atom w → S.Uses (mult h (r+1)) w → w=h ∨ w=y := by
    intro w hw uw
    rw [← eq] at uw
    rcases only w hw uw with e|e
    · exact .inr e
    · exact .inl e
  have n1 := nextMult y m
  have n2 := nextMult h r
  have colH : ∀ q k, S.Entry q k h → q=mult y m-h := fun q k e => by
    have := (S.colTwin114 ah only crh eq e).2;omega
  have colY : ∀ q k, S.Entry q k y → q=mult y m-h := fun q k e => by
    have := (S.colTwin114 ay only' cry eq.symm e).2;omega
  have ei := S.triEntry113 f ah mh
  have ni : S.inp g (A-h+h)=3 := by simpa using n
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ei,ni⟩
  have x2 := S.heavyExcl115 t vis nc f.hj ei ni h1 m1 d1 c1
  obtain ⟨u₁,u₂,e1,e2,n12⟩ := S.twoExcl115 x2 t.nd
  have exH : S.exclusive113 (mult y m-h) h := ⟨ah,by
    obtain ⟨q,k,e⟩ := occAll h ah;exact ⟨q,k,.inl (colH q k e),e⟩,fun q k e => .inl (colH q k e)⟩
  have exY : S.exclusive113 (mult y m-h) y := ⟨ay,by
    obtain ⟨q,k,e⟩ := occAll y ay;exact ⟨q,k,.inl (colY q k e),e⟩,fun q k e => .inl (colY q k e)⟩
  have rh := (f.rows h ah).mpr mh
  have pA : 0<A := by have := S.pfPositive rh.1;have := ah.2.1;omega
  by_cases c₁ : mult y m-h=A-h
  · have eA : mult y m=A := by omega
    by_cases m0 : m=0
    · rw [m0] at eA;simp [mult,line] at eA;omega
    have uy := S.usesPow ay (show 0<m by omega)
    rw [eA] at uy
    exact (S.rowOut115 f my).1 (f.pure y ay uy)
  by_cases c₂ : mult y m-h=S.F-(A-h)
  · by_cases r0 : r=0
    · subst r0
      have qh := S.reflect t.asym rh
      have := S.pfPositive qh.1;have := ay.2.1
      have e0 : mult h (0+1)=h := by simp [mult,line]
      have := S.multNonneg115 ay m
      omega
    exact S.pureY115 t vis nc f n mh my hy ah (S.rowOut115 f mh).1 (show 0<r by omega)
      (S.shortSingle crh (by omega)) (by omega)
  exact S.six113 t vis nc tri (Ne.symm c₁) c₂ e1 e2 exH exY n12 hy

theorem disCol115 (e1 : S.exclusive113 p y) (e2 : S.exclusive113 q z) (h1 : q≠p)
    (h2 : q≠S.F-p) : y≠z := by
  intro e
  rw [e] at e1
  rcases S.exclSame115 e1 e2 with h|h
  · exact h1 h
  · exact h2 h

theorem rowExcl115 (t : S.LargeAS l g) (nc : S.NoCross) (f : S.Triad113 a b c x d A)
    (n : S.inp g A=3) (mi : Row115 a b c i) : ∃ y, S.exclusive113 (A-i) y ∧ y≠x := by
  have ai := S.rowAtom114 f mi
  obtain ⟨y,my,yx,ex,all⟩ := S.mono113 t nc f.hj (S.triEntry113 f ai mi) (by simpa using n)
  exact ⟨y,⟨(t.atoms y).mp my,ex,all⟩,yx⟩

/-- E86 count_dpath §4, the colour of the column of i: with W=(α_h-2)h, the value r_i of the
column i lies in no row colour. -/
theorem rho115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) {k : Nat} (eA : A=mult x k)
    (mh : Row115 a b c h) (mi : Row115 a b c i) (mj : Row115 a b c j)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    {L M uu vv Lj vj m : Nat} (L1 : 1≤L) (cri : S.Critical i (L+1))
    (eAd1 : A+d=mult h (uu+1)+mult i (L+1)) (eAd2 : A+d=mult h (vv+1)+mult j M)
    (uv : uu<vv) (vm : vv≤m) (ML : M<Lj+1) (Lj1 : 1≤Lj)
    (noCi : ∀ w, S.Atom w → S.Uses (mult i (L+1)) w → w=h ∨ w=i ∨ w=j)
    (eHj : S.F-A+h+i+j=mult j (Lj+1)+mult x (vj+1))
    (onlyHj : ∀ w, S.Atom w → S.Uses (S.F-A+h+i+j-j) w → w=j ∨ w=x)
    (eW : S.F-A+d=mult h m) {q₀ : Int} (v0 : q₀+h=mult i L) :
    q₀≠A-h ∧ q₀≠A-i ∧ q₀≠A-j ∧ q₀≠S.F-(A-h) ∧ q₀≠S.F-(A-i) ∧ q₀≠S.F-(A-j) := by
  have ai := S.rowAtom114 f mi
  have aj := S.rowAtom114 f mj
  have ah := S.rowAtom114 f mh
  obtain ⟨oix,_⟩ := S.outside114 f mi
  obtain ⟨ojx,_⟩ := S.outside114 f mj
  obtain ⟨ohx,_⟩ := S.outside114 f mh
  have ri := (f.rows i ai).mpr mi
  have pA : 0<A := by have := S.pfPositive ri.1;have := ai.2.1;omega
  have kp : 0<k := by
    apply Classical.byContradiction;intro k0
    rw [show k=0 by omega] at eA;simp [mult,line] at eA;omega
  have sgi : S.Single (mult i L) i := S.shortSingle cri (by omega)
  have ni := nextMult i L
  have hx := multPos115 S f.hj (show 0<vj+1 by omega)
  -- H-j cannot use h
  have noH : ¬S.Uses (S.F-A+h+i+j-j) h := fun u => by
    rcases onlyHj h ah u with e|e
    · exact hj e
    · exact ohx e
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro e
    have uy := S.usesPow ai (show 0<L by omega)
    rw [show mult i L=A by omega] at uy
    exact oix (f.pure i ai uy)
  · intro e
    have := nextMult x (k-1)
    rw [show k-1+1=k by omega] at this
    rcases noCi x f.hj (S.via (S.add (S.mult_mem f.hj.1 (k-1)) ah.1) (by omega)) with e1|e1|e1
    · exact ohx e1.symm
    · exact oix e1.symm
    · exact ojx e1.symm
  · intro e
    -- d+j = i+(uu+2)h and H-j = j+(m-uu-1)h
    have n1 : mult h (uu+2)=mult h (uu+1)+h := nextMult h (uu+1)
    have nm := nextMult h m
    have sp := mult_split h (uu+2) (m-uu-1)
    rw [show uu+2+(m-uu-1)=m+1 by omega] at sp
    by_cases big : 0<m-uu-1
    · have nh := nextMult h (m-uu-1-1)
      rw [show m-uu-1-1+1=m-uu-1 by omega] at nh
      exact noH (S.via (S.add (S.mult_mem ah.1 (m-uu-1-1)) aj.1) (by omega))
    · have e2 : S.F-A+h+i+j=j+j := by
        have : m-uu-1=0 := by omega
        have z0 : mult h 0=0 := by simp [mult,line]
        rw [this,z0] at sp;omega
      have sp2 := mult_split j 2 (Lj+1-2)
      rw [show 2+(Lj+1-2)=Lj+1 by omega] at sp2
      have e22 : mult j 2=j+j := by simp [mult,line]
      have := S.multNonneg115 aj (Lj+1-2)
      omega
  · intro e
    have uy := S.usesPow ai (show 0<L by omega)
    by_cases big : 0<vv-uu-1
    · have sp := mult_split h (uu+2) (vv-uu-1)
      rw [show uu+2+(vv-uu-1)=vv+1 by omega] at sp
      have n1 : mult h (uu+2)=mult h (uu+1)+h := nextMult h (uu+1)
      have nh := nextMult h (vv-uu-2)
      rw [show vv-uu-2+1=vv-uu-1 by omega] at nh
      exact noH (S.via (S.add (S.mult_mem ah.1 (vv-uu-2)) (S.mult_mem aj.1 M)) (by omega))
    · have e2 : vv=uu+1 := by omega
      rw [e2] at eAd2
      have n1 := nextMult h (uu+1)
      have n1' : mult h (uu+2)=mult h (uu+1)+h := nextMult h (uu+1)
      have hm : S.F-A+h+i+j=mult j (M+1) := by rw [nextMult];omega
      have := S.multLe115 aj (show M+1≤Lj+1 by omega)
      omega
  · intro e
    exact S.pureY115 t vis nc f n mi mh (Ne.symm hi) ai oix (by omega) sgi (by omega)
  · intro e
    exact S.pureY115 t vis nc f n mj mh (Ne.symm hj) ai oix (by omega) sgi (by omega)

/-- E86 count_dpath §3: with a two-edge path at h on the d side, W is not a pure power of x. -/
theorem muX115 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A) {k : Nat} (eA : A=mult x k)
    (mh : Row115 a b c h) (mi : Row115 a b c i) (mj : Row115 a b c j)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (isoH : ∀ w, Row115 a b c w → w≠h → ¬S.Together (A+x) h w)
    {u v : Nat} (eCx : A+x=mult h (u+1)+mult d v)
    {M vv Lj vj αh μ : Nat} (crh : S.Critical h (αh+1)) (γh : vv+1<αh+1)
    (eAd2 : A+d=mult h (vv+1)+mult j M) (ML : M<Lj+1)
    (eHj : S.F-A+h+i+j=mult j (Lj+1)+mult x (vj+1))
    (pμ : 0<μ) (eW : S.F-A+d=mult x μ) : False := by
  have ai := S.rowAtom114 f mi
  have aj := S.rowAtom114 f mj
  have ah := S.rowAtom114 f mh
  obtain ⟨ohx,ohd⟩ := S.outside114 f mh
  have ri := (f.rows i ai).mpr mi
  have qi := S.reflect t.asym ri
  have uWx : S.Uses (S.F-(A-h)+d) x := by
    have := nextMult x (μ-1)
    rw [show μ-1+1=μ by omega] at this
    exact S.via (S.add (S.mult_mem f.hj.1 (μ-1)) ah.1) (by omega)
  have ndx : ¬S.Uses (A-h+x) d := fun w => S.gap (S.via (S.add uWx w) (by omega))
  have v0 : v=0 := by
    apply Classical.byContradiction
    intro vp
    have := nextMult d (v-1)
    rw [show v-1+1=v by omega] at this
    have nh := nextMult h u
    exact ndx (S.via (S.add (S.mult_mem ah.1 u) (S.mult_mem f.hk.1 (v-1))) (by omega))
  have z0 : mult d 0=0 := by simp [mult,line]
  rw [v0,z0] at eCx
  have nh := nextMult h u
  have ge := S.critLe115 crh f.hj (Ne.symm ohx)
    (S.via (S.mult_mem f.hj.1 k) (by omega) : S.Uses (mult h (u+1)) x)
  have le : u+1≤αh+1 := by
    apply Classical.byContradiction
    intro lt
    have sp := mult_split h (u-αh-1) (αh+1)
    rw [show u-αh-1+(αh+1)=u by omega] at sp
    apply S.twinX115 f mh crh
    intro w hw uw
    have uA : S.Uses (A-h+x) w := S.usesOf115 (show A-h+x=mult h (u-αh-1)+mult h (αh+1) by omega)
      (S.mult_mem ah.1 _) uw
    rcases S.rowsOuter115 f mh mi mj (Ne.symm hi) (Ne.symm hj) ij hw with e|e|e|e|e
    · exact .inl e
    · rw [e] at uA;exact (isoH i mi (Ne.symm hi) (S.via uA (by omega))).elim
    · rw [e] at uA;exact (isoH j mj (Ne.symm hj) (S.via uA (by omega))).elim
    · exact .inr e
    · rw [e] at uA;exact (ndx uA).elim
  have vvu : u≤vv := by
    apply Classical.byContradiction
    intro lt
    have sp1 := mult_split j M (Lj+1-M)
    rw [show M+(Lj+1-M)=Lj+1 by omega] at sp1
    have nj := nextMult j (Lj-M)
    rw [show Lj-M+1=Lj+1-M by omega] at nj
    have sp2 := mult_split h (vv+1) (u-vv)
    rw [show vv+1+(u-vv)=u+1 by omega] at sp2
    have nh2 := nextMult h (u-vv-1)
    rw [show u-vv-1+1=u-vv by omega] at nh2
    have nx := nextMult x vj
    exact qi.1.1 (S.via (S.add (S.add (S.add (S.mult_mem aj.1 (Lj-M)) (S.mult_mem ah.1 (u-vv-1)))
      f.hk.1) (S.mult_mem f.hj.1 vj)) (by omega))
  omega

theorem sixCols115 (t : S.LargeAS l g) {u₁ u₂ u₃ u₄ u₅ u₆ : Int}
    (a1 : S.Atom u₁) (a2 : S.Atom u₂) (a3 : S.Atom u₃) (a4 : S.Atom u₄) (a5 : S.Atom u₅)
    (a6 : S.Atom u₆)
    (n12 : u₁≠u₂) (n13 : u₁≠u₃) (n14 : u₁≠u₄) (n15 : u₁≠u₅) (n16 : u₁≠u₆)
    (n23 : u₂≠u₃) (n24 : u₂≠u₄) (n25 : u₂≠u₅) (n26 : u₂≠u₆)
    (n34 : u₃≠u₄) (n35 : u₃≠u₅) (n36 : u₃≠u₆)
    (n45 : u₄≠u₅) (n46 : u₄≠u₆) (n56 : u₅≠u₆) : False := by
  apply S.six114 t (u₁:=u₁) (u₂:=u₂) (u₃:=u₃) (u₄:=u₄) (u₅:=u₅) (u₆:=u₆)
  · intro y my
    simp at my
    rcases my with rfl|rfl|rfl|rfl|rfl|rfl
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
  simp [n12,n13,n14,n15,n16,n23,n24,n25,n26,n34,n35,n36,n45,n46,n56]

set_option maxHeartbeats 1000000 in
/-- E86 count_dpath §4: the case W=(α_h-2)h, closed by counting exclusive columns. -/
theorem hPow115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) {k : Nat} (eA : A=mult x k)
    (mh : Row115 a b c h) (mi : Row115 a b c i) (mj : Row115 a b c j)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (isoH : ∀ w, Row115 a b c w → w≠h → ¬S.Together (A+x) h w)
    (heavy : 3≤S.occ g (A-h+d))
    {L M uu vv Li vi Lj vj m : Nat} (L1 : 1≤L) (cri : S.Critical i (L+1))
    (eAd1 : A+d=mult h (uu+1)+mult i (L+1)) (eAd2 : A+d=mult h (vv+1)+mult j M)
    (uv : uu<vv) (vm : vv≤m) (ML : M<Lj+1) (Lj1 : 1≤Lj)
    (noCi : ∀ w, S.Atom w → S.Uses (mult i (L+1)) w → w=h ∨ w=i ∨ w=j)
    (eHj : S.F-A+h+i+j=mult j (Lj+1)+mult x (vj+1))
    (onlyHj : ∀ w, S.Atom w → S.Uses (S.F-A+h+i+j-j) w → w=j ∨ w=x)
    (eCj : mult j (Lj+1)=mult i (Li+1)+mult x (vi-vj)) (vjv : vj<vi)
    (colI : ∀ q k, S.Entry q k i → k=h ∧ q+h=mult i L)
    (colJ : ∀ q k, S.Entry q k j → k=x ∧ q+x=mult j Lj)
    (occAll : ∀ w, S.Atom w → ∃ q k, S.Entry q k w)
    (eW : S.F-A+d=mult h m) : False := by
  have ai := S.rowAtom114 f mi
  have aj := S.rowAtom114 f mj
  have ah := S.rowAtom114 f mh
  obtain ⟨oix,oid⟩ := S.outside114 f mi
  obtain ⟨ojx,ojd⟩ := S.outside114 f mj
  obtain ⟨ohx,ohd⟩ := S.outside114 f mh
  have ri := (f.rows i ai).mpr mi
  have rj := (f.rows j aj).mpr mj
  have qi := S.reflect t.asym ri
  have qj := S.reflect t.asym rj
  obtain ⟨q₀,k₀,e₀⟩ := occAll i ai
  have v₀ := (colI _ _ e₀).2
  obtain ⟨ρ1,ρ2,ρ3,ρ4,ρ5,ρ6⟩ := S.rho115 t vis nc f n eA mh mi mj hi hj ij L1 cri eAd1 eAd2 uv
    vm ML Lj1 noCi eHj onlyHj eW v₀
  have exI : S.exclusive113 q₀ i := ⟨ai,⟨q₀,k₀,.inl rfl,e₀⟩,fun q k e =>
    .inl (by have := (colI q k e).2;omega)⟩
  have ei := S.triEntry113 f ah mh
  have ni : S.inp g (A-h+h)=3 := by simpa using n
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ei,ni⟩
  have dg : d∈g := (t.atoms d).mpr f.hk
  have x2 := S.heavyExcl115 t vis nc f.hj ei ni (r:=A-h) (j:=d) (.inl rfl) dg
    (fun e => ohd e.2.symm) heavy
  obtain ⟨u₁,u₂,e1,e2,n12⟩ := S.twoExcl115 x2 t.nd
  obtain ⟨yi,eyi,yix⟩ := S.rowExcl115 t nc f n mi
  obtain ⟨yj,eyj,yjx⟩ := S.rowExcl115 t nc f n mj
  have x1 : x≠u₁ := fun e => S.notExclusive113 t tri _ (e ▸ e1)
  have x2' : x≠u₂ := fun e => S.notExclusive113 t tri _ (e ▸ e2)
  have nxL := nextMult i L
  have uHj : S.Uses (S.F-A+h+i+j-j) j := by
    have := nextMult j (Lj-1)
    rw [show Lj-1+1=Lj by omega] at this
    have nj := nextMult j Lj
    exact S.via (S.add (S.mult_mem aj.1 (Lj-1)) (S.mult_mem f.hj.1 (vj+1))) (by omega)
  -- the classes of the three rows
  by_cases c1 : A-i=S.F-(A-h)
  · have uA : S.Uses A j := S.via uHj (by omega)
    exact ojx (f.pure j aj uA)
  by_cases c2 : A-i=S.F-(A-j)
  · have sp := mult_split h (uu+1) (m-uu-1)
    rw [show uu+1+(m-uu-1)=m by omega] at sp
    have := (S.shortSingle cri (show L<L+1 by omega)) j aj
      (S.via (S.mult_mem ah.1 (m-uu-1)) (by omega))
    exact ij this.symm
  have nvx := nextMult x (vi-vj-1)
  rw [show vi-vj-1+1=vi-vj by omega] at nvx
  have nLi := nextMult i Li
  by_cases c3 : A-j=S.F-(A-h)
  · obtain ⟨q₁,k₁,e₁⟩ := occAll j aj
    have w₁ := (colJ _ _ e₁).2
    have exJ : S.exclusive113 q₁ j := ⟨aj,⟨q₁,k₁,.inl rfl,e₁⟩,fun q k e =>
      .inl (by have := (colJ q k e).2;omega)⟩
    have nj := nextMult j Lj
    by_cases d1 : q₁=A-h
    · have := nextMult j (Lj-1)
      rw [show Lj-1+1=Lj by omega] at this
      exact isoH j mj (Ne.symm hj) (S.via (S.mult_mem aj.1 (Lj-1)) (by omega))
    by_cases d2 : q₁=S.F-(A-h)
    · exact ri.1.1 (S.via (S.add (S.mult_mem ai.1 Li) (S.mult_mem f.hj.1 (vi-vj-1))) (by omega))
    by_cases d3 : q₁=S.F-(A-i)
    · exact qj.1.1 (S.via (S.add (S.mult_mem ai.1 Li) (S.mult_mem f.hj.1 (vi-vj-1))) (by omega))
    by_cases d4 : q₁=A-i
    · have n2 : mult i 2=i+i := by simp [mult,line]
      have nx1 := nextMult x vj
      have := S.critLe115 cri aj (Ne.symm ij)
        (S.via (S.add f.hj.1 (S.mult_mem f.hj.1 (vj+1))) (by omega) : S.Uses (mult i 2) j)
      have L0 : L=1 := by omega
      rw [L0] at v₀
      have n1 : mult i 1=i := by simp [mult,line]
      exact t.no i h ai ah (by rw [show i-h=q₀ by omega];exact e₀.1)
    exact S.sixCols115 t f.hj e1.1 e2.1 eyi.1 ai aj x1 x2' (Ne.symm yix) oix.symm ojx.symm n12
      (S.disCol115 e1 eyi (fun e => hi (by omega)) c1) (S.disCol115 e1 exI ρ1 ρ4)
      (S.disCol115 e1 exJ d1 d2)
      (S.disCol115 e2 eyi (fun e => hi (by omega)) c1) (S.disCol115 e2 exI ρ1 ρ4)
      (S.disCol115 e2 exJ d1 d2)
      (S.disCol115 eyi exI ρ2 ρ5) (S.disCol115 eyi exJ d4 d3) ij
  exact S.sixCols115 t f.hj e1.1 e2.1 eyi.1 eyj.1 ai x1 x2' (Ne.symm yix) (Ne.symm yjx) oix.symm
    n12 (S.disCol115 e1 eyi (fun e => hi (by omega)) c1)
    (S.disCol115 e1 eyj (fun e => hj (by omega)) c3) (S.disCol115 e1 exI ρ1 ρ4)
    (S.disCol115 e2 eyi (fun e => hi (by omega)) c1)
    (S.disCol115 e2 eyj (fun e => hj (by omega)) c3) (S.disCol115 e2 exI ρ1 ρ4)
    (S.disCol115 eyi eyj (fun e => ij (by omega)) (fun e => c2 (by omega)))
    (S.disCol115 eyi exI ρ2 ρ5) (S.disCol115 eyj exI ρ3 ρ6)

set_option maxHeartbeats 2000000 in
/-- The core of E86 count_dpath, after the words of A-h+d are fixed with u ≤ v. -/
theorem dpathCore115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (L4 : S.Last114 g a b c x d A) {k : Nat} (eA : A=mult x k)
    (mh : Row115 a b c h) (mi : Row115 a b c i) (mj : Row115 a b c j)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (thi : S.Together (A+d) h i) (thj : S.Together (A+d) h j)
    (nij : ¬S.Together (A+d) i j)
    (isoH : ∀ w, Row115 a b c w → w≠h → ¬S.Together (A+x) h w)
    {u v : Nat} (eCx : A+x=mult h (u+1)+mult d v)
    (heavy : 3≤S.occ g (A-h+d))
    (hz : z=h ∨ z=x)
    (onlyP : ∀ w, S.Atom w → S.Uses (A-h+d) w → w=i ∨ w=j ∨ w=z)
    {L M uu vv : Nat} (pL : 0<L) (pM : 0<M) (ei : A-h+d=mult i L+mult z uu)
    (ej : A-h+d=mult j M+mult z vv) (le : uu≤vv)
    (lightI : S.occ g (A-i+d)≤2)
    (occAll : ∀ w, S.Atom w → ∃ q k, S.Entry q k w) : False := by
  have f := L4.toStage113.toTriad113
  have n := L4.toStage113.count
  have ai := S.rowAtom114 f mi
  have aj := S.rowAtom114 f mj
  have ah := S.rowAtom114 f mh
  obtain ⟨oix,oid⟩ := S.outside114 f mi
  obtain ⟨ojx,ojd⟩ := S.outside114 f mj
  obtain ⟨ohx,ohd⟩ := S.outside114 f mh
  have rj := (f.rows j aj).mpr mj
  have dg : d∈g := (t.atoms d).mpr f.hk
  have tH (y : Int) (my : Row115 a b c y) (hy : h≠y) {m : Nat} (cry : S.Critical y (m+1))
      (only : ∀ w, S.Atom w → S.Uses (mult y (m+1)) w → w=y ∨ w=h) : False :=
    S.twinH115 t vis nc f n mh my hy (r₁:=A-h) (g₁:=d) (.inl rfl) dg (fun e => ohd e.2.symm)
      heavy cry only
  have tH2 (y : Int) (my : Row115 a b c y) (hy : h≠y) {m : Nat} (crh : S.Critical h (m+1))
      (only : ∀ w, S.Atom w → S.Uses (mult h (m+1)) w → w=h ∨ w=y) : False := by
    obtain ⟨r,cry,eq⟩ := S.twoCrit114 ah (S.rowAtom114 f my) hy crh only
    apply tH y my hy cry
    intro w hw uw
    rw [← eq] at uw
    rcases only w hw uw with e|e
    · exact .inr e
    · exact .inl e
  have az : S.Atom z := by
    rcases hz with e|e
    · rw [e];exact ah
    · rw [e];exact f.hj
  -- Step B: L is the critical index of i
  obtain ⟨α,crα⟩ := S.criticalExists ai aj (Ne.symm ij)
  have α2 := S.critTwo115 ai crα
  have cri : S.Critical i (α-1+1) := by rw [show α-1+1=α by omega];exact crα
  have uij : S.Uses (mult i L) j := by
    have := nextMult j (M-1)
    rw [show M-1+1=M by omega] at this
    have dz := S.diffMult az.1 le
    exact S.via (S.add (S.mult_mem aj.1 (M-1)) dz) (by omega)
  have geL := S.critLe115 cri aj (Ne.symm ij) uij
  have epi : A-i+d=h+mult i (L-1)+mult z uu := by
    have := nextMult i (L-1)
    rw [show L-1+1=L by omega] at this
    omega
  have uih : S.Uses (A-i+d) h := S.via (S.add (S.mult_mem ai.1 (L-1)) (S.mult_mem az.1 uu))
    (by omega)
  have uii : S.Uses (A-i+d) i := by
    have := nextMult i (L-2)
    rw [show L-2+1=L-1 by omega] at this
    exact S.via (S.add (S.add ah.1 (S.mult_mem ai.1 (L-2))) (S.mult_mem az.1 uu)) (by omega)
  have onlyPi := S.onlyTwo114 t lightI ah ai uih uii hi
  have Lα : L=α := by
    apply Classical.byContradiction
    intro ne
    have sub : S.mem (A-i+d-mult i α) := by
      have := mult_split i α (L-1-α)
      rw [show α+(L-1-α)=L-1 by omega] at this
      exact S.via (S.add (S.add ah.1 (S.mult_mem ai.1 (L-1-α))) (S.mult_mem az.1 uu))
        (by omega)
    apply tH i mi hi cri
    intro w hw uw
    rw [show α-1+1=α by omega] at uw
    rcases onlyPi w hw (S.usesMore uw sub) with e|e
    · exact .inr e
    · exact .inl e
  subst Lα
  -- Step C: the column of i is the row h
  have colI : ∀ q k', S.Entry q k' i → k'=h ∧ q+h=mult i (L-1) := by
    intro q k' e
    have v0 := S.colValue114 ai cri e
    have uk : S.Uses (A-i+d) k' := S.via (S.add (e.1.1.2 h ah.1 ah.2.1) (S.mult_mem az.1 uu))
      (by omega)
    rcases onlyPi k' e.2.1 uk with e1|e1
    · rw [e1] at v0;exact ⟨e1,v0⟩
    · exfalso
      rw [e1] at e v0
      exact S.noLoop e.1.1 i (S.via (S.usesPow ai (show 0<L-1 by omega)) (by omega))
  have Cih : S.Uses (mult i L) h := by
    obtain ⟨q,k',e⟩ := occAll i ai
    obtain ⟨kh,v0⟩ := colI q k' e
    rw [kh] at e
    have := nextMult i (L-1)
    rw [show L-1+1=L by omega] at this
    exact S.via (e.1.1.2 i ai.1 ai.2.1) (by omega)
  -- Step D: z = h
  have zh : z=h := by
    rcases hz with e|e
    · exact e
    exfalso
    have u0 : uu=0 := by
      apply Classical.byContradiction
      intro up
      have ux : S.Uses (A-i+d) x := by
        rw [e] at epi
        have := nextMult x (uu-1)
        rw [show uu-1+1=uu by omega] at this
        exact S.via (S.add (S.add ah.1 (S.mult_mem ai.1 (L-1))) (S.mult_mem f.hj.1 (uu-1)))
          (by omega)
      rcases onlyPi x f.hj ux with e1|e1
      · exact ohx e1.symm
      · exact oix e1.symm
    have z0 : mult z 0=0 := by simp [mult,line]
    rw [u0,z0] at ei
    have uph : S.Uses (A-h+d) h := S.via Cih (by omega)
    rcases onlyP h ah uph with e1|e1|e1
    · exact hi e1
    · exact hj e1
    · rw [e] at e1;exact ohx e1
  rw [zh] at ei ej onlyP epi
  clear hz az
  have eAd1 : A+d=mult h (uu+1)+mult i L := by rw [nextMult];omega
  have eAd2 : A+d=mult h (vv+1)+mult j M := by rw [nextMult];omega
  have noCi : ∀ w, S.Atom w → S.Uses (mult i L) w → w=h ∨ w=i ∨ w=j := by
    intro w hw uw
    rcases onlyP w hw (S.usesOf115 (show A-h+d=mult h uu+mult i L by omega)
      (S.mult_mem ah.1 uu) uw) with e|e|e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    · exact .inl e
  -- γ < α_h
  obtain ⟨αh,crh0⟩ := S.criticalExists ah ai (Ne.symm hi)
  have αh2 := S.critTwo115 ah crh0
  have crh : S.Critical h (αh-1+1) := by rw [show αh-1+1=αh by omega];exact crh0
  have γh : vv+1<αh-1+1 := by
    apply Classical.byContradiction
    intro ge
    have nh := nextMult h vv
    have nj := nextMult j (M-1)
    rw [show M-1+1=M by omega] at nj
    have d1 := S.diffMult ah.1 (show αh-1+1≤vv+1 by omega)
    have sub : S.mem (A-j+d-mult h (αh-1+1)) :=
      S.via (S.add d1 (S.mult_mem aj.1 (M-1))) (by omega)
    have only3 : ∀ w, S.Atom w → S.Uses (A-j+d) w → w=h ∨ w=j ∨ w=x := by
      intro w hw uw
      rcases S.rowsOuter115 f mh mi mj (Ne.symm hi) (Ne.symm hj) ij hw with e|e|e|e|e
      · exact .inl e
      · rw [e] at uw;exact (nij (S.via uw (by omega))).elim
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · rw [e] at uw;exact (S.noLoop rj.1 d uw).elim
    have uh : S.Uses (A-j+d) h := S.via (S.add (S.mult_mem ah.1 vv) (S.mult_mem aj.1 (M-1)))
      (by omega)
    by_cases ux : S.Uses (A-j+d) x
    · have nj' : ¬S.Uses (A-j+d) j := fun uj => by
        have := S.occThree113 (g:=g) t ah aj f.hj uh uj ux hj ojx ohx
        have lj : S.occ g (A-j+d)≤2 := by
          apply Classical.byContradiction
          intro c2
          exact S.costHH115 t vis nc f n mh mj (.inl rfl) (.inl rfl) dg dg
            (fun e => hj (by omega)) heavy (by omega)
        omega
      apply S.twinX115 f mh crh
      intro w hw uw
      have uA := S.usesMore uw sub
      rcases only3 w hw uA with e|e|e
      · exact .inl e
      · rw [e] at uA;exact (nj' uA).elim
      · exact .inr e
    · apply tH2 j mj hj crh
      intro w hw uw
      have uA := S.usesMore uw sub
      rcases only3 w hw uA with e|e|e
      · exact .inl e
      · exact .inr e
      · rw [e] at uA;exact (ux uA).elim
  -- Step E: the reflection H = F-A+h+i+j
  obtain ⟨onlyHi,Li,vi,eHi⟩ := S.hSide115 t vis nc f n (o:=d) (o':=x) (.inr ⟨rfl,rfl⟩)
    mi mh mj hi (Ne.symm ij) hj thj
  obtain ⟨onlyHj,Lj,vj,eHj⟩ := S.hSide115 t vis nc f n (o:=d) (o':=x) (.inr ⟨rfl,rfl⟩)
    mj mh mi hj ij hi thi
  have eHi' : S.F-A+h+i+j=mult i (Li+1)+mult x (vi+1) := by omega
  have eHj' : S.F-A+h+i+j=mult j (Lj+1)+mult x (vj+1) := by omega
  clear eHi eHj
  have onlyHj' : ∀ w, S.Atom w → S.Uses (S.F-A+h+i+j-j) w → w=j ∨ w=x :=
    fun w hw uw => onlyHj w hw (S.via uw (by omega))
  -- Step F
  have LiL : Li+1≤L := by
    apply Classical.byContradiction
    intro lt
    have sp := mult_split i L (Li-L)
    rw [show L+(Li-L)=Li by omega] at sp
    have ni := nextMult i Li
    rcases onlyHi j aj (S.usesOf115 (show S.F-A+i+h+j-i=(mult i (Li-L)+mult x (vi+1))+mult i L
      by omega) (S.add (S.mult_mem ai.1 _) (S.mult_mem f.hj.1 _)) uij) with e|e
    · exact ij e.symm
    · exact ojx e
  obtain ⟨αj,crj0⟩ := S.criticalExists aj ai ij
  have αj2 := S.critTwo115 aj crj0
  have crj : S.Critical j (αj-1+1) := by rw [show αj-1+1=αj by omega];exact crj0
  have nLj := nextMult j Lj
  have LjA : Lj+1≤αj-1+1 := by
    apply Classical.byContradiction
    intro lt
    have sp := mult_split j (αj-1+1) (Lj-(αj-1+1))
    rw [show αj-1+1+(Lj-(αj-1+1))=Lj by omega] at sp
    apply S.twinX115 f mj crj
    intro w hw uw
    exact onlyHj' w hw (S.usesOf115 (show S.F-A+h+i+j-j=(mult j (Lj-(αj-1+1))+mult x (vj+1))
      +mult j (αj-1+1) by omega) (S.add (S.mult_mem aj.1 _) (S.mult_mem f.hj.1 _)) uw)
  -- entries of the column j once C_j is reached by H
  have colJ0 (eqj : Lj+1=αj-1+1) : ∀ q k', S.Entry q k' j → k'=x ∧ q+x=mult j Lj := by
    intro q k' e
    have v0 := S.colValue114 aj crj e
    rw [show αj-1=Lj by omega] at v0
    have uk : S.Uses (S.F-A+h+i+j-j) k' := S.via (e.1.1.2 _ (S.mult_mem f.hj.1 (vj+1))
      (S.multPos115 f.hj (show 0<vj+1 by omega))) (by omega)
    rcases onlyHj' k' e.2.1 uk with e1|e1
    · exfalso
      rw [e1] at e v0
      exact S.noLoop e.1.1 j (S.via (S.usesPow aj (show 0<Lj by omega)) (by omega))
    · rw [e1] at v0;exact ⟨e1,v0⟩
  have sh := mult_split h uu (vv-uu)
  rw [show uu+(vv-uu)=vv by omega] at sh
  have eij : mult i L=mult j M+mult h (vv-uu) := by
    have := nextMult h uu;have := nextMult h vv;omega
  have spi := mult_split i (Li+1) (L-(Li+1))
  rw [show Li+1+(L-(Li+1))=L by omega] at spi
  rcases Nat.lt_trichotomy vi vj with lt|eq|gt
  · have sp := mult_split x (vi+1) (vj-vi)
    rw [show vi+1+(vj-vi)=vj+1 by omega] at sp
    have nd := nextMult x (vj-vi-1)
    rw [show vj-vi-1+1=vj-vi by omega] at nd
    have ud : S.Uses (mult i (Li+1)) x := S.via (S.add (S.mult_mem aj.1 (Lj+1))
      (S.mult_mem f.hj.1 (vj-vi-1))) (by omega)
    have := S.critLe115 cri f.hj (Ne.symm oix) ud
    rw [show Li+1=L by omega] at ud
    rcases noCi x f.hj ud with e|e|e
    · exact ohx e.symm
    · exact oix e.symm
    · exact ojx e.symm
  · subst eq
    have e1 : mult i (Li+1)=mult j (Lj+1) := by omega
    have uj : S.Uses (mult i (Li+1)) j := S.via (S.mult_mem aj.1 Lj) (by omega)
    have := S.critLe115 cri aj (Ne.symm ij) uj
    have eL : Li+1=L := by omega
    rw [eL] at e1
    have ui : S.Uses (mult j (Lj+1)) i := by rw [← e1];exact S.usesPow ai (by omega)
    have := S.critLe115 crj ai ij ui
    obtain ⟨q,k',e⟩ := occAll j aj
    obtain ⟨kx,v0⟩ := colJ0 (by omega) q k' e
    rw [kx] at e
    have ux : S.Uses (mult i L) x := by
      rw [e1];exact S.via (e.1.1.2 j aj.1 aj.2.1) (by omega)
    rcases noCi x f.hj ux with e2|e2|e2
    · exact ohx e2.symm
    · exact oix e2.symm
    · exact ojx e2.symm
  · have sp := mult_split x (vj+1) (vi-vj)
    rw [show vj+1+(vi-vj)=vi+1 by omega] at sp
    have eCj : mult j (Lj+1)=mult i (Li+1)+mult x (vi-vj) := by omega
    have ui : S.Uses (mult j (Lj+1)) i := by
      have := nextMult i Li
      exact S.via (S.add (S.mult_mem ai.1 Li) (S.mult_mem f.hj.1 (vi-vj))) (by omega)
    have := S.critLe115 crj ai ij ui
    have eqj : Lj+1=αj-1+1 := by omega
    have colJ := colJ0 eqj
    have ML : M<Lj+1 := by
      apply Classical.byContradiction
      intro big
      have spj := mult_split j (Lj+1) (M-(Lj+1))
      rw [show Lj+1+(M-(Lj+1))=M by omega] at spj
      have nd := nextMult x (vi-vj-1)
      rw [show vi-vj-1+1=vi-vj by omega] at nd
      have ud : S.Uses (mult i (L-(Li+1))) x := S.via (S.add (S.add
        (S.mult_mem f.hj.1 (vi-vj-1)) (S.mult_mem aj.1 (M-(Lj+1)))) (S.mult_mem ah.1 (vv-uu)))
        (by omega)
      have := S.critLe115 cri f.hj (Ne.symm oix) ud
      omega
    have uv : uu<vv := by
      apply Classical.byContradiction
      intro ne
      have e0 : vv-uu=0 := by omega
      have z0 : mult h 0=0 := by simp [mult,line]
      rw [e0,z0] at eij
      have ui' : S.Uses (mult j M) i := by
        rw [show mult j M=mult i L by omega];exact S.usesPow ai (by omega)
      have := S.critLe115 crj ai ij ui'
      omega
    -- the shape of W
    have eAd1' : A+d=mult h (uu+1)+mult i (L-1+1) := by rw [show L-1+1=L by omega];exact eAd1
    have noCi' : ∀ w, S.Atom w → S.Uses (mult i (L-1+1)) w → w=h ∨ w=i ∨ w=j :=
      fun w hw uw => noCi w hw (by rw [show L-1+1=L by omega] at uw;exact uw)
    rcases L4.toStage113.shape with ⟨y,ay,yd,sg⟩|⟨s,s',ms,ms',ss,b1,_,_⟩
    · rcases S.rowsOuter115 f mh mi mj (Ne.symm hi) (Ne.symm hj) ij ay with e|e|e|e|e
      · have my : Row115 a b c y := by rw [e];exact mh
        obtain ⟨m,eW,_,cry,_⟩ := L4.row y ay my sg
        rw [e] at eW cry
        have := Nat.succ.inj (S.criticalUnique cry crh)
        exact S.hPow115 t vis nc f n eA mh mi mj hi hj ij isoH heavy (L:=L-1) (Li:=Li)
          (vi:=vi) (by omega) cri eAd1' eAd2 uv (by omega) ML (by omega) noCi' eHj' onlyHj'
          eCj gt colI colJ occAll eW
      · have my : Row115 a b c y := by rw [e];exact mi
        obtain ⟨_,_,_,_,ent⟩ := L4.row y ay my sg
        rw [e] at ent
        exact ohd (colI _ _ ent).1.symm
      · have my : Row115 a b c y := by rw [e];exact mj
        obtain ⟨_,_,_,_,ent⟩ := L4.row y ay my sg
        rw [e] at ent
        exact S.dx115 f (colJ _ _ ent).1
      · obtain ⟨μ,_,pμ,_,eW,_,_⟩ := L4.col (by rw [← e];exact sg)
        exact S.muX115 t f eA mh mi mj hi hj ij isoH eCx crh γh eAd2 ML eHj' pμ eW
      · exact yd e
    · exact S.wPure115 t vis nc f n f.hk (.inr rfl) mh mi mj hi hj ij thi thj nij ms ms' ss b1

/-- E86 count_dpath: on the d side of the triple column there is no two-edge path
h-i, h-j without the edge i-j. -/
theorem dpath115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (mh : Row115 a b c h) (mi : Row115 a b c i) (mj : Row115 a b c j)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (thi : S.Together (A+d) h i) (thj : S.Together (A+d) h j)
    (nij : ¬S.Together (A+d) i j) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have f := L4.toStage113.toTriad113
  have n := L4.toStage113.count
  have ai := S.rowAtom114 f mi
  have aj := S.rowAtom114 f mj
  have ah := S.rowAtom114 f mh
  obtain ⟨oix,oid⟩ := S.outside114 f mi
  obtain ⟨ojx,ojd⟩ := S.outside114 f mj
  obtain ⟨ohx,ohd⟩ := S.outside114 f mh
  have rh := (f.rows h ah).mpr mh
  obtain ⟨k,eA,cx⟩ := S.rowPower115 f
  have isoH : ∀ w, Row115 a b c w → w≠h → ¬S.Together (A+x) h w := by
    intro w mw wh tw
    have aw := S.rowAtom114 f mw
    rcases S.rowsOuter115 f mh mi mj (Ne.symm hi) (Ne.symm hj) ij aw with e|e|e|e|e
    · exact wh e
    · rw [e] at tw;exact S.disjoint113 t nc f ah ai mh mi hi tw thi
    · rw [e] at tw;exact S.disjoint113 t nc f ah aj mh mj hj tw thj
    · exact (S.rowOut115 f mw).1 e
    · exact (S.rowOut115 f mw).2 e
  obtain ⟨u,v,eCx⟩ := S.xIso115 f mh (by
    intro w hw wx wd wh
    rcases S.rowsOuter115 f mh mi mj (Ne.symm hi) (Ne.symm hj) ij hw with e|e|e|e|e
    · exact (wh e).elim
    · exact isoH w (by rw [e];exact mi) wh
    · exact isoH w (by rw [e];exact mj) wh
    · exact (wx e).elim
    · exact (wd e).elim)
  have dg : d∈g := (t.atoms d).mpr f.hk
  have heavy := S.pathHeavy115 t vis nc f n f.hk mh mi mj hi hj ij thi thj nij
  have light (y : Int) (my : Row115 a b c y) (hy : h≠y) : S.occ g (A-y+d)≤2 := by
    apply Classical.byContradiction
    intro c2
    exact S.costHH115 t vis nc f n mh my (.inl rfl) (.inl rfl) dg dg
      (fun e => hy (by omega)) heavy (by omega)
  have occAll := S.occupied115 t vis nc f n mh (.inl rfl) dg heavy
  have ui : S.Uses (A-h+d) i := S.via thi (by omega)
  have uj : S.Uses (A-h+d) j := S.via thj (by omega)
  have nd : ¬S.Uses (A-h+d) d := S.noLoop rh.1 d
  obtain ⟨z,hz,onlyP⟩ : ∃ z, (z=h ∨ z=x) ∧
      ∀ w, S.Atom w → S.Uses (A-h+d) w → w=i ∨ w=j ∨ w=z := by
    by_cases uh : S.Uses (A-h+d) h
    · refine ⟨h,.inl rfl,?_⟩
      intro w hw uw
      rcases S.rowsOuter115 f mh mi mj (Ne.symm hi) (Ne.symm hj) ij hw with e|e|e|e|e
      · exact .inr (.inr e)
      · exact .inl e
      · exact .inr (.inl e)
      · rw [e] at uw
        exfalso
        have := S.occFour114 (g:=g) t ai aj ah f.hj ui uj uh uw (by
          simp [ij,Ne.symm hi,Ne.symm hj,oix,ojx,ohx])
        exact S.rowFour115 t vis nc f n mh (.inl rfl) dg this
      · rw [e] at uw;exact (nd uw).elim
    · refine ⟨x,.inr rfl,?_⟩
      intro w hw uw
      rcases S.rowsOuter115 f mh mi mj (Ne.symm hi) (Ne.symm hj) ij hw with e|e|e|e|e
      · rw [e] at uw;exact (uh uw).elim
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · rw [e] at uw;exact (nd uw).elim
  have az : S.Atom z := by
    rcases hz with e|e
    · rw [e];exact ah
    · rw [e];exact f.hj
  have word (y y' : Int) (ay : S.Atom y) (uy : S.Uses (A-h+d) y)
      (no : ¬S.Uses (A-h+d-y) y')
      (on : ∀ w, S.Atom w → S.Uses (A-h+d) w → w=y ∨ w=y' ∨ w=z) :
      ∃ L u : Nat, 0<L ∧ A-h+d=mult y L+mult z u := by
    obtain ⟨L,u,e⟩ := S.twoWord113 (i:=y) (y:=z) uy (by
      intro w hw uw
      rcases on w hw (S.usesMore uw (S.via ay.1 (by omega))) with e|e|e
      · exact .inl e
      · rw [e] at uw;exact (no uw).elim
      · exact .inr e)
    exact ⟨L+1,u,by omega,by rw [nextMult];omega⟩
  have noij : ¬S.Uses (A-h+d-i) j := fun e => nij (S.via (S.add e ah.1) (by omega))
  have noji : ¬S.Uses (A-h+d-j) i := fun e => nij (S.via (S.add e ah.1) (by omega))
  obtain ⟨L,uu,pL,ei⟩ := word i j ai ui noij onlyP
  obtain ⟨M,vv,pM,ej⟩ := word j i aj uj noji (fun w hw uw => by
    rcases onlyP w hw uw with e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e))
  by_cases le : uu≤vv
  · exact S.dpathCore115 t vis nc L4 eA mh mi mj hi hj ij thi thj nij isoH eCx heavy hz onlyP
      pL pM ei ej le (light i mi hi) occAll
  · exact S.dpathCore115 t vis nc L4 eA mh mj mi hj hi (Ne.symm ij) thj thi
      (fun e => nij (S.togSymm115 e)) isoH eCx heavy hz
      (fun w hw uw => by
        rcases onlyP w hw uw with e|e|e
        · exact .inr (.inl e)
        · exact .inl e
        · exact .inr (.inr e))
      pM pL ej ei (by omega) (light j mj hj) occAll
