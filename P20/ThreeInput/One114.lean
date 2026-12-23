module

public import P20.ThreeInput.Twin114

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d : Int}

set_option maxHeartbeats 1000000 in
/-- E114-A1. The column of y is occupied. -/
theorem critFull114 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    {m : Nat} (my : y=a ∨ y=b ∨ y=c) (w : S.F-A+d=mult y m)
    (pm : 0<m) (cr : S.Critical y (m+1))
    (hK : ∃ k, S.Atom k ∧ S.P (S.F-A+d-k)) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have hy := S.rowAtom114 f my
  have ea := S.triEntry113 f f.ha (.inl rfl)
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ea,by simpa using n⟩
  obtain ⟨mem,pos,nod⟩ := S.common113 t f
  have sw : S.Single (mult y m) y := S.shortSingle cr (by omega)
  have uy : ∀ i, S.Atom i → S.Uses (S.F-A+d+i) y := fun i hi =>
    S.via (S.add (S.usesPow hy pm) hi.1) (by omega)
  have ui : ∀ i, S.Atom i → S.Uses (S.F-A+d+i) i := fun i _ => S.via mem (by omega)
  have ul : ∀ k i, S.Atom i → S.P (S.F-A+d-k) → S.Uses (S.F-A+d+i) k :=
    fun k i hi hk => S.via (hk.1.2 i hi.1 hi.2.1) (by omega)
  have ny : ¬ S.P (S.F-A+d-y) := fun h => h.1.1 (S.via (S.usesPow hy pm) (by omega))
  have m1 := nextMult y m
  have ex_x : ∃ q i, S.Entry q i x := ⟨_,_,ea⟩
  obtain ⟨k,hk,pk⟩ := hK
  obtain ⟨i₁,i₂,e₁,e₂,ne12,l₁,l₂⟩ := S.lightPair113 t vis nc f n
  obtain ⟨j,mj,jy,lj⟩ : ∃ j, (j=a ∨ j=b ∨ j=c) ∧ j≠y ∧ S.occ g (S.F-A+d+j)≤2 := by
    by_cases e : i₁=y
    · exact ⟨i₂,e₂,fun h => ne12 (e.trans h.symm),l₂⟩
    exact ⟨i₁,e₁,e,l₁⟩
  have hj := S.rowAtom114 f mj
  have onlyJ : ∀ k, S.Atom k → S.P (S.F-A+d-k) → k=j := by
    intro k hk pk
    rcases S.onlyTwo114 t lj hy hj (uy j hj) (ui j hj) (Ne.symm jy) k hk
      (ul k j hj pk) with e|e
    · rw [e] at pk
      exact (ny pk).elim
    · exact e
  have pj : S.P (S.F-A+d-j) := by
    have := onlyJ k hk pk
    rw [←this]
    exact pk
  obtain ⟨h,mh,hyh,hjh⟩ := third114 (S.sub3_114 f) my mj jy
  have hh := S.rowAtom114 f mh
  have heavy : 3≤S.occ g (S.F-A+d+h) := S.occThree113 t hy hj hh (uy h hh)
    (ul j h hh pj) (ui h hh) (Ne.symm jy) (Ne.symm hjh) (Ne.symm hyh)
  have ly : S.occ g (S.F-A+d+y)≤2 := by
    have f1 : i₁≠h := fun e => by rw [e] at l₁;clear e₁ e₂ my mj mh;omega
    have f2 : i₂≠h := fun e => by rw [e] at l₂;clear e₁ e₂ my mj mh;omega
    rcases pair114 (S.sub3_114 f) my mj mh hyh hjh jy e₁ e₂ ne12 f1 f2 with e|e
    · rw [←e];exact l₁
    · rw [←e];exact l₂
  have eh := S.triEntry113 f hh mh
  obtain ⟨yx,yd⟩ := S.outside114 f my
  obtain ⟨jx,jd⟩ := S.outside114 f mj
  obtain ⟨hx,hd⟩ := S.outside114 f mh
  clear e₁ e₂ l₁ l₂ my mj mh
  have onlyC : ∀ z, S.Atom z → S.Uses (mult y (m+1)) z → z=y ∨ z=j := by
    intro z hz uz
    exact S.onlyTwo114 t ly hy hj (uy y hy) (ul j y hy pj) (Ne.symm jy) z hz
      (S.via uz (by omega))
  obtain ⟨r,cj,eq⟩ := S.twoCrit114 hy hj (Ne.symm jy) cr onlyC
  have r1 := nextMult j r
  have exY : S.exclusive113 (S.F-A+d-j) y := by
    refine ⟨hy,⟨S.F-A+d-j,j,.inl rfl,pj,hj,?_⟩,?_⟩
    · rw [show S.F-A+d-j+j=mult y m by omega]
      exact sw
    · intro q i e
      have v := S.colValue114 hy cr e
      have pi : S.P (S.F-A+d-i) := by
        rw [show S.F-A+d-i=q by omega]
        exact e.1
      have := onlyJ i e.2.1 pi
      left
      omega
  have exJ : S.exclusive113 (S.F-A+d-j) j := by
    refine ⟨hj,⟨S.F-A+d-j,y,.inl rfl,pj,hy,?_⟩,?_⟩
    · rw [show S.F-A+d-j+y=mult j r by omega]
      exact S.shortSingle cj (by omega)
    · intro q i e
      obtain ⟨_,v⟩ := S.colTwin114 hj onlyC cj eq e
      left
      omega
  obtain ⟨u₁,u₂,x₁,x₂,u12⟩ := S.needTwo113 t nc f.hj eh (by simpa using n)
    ((t.atoms _).mpr f.hk) hd
    (by rw [show S.F-(A-h)+d=S.F-A+d+h by omega];exact heavy)
  by_cases same : A-h=S.F-A+d-j
  · have uA : S.Uses A x := by simpa using S.atSingle ea.1.1 ea.2.1 ea.2.2
    have ux : S.Uses (S.F-A+d+h) x := S.via (S.add uA hj.1) (by omega)
    have four := S.occFour114 t hy hj hh f.hj (uy h hh) (ul j h hh pj) (ui h hh) ux
      (by simp;exact ⟨⟨Ne.symm jy,Ne.symm hyh,yx⟩,⟨Ne.symm hjh,jx⟩,hx⟩)
    have small := S.smallRow113 t vis nc f.hj eh (by simpa using n)
      ((t.atoms _).mpr f.hk) hd
    rw [show S.F-(A-h)+d=S.F-A+d+h by omega] at small
    omega
  by_cases co : S.F-A+d-j=S.F-(A-h)
  · have := f.hk.2.2 h j hh.1 hj.1 (by omega)
    have := hh.2.1
    have := hj.2.1
    omega
  exact S.six113 t vis nc tri same co x₁ x₂ exY exJ u12 (Ne.symm jy)

set_option maxHeartbeats 1000000 in
/-- E114-A2. The column of y is empty. -/
theorem critEmpty114 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    {m : Nat} (my : y=a ∨ y=b ∨ y=c) (w : S.F-A+d=mult y m)
    (pm : 0<m) (cr : S.Critical y (m+1))
    (hK : ¬ ∃ k, S.Atom k ∧ S.P (S.F-A+d-k)) : False := by
  have vis := S.visibleAll113 t
  have nc := S.crossFree113 t
  have hy := S.rowAtom114 f my
  have ea := S.triEntry113 f f.ha (.inl rfl)
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ea,by simpa using n⟩
  obtain ⟨mem,pos,nod⟩ := S.common113 t f
  have sw : S.Single (mult y m) y := S.shortSingle cr (by omega)
  have uy : ∀ i, S.Atom i → S.Uses (S.F-A+d+i) y := fun i hi =>
    S.via (S.add (S.usesPow hy pm) hi.1) (by omega)
  have ui : ∀ i, S.Atom i → S.Uses (S.F-A+d+i) i := fun i _ => S.via mem (by omega)
  have ul : ∀ k i, S.Atom i → S.P (S.F-A+d-k) → S.Uses (S.F-A+d+i) k :=
    fun k i hi hk => S.via (hk.1.2 i hi.1 hi.2.1) (by omega)
  have ny : ¬ S.P (S.F-A+d-y) := fun h => h.1.1 (S.via (S.usesPow hy pm) (by omega))
  have m1 := nextMult y m
  have ex_x : ∃ q i, S.Entry q i x := ⟨_,_,ea⟩
  have emptyY : ∀ q i, ¬ S.Entry q i y := by
    intro q i e
    have v := S.colValue114 hy cr e
    exact hK ⟨i,e.2.1,by rw [show S.F-A+d-i=q by omega];exact e.1⟩
  obtain ⟨u,mu,ux,⟨q₀,k₀,hq₀,eu₀⟩,allu⟩ := S.mono113 t nc f.hj ea (by simpa using n)
  have exu : S.exclusive113 (A-a) u := ⟨(t.atoms _).mp mu,⟨q₀,k₀,hq₀,eu₀⟩,allu⟩
  have xy : x≠y := Ne.symm (S.outside114 f my).1
  by_cases heavy : 3≤S.occ g (S.F-A+d+y)
  · obtain ⟨u₁,u₂,x₁,x₂,u12⟩ := S.needTwo113 t nc f.hj (S.triEntry113 f hy my)
      (by simpa using n) ((t.atoms _).mpr f.hk) (S.outside114 f my).2
      (by rw [show S.F-(A-y)+d=S.F-A+d+y by omega];exact heavy)
    obtain ⟨w₁,s₁,mw,ms,wx,sx,⟨q₁,k₁,ew⟩,⟨q₂,k₂,es⟩,w1,w2,s1,s2,ws⟩ :=
      S.crowd114 t vis nc f n x₁ x₂
    obtain ⟨q₃,k₃,_,e₃⟩ := x₁.2.1
    obtain ⟨q₄,k₄,_,e₄⟩ := x₂.2.1
    have n1 : u₁≠x := fun e => S.notExclusive113 t tri _ (e ▸ x₁)
    have n2 : u₂≠x := fun e => S.notExclusive113 t tri _ (e ▸ x₂)
    have y1 : u₁≠y := fun e => emptyY q₃ k₃ (e ▸ e₃)
    have y2 : u₂≠y := fun e => emptyY q₄ k₄ (e ▸ e₄)
    have y3 : w₁≠y := fun e => emptyY q₁ k₁ (e ▸ ew)
    have y4 : s₁≠y := fun e => emptyY q₂ k₂ (e ▸ es)
    apply S.six114 t (u₁:=x) (u₂:=y) (u₃:=u₁) (u₄:=u₂) (u₅:=w₁) (u₆:=s₁)
    · intro z mz
      simp at mz
      rcases mz with rfl|rfl|rfl|rfl|rfl|rfl
      · exact f.hj
      · exact hy
      · exact x₁.1
      · exact x₂.1
      · exact (t.atoms _).mp mw
      · exact (t.atoms _).mp ms
    simp
    omega
  · have ly : S.occ g (S.F-A+d+y)≤2 := by omega
    obtain ⟨_,ww,hw,nw⟩ := cr.1
    obtain ⟨j,hj,jw⟩ : ∃ j, S.Atom j ∧ j∈ww := by
      cases ww with
      | nil =>
        have e := hw.2
        have := posMult hy.2.1 (show 0<m+1 by omega)
        simp at e
        omega
      | cons b ww => exact ⟨b,hw.1 b (by simp),by simp⟩
    have jy : y≠j := fun e => nw (e ▸ jw)
    have uj : S.Uses (mult y (m+1)) j := (S.fullSupport hj).mpr ⟨ww,hw,jw⟩
    have onlyC : ∀ z, S.Atom z → S.Uses (mult y (m+1)) z → z=y ∨ z=j := by
      intro z hz uz
      exact S.onlyTwo114 t ly hy hj (uy y hy) (S.via uj (by omega)) jy z hz
        (S.via uz (by omega))
    obtain ⟨r,cj,eq⟩ := S.twoCrit114 hy hj jy cr onlyC
    have emptyJ : ∀ q i, ¬ S.Entry q i j := by
      intro q i e
      obtain ⟨_,v⟩ := S.colTwin114 hj onlyC cj eq e
      exact hK ⟨j,hj,by rw [show S.F-A+d-j=q by omega];exact e.1⟩
    obtain ⟨w₁,s₁,mw,ms,wx,sx,⟨q₁,k₁,ew⟩,⟨q₂,k₂,es⟩,w1,_,s1,_,ws⟩ :=
      S.crowd114 t vis nc f n exu exu
    have n0 : u≠x := fun e => S.notExclusive113 t tri _ (e ▸ exu)
    have y0 : u≠y := fun e => emptyY q₀ k₀ (e ▸ eu₀)
    have j0 : u≠j := fun e => emptyJ q₀ k₀ (e ▸ eu₀)
    have y3 : w₁≠y := fun e => emptyY q₁ k₁ (e ▸ ew)
    have y4 : s₁≠y := fun e => emptyY q₂ k₂ (e ▸ es)
    have j3 : w₁≠j := fun e => emptyJ q₁ k₁ (e ▸ ew)
    have j4 : s₁≠j := fun e => emptyJ q₂ k₂ (e ▸ es)
    have xj : x≠j := fun e => by
      obtain ⟨q,k,e'⟩ := ex_x
      exact emptyJ q k (e ▸ e')
    apply S.six114 t (u₁:=x) (u₂:=y) (u₃:=j) (u₄:=u) (u₅:=w₁) (u₆:=s₁)
    · intro z mz
      simp at mz
      rcases mz with rfl|rfl|rfl|rfl|rfl|rfl
      · exact f.hj
      · exact hy
      · exact hj
      · exact exu.1
      · exact (t.atoms _).mp mw
      · exact (t.atoms _).mp ms
    simp
    omega

/-- E114-A. W=F-A+d cannot be the largest pure power μy below the critical
multiple of an input atom y. -/
theorem critOne114 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    {m : Nat} (my : y=a ∨ y=b ∨ y=c) (w : S.F-A+d=mult y m)
    (pm : 0<m) (cr : S.Critical y (m+1)) : False := by
  by_cases hK : ∃ k, S.Atom k ∧ S.P (S.F-A+d-k)
  · exact S.critFull114 t f n my w pm cr hK
  · exact S.critEmpty114 t f n my w pm cr hK

/-- LastCase113 with the branch α_i=μ+1 removed. -/
structure Last114 (g : List Int) (a b c x d A : Int) : Prop
    extends S.Stage113 g a b c x d A where
  cut : ¬ S.mem (S.F-A+d-A)
  col : S.Single (S.F-A+d) x →
    ∃ m k, 0<m ∧ m<k ∧ S.F-A+d=mult x m ∧ A=mult x k ∧ S.Critical x (k+1)
  row : ∀ i, S.Atom i → (i=a ∨ i=b ∨ i=c) → S.Single (S.F-A+d) i →
    ∃ m, S.F-A+d=mult i m ∧ 0<m ∧ S.Critical i (m+2) ∧ S.Entry (S.F-(A-i)) d i

def LastCase114 := ∀ S : NS, ∀ l g, S.LargeAS l g →
  ∀ a b c x d A, S.Last114 g a b c x d A → False

theorem lastStep114 (u : LastCase114) : LastCase113 := by
  intro S l g t a b c x d A f
  apply u S l g t a b c x d A ⟨f.toStage113,f.cut,f.col,?_⟩
  intro i hi mi s
  obtain ⟨m,w,pm,h|h⟩ := f.row i hi mi s
  · exact (S.critOne114 t f.toStage113.toTriad113 f.toStage113.count mi w pm h).elim
  exact ⟨m,w,pm,h⟩

theorem reduce114 (u : LastCase114) (w : AfterTwo113)
    (a : AlignedVisible107) (e : ExchangeCase) : P20.Goal :=
  reduce113 (lastStep114 u) w a e

end
end P20.NS
