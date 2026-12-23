module

public import P20.ThreeInput.Budget115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r : Int}

/-! Edges of the triple column: two rows i j are joined on the side u (u = x or d)
when some word of A+u uses both, i.e. `S.Together (A+u) i j`. -/

def isoX115 (A x d i : Int) :=
  ∀ j, S.Atom j → j≠x → j≠d → j≠i → ¬S.Together (A+x) i j
def isoD115 (A x d i : Int) :=
  ∀ j, S.Atom j → j≠x → j≠d → j≠i → ¬S.Together (A+d) i j

theorem occSingle115 (t : S.LargeAS l g) (s : S.Single v z) : S.occ g v≤1 := by
  have := numAtMost (q:=S.Uses v) t.nd [z] (by
    intro w mw u
    simp [s w ((t.atoms _).mp mw) u])
  unfold occ
  simpa using this

theorem rowPower115 (f : S.Triad113 a b c x d A) :
    ∃ k : Nat, A=mult x k ∧ S.Critical x (k+1) := by
  obtain ⟨_,_,k,cr,e⟩ := (S.entryIff f.hj).mp (S.triEntry113 f f.ha (.inl rfl))
  exact ⟨k,by omega,cr⟩

theorem occA115 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A) : S.occ g A≤1 :=
  S.occSingle115 t f.pure

theorem singleUses115 (hv : S.mem v) (pos : v≠0) (s : S.Single v z) : S.Uses v z := by
  obtain ⟨w,hw⟩ := S.factor hv
  cases w with
  | nil =>
    have := hw.2
    simp at this
    omega
  | cons b w =>
    have hb := hw.1 b (by simp)
    have := s b hb ((S.fullSupport hb).mpr ⟨_,hw,by simp⟩)
    subst this
    exact (S.fullSupport hb).mpr ⟨_,hw,by simp⟩

/-- Rows of the triple column: the three rows, listed around a chosen one. -/
theorem others115 (nd : [a,b,c].Nodup) (m : i=a ∨ i=b ∨ i=c) :
    ∃ s s', (s=a ∨ s=b ∨ s=c) ∧ (s'=a ∨ s'=b ∨ s'=c) ∧ s≠i ∧ s'≠i ∧ s≠s' ∧
      i+s+s'=a+b+c := by
  simp at nd
  rcases m with rfl|rfl|rfl
  · exact ⟨b,c,by simp,by simp,by omega,by omega,by omega,by omega⟩
  · exact ⟨a,c,by simp,by simp,by omega,by omega,by omega,by omega⟩
  · exact ⟨a,b,by simp,by simp,by omega,by omega,by omega,by omega⟩

/-- Budget across the row colours: two different heavy returns cannot both sit in
row colours of the triple column. -/
theorem costHH115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (mi : i=a ∨ i=b ∨ i=c) (mj : j=a ∨ j=b ∨ j=c)
    {r₁ r₂ g₁ g₂ : Int} (h1 : r₁=A-i ∨ r₁=S.F-(A-i)) (h2 : r₂=A-j ∨ r₂=S.F-(A-j))
    (m1 : g₁∈g) (m2 : g₂∈g) (d12 : ¬(r₁=r₂ ∧ g₁=g₂))
    (c1 : 3≤S.occ g (r₁+g₁)) (c2 : 3≤S.occ g (r₂+g₂)) : False := by
  have oA := S.occA115 t f
  have ei := S.triEntry113 f (S.rowAtom114 f mi) mi
  have ej := S.triEntry113 f (S.rowAtom114 f mj) mj
  have ni : S.inp g (A-i+i)=3 := by simpa using n
  have nj : S.inp g (A-j+j)=3 := by simpa using n
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ei,ni⟩
  have notA (r u : Int) (c : 3≤S.occ g (r+u)) : r+u≠A := fun e => by rw [e] at c;omega
  by_cases same : A-j=A-i ∨ A-j=S.F-(A-i)
  · have h2' : r₂=A-i ∨ r₂=S.F-(A-i) := by
      rcases same with e|e <;> rcases h2 with h|h <;> omega
    exact S.heavyTwo115 t vis nc f.hj ei ni h1 h2' m1 m2
      (fun e => notA _ _ c1 (by omega)) (fun e => notA _ _ c2 (by omega)) d12 c1 c2
  have x1 := S.heavyExcl115 t vis nc f.hj ei ni h1 m1 (fun e => notA _ _ c1 (by omega)) c1
  have x2 := S.heavyExcl115 t vis nc f.hj ej nj h2 m2 (fun e => notA _ _ c2 (by omega)) c2
  obtain ⟨u₁,w₁,a1,b1,n1⟩ := S.twoExcl115 x1 t.nd
  obtain ⟨u₂,w₂,a2,b2,n2⟩ := S.twoExcl115 x2 t.nd
  exact S.six113 t vis nc tri (fun e => same (.inl e.symm)) (fun e => same (.inr e))
    a1 b1 a2 b2 n1 n2

/-- A heavy return and a mixed-to-mixed input in row colours. -/
theorem costHM115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (mi : i=a ∨ i=b ∨ i=c) (mj : j=a ∨ j=b ∨ j=c)
    {r₁ g₁ u w : Int} (h1 : r₁=A-i ∨ r₁=S.F-(A-i)) (m1 : g₁∈g)
    (c1 : 3≤S.occ g (r₁+g₁)) (mu : u∈g) (mw : w∈g) (m : S.mm115 (A-j) u w) : False := by
  have oA := S.occA115 t f
  have ei := S.triEntry113 f (S.rowAtom114 f mi) mi
  have ej := S.triEntry113 f (S.rowAtom114 f mj) mj
  have ni : S.inp g (A-i+i)=3 := by simpa using n
  have nj : S.inp g (A-j+j)=3 := by simpa using n
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ei,ni⟩
  have notA (r u : Int) (c : 3≤S.occ g (r+u)) : r+u≠A := fun e => by rw [e] at c;omega
  by_cases same : A-j=A-i
  · rw [same] at m
    exact S.heavyMM115 t vis nc f.hj ei ni h1 m1 (fun e => notA _ _ c1 (by omega)) c1 mu mw m
  by_cases co : A-j=S.F-(A-i)
  · rw [co] at m
    exact S.heavyMM115 t vis nc f.hj ei ni h1 m1 (fun e => notA _ _ c1 (by omega)) c1 mw mu
      (S.mmSwap115 t m)
  have x1 := S.heavyExcl115 t vis nc f.hj ei ni h1 m1 (fun e => notA _ _ c1 (by omega)) c1
  have x2 := S.mmExcl115 t vis nc f.hj ej nj mu mw m
  obtain ⟨u₁,w₁,a1,b1,n1⟩ := S.twoExcl115 x1 t.nd
  obtain ⟨u₂,w₂,a2,b2,n2⟩ := S.twoExcl115 x2 t.nd
  exact S.six113 t vis nc tri (fun e => same e.symm) co a1 b1 a2 b2 n1 n2

/-- Mixed-to-mixed inputs in two different row colours. -/
theorem costMM115 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (mi : i=a ∨ i=b ∨ i=c) (mj : j=a ∨ j=b ∨ j=c)
    (ne : A-j≠A-i) (co : A-j≠S.F-(A-i))
    {u w u' w' : Int} (mu : u∈g) (mw : w∈g) (mu' : u'∈g) (mw' : w'∈g)
    (m : S.mm115 (A-i) u w) (m' : S.mm115 (A-j) u' w') : False := by
  have ei := S.triEntry113 f (S.rowAtom114 f mi) mi
  have ej := S.triEntry113 f (S.rowAtom114 f mj) mj
  have ni : S.inp g (A-i+i)=3 := by simpa using n
  have nj : S.inp g (A-j+j)=3 := by simpa using n
  have tri : S.Triple113 g x := ⟨f.hj,_,_,ei,ni⟩
  obtain ⟨u₁,w₁,a1,b1,n1⟩ := S.twoExcl115 (S.mmExcl115 t vis nc f.hj ei ni mu mw m) t.nd
  obtain ⟨u₂,w₂,a2,b2,n2⟩ := S.twoExcl115 (S.mmExcl115 t vis nc f.hj ej nj mu' mw' m') t.nd
  exact S.six113 t vis nc tri (Ne.symm ne) co a1 b1 a2 b2 n1 n2

/-- E86 count_edges (2): a row isolated on the d side has its critical multiple
on x and d, with the word A+d = α_i i + θ x. -/
theorem dIso115 (f : S.Triad113 a b c x d A) {k : Nat} (eA : A=mult x k)
    (cx : S.Critical x (k+1)) (mi : i=a ∨ i=b ∨ i=c) (iso : S.isoD115 A x d i) :
    ∃ m θ : Nat, θ<k ∧ S.Critical i (m+1) ∧ A+d=mult i (m+1)+mult x θ := by
  have nd := f.nd
  simp at nd
  have hi := S.rowAtom114 f mi
  have hp := (f.rows i hi).mpr mi
  have ix : i≠x := (S.outside114 f mi).1
  have id : i≠d := (S.outside114 f mi).2
  obtain ⟨n,θ,w⟩ := S.twoWord113 (i:=i) (y:=x) (hp.1.2 _ f.hk.1 f.hk.2.1) (by
    intro z hz uz
    by_cases zi : z=i
    · exact .inl zi
    by_cases zx : z=x
    · exact .inr zx
    have zd : z≠d := by rintro rfl;exact S.noLoop hp.1 _ uz
    exact ((iso z hz zx zd zi) (S.via uz (by omega))).elim)
  have θk : θ<k := by
    by_cases le : k≤θ
    · have := S.atomOnly f.hk i hi (S.via (S.add (S.mult_mem hi.1 n)
        (S.diffMult f.hj.1 le)) (by omega))
      omega
    omega
  have e1 : mult i (n+1)=mult x (k-θ)+d := by
    have := mult_split x θ (k-θ)
    rw [show θ+(k-θ)=k by omega] at this
    rw [nextMult];omega
  obtain ⟨α,cr⟩ := S.criticalExists hi f.hk (Ne.symm id)
  have ud : S.Uses (mult i (n+1)) d := S.via (S.mult_mem f.hj.1 (k-θ)) (by omega)
  have ge : α≤n+1 := by
    apply Nat.le_of_not_lt
    intro lt
    exact (Ne.symm id) (S.shortSingle cr lt d f.hk ud)
  have αp := cr.1.1
  have le : n+1≤α := by
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨_,ww,hw,nw⟩ := cr.1
    have allx : ∀ b∈ww, b=x := by
      intro b mb
      have hb := hw.1 b mb
      have ub : S.Uses (mult i α) b := (S.fullSupport hb).mpr ⟨ww,hw,mb⟩
      have u2 : S.Uses (A+d-i) b := by
        unfold Uses at ub ⊢
        have := S.diffMult hi.1 (show α≤n by omega)
        exact S.via (S.add (S.add ub this) (S.mult_mem f.hj.1 θ)) (by omega)
      by_cases bi : b=i
      · exact (nw (bi ▸ mb)).elim
      by_cases bx : b=x
      · exact bx
      have bd : b≠d := by
        intro e
        rw [e] at u2
        exact S.noLoop hp.1 d (S.via u2 (by omega))
      exact ((iso b hb bx bd bi) (S.via u2 (by omega))).elim
    have ew : mult i α=mult x ww.length := by rw [←hw.2];exact allSame114 ww allx
    have big : k+1≤ww.length := by
      apply Nat.le_of_not_lt
      intro lt2
      exact ix (S.shortSingle cx lt2 i hi (by rw [←ew];exact S.usesPow hi αp))
    have := mult_split i α (n+1-α)
    rw [show α+(n+1-α)=n+1 by omega] at this
    have := mult_split x (k-θ) (ww.length-(k-θ))
    rw [show k-θ+(ww.length-(k-θ))=ww.length by omega] at this
    have := S.atomOnly f.hk i hi (S.via (S.add (S.usesPow hi (show 0<n+1-α by omega))
      (S.mult_mem f.hj.1 (ww.length-(k-θ)))) (by omega))
    omega
  have eq : α=n+1 := by omega
  subst eq
  exact ⟨n,θ,θk,cr,by rw [nextMult] at *;omega⟩

/-- A row isolated on the x side: A+x = u i + v d. -/
theorem xIso115 (f : S.Triad113 a b c x d A) (mi : i=a ∨ i=b ∨ i=c)
    (iso : S.isoX115 A x d i) :
    ∃ u v : Nat, A+x=mult i (u+1)+mult d v := by
  have hi := S.rowAtom114 f mi
  have hp := (f.rows i hi).mpr mi
  obtain ⟨n,m,w⟩ := S.twoWord113 (i:=i) (y:=d) (hp.1.2 _ f.hj.1 f.hj.2.1) (by
    intro z hz uz
    by_cases zi : z=i
    · exact .inl zi
    by_cases zd : z=d
    · exact .inr zd
    have zx : z≠x := by rintro rfl;exact S.noLoop hp.1 _ uz
    exact ((iso z hz zx zd zi) (S.via uz (by omega))).elim)
  exact ⟨n,m,by rw [nextMult];omega⟩

end
end P20.NS
