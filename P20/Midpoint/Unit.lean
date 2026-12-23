module

public import P20.Midpoint.Binary

@[expose] public section

namespace P20.NS
variable (S : NS)
variable {f a x y i j k r s : Int} {l : List Int}

/-- The midpoint version of the unit-column bound. -/
theorem unitBound (g : S.Frame y x i j k) (p0 : S.P (y-x)) (hl : S.Complete l)
    (asym : S.AS) (all : S.AllColumns) (mid : f+f=S.F) (hf : S.P f) : l.length≤4 := by
  apply Nat.le_of_not_lt
  intro big
  obtain ⟨t,w⟩ := S.unitEstimate g p0 hl asym all big
  by_cases h : S.Both x y (y+y)
  · have narrow := w h
    obtain ⟨e,_⟩ := S.narrowInput g p0 h
    obtain ⟨m,em⟩ := S.onlyMult (p0.1.2 y g.ha.1 g.ha.2.1) e.2.2
    have d : Doubled x y := ⟨m+1,by rw [nextMult]; omega⟩
    have vi := S.narrowCount hl g.hx g.ha d i
    have vj := S.narrowCount hl g.hx g.ha d j
    have vk := S.narrowCount hl g.hx g.ha d k
    have sm : l.length≤5 := by omega
    have ni : i∉[x,y] := by simp [Ne.symm (Frame.dxi S g),Ne.symm (Frame.dai S g)]
    have nj : j∉[x,y] := by simp [Ne.symm (Frame.dxj S g),Ne.symm (Frame.daj S g)]
    have nk : k∉[x,y] := by simp [Ne.symm (Frame.dxk S g),Ne.symm (Frame.dak S g)]
    have ij := S.notTwice hl sm g.hx g.ha d asym mid hf p0 g.hi g.hj ni nj (Frame.dij S g)
    have ik := S.notTwice hl sm g.hx g.ha d asym mid hf p0 g.hi g.hk ni nk (Frame.dik S g)
    have jk := S.notTwice hl sm g.hx g.ha d asym mid hf p0 g.hj g.hk nj nk (Frame.djk S g)
    omega
  have vi := S.broadCount hl g.hx g.ha h p0 i
  have vj := S.broadCount hl g.hx g.ha h p0 j
  have vk := S.broadCount hl g.hx g.ha h p0 k
  omega

theorem unitWitness (all : S.AllColumns) (no : ¬S.Thick) :
    ∃ y x, S.Atom y ∧ S.Atom x ∧ y≠x ∧ S.P (y-x) := by
  apply Classical.byContradiction
  intro h
  apply no
  intro y hy n c
  obtain ⟨p,b,t⟩ := all y hy
  obtain ⟨hp,hb,m,d,e⟩ := (S.entryIff hy).mp t
  have l := Nat.succ.inj (S.criticalUnique c d)
  have a := S.pfPositive hp.1
  have z := hb.2.1
  by_cases k : m=0
  · rw [k,zeroMult] at e; omega
  by_cases j : m=1
  · rw [j,show mult y 1=0+y from rfl] at e
    exact (h ⟨y,b,hy,hb,by omega,(show p=y-b by omega) ▸ hp⟩).elim
  omega

theorem unitMidpoint (u : S.Isolated f a x) (no : ¬S.Thick)
    (hl : S.Complete l) : l.length≤4 := by
  obtain ⟨y,z,hy,hz,d,h⟩ := S.unitWitness u.full no
  obtain ⟨i,j,k,g⟩ := S.frameExists u.five hy hz d
  exact S.unitBound g h hl u.asy u.full u.mid u.hf

theorem pairOutside (u : S.Isolated f a x) :
    ∃ r s, S.P r ∧ S.P s ∧ r+s=S.F ∧ r≠f := by
  have d : a≠x := by
    intro t
    have w := S.atSingle u.hf.1 u.ha u.fa
    subst x
    exact S.noLoop u.hf.1 a w
  obtain ⟨r,s,_,hr,hs,e,df,_⟩ := S.outerPair u u.ha d
  exact ⟨r,s,hr,hs,e,df⟩

theorem shortWithMiddle (u : S.Isolated f a x) (hl : S.Complete l) (short : l.length≤4)
    (hr : S.P r) (hs : S.P s) (pair : r+s=S.F) (df : r≠f) : S.Bound 4 := by
  intro L nd pf
  apply subLength L [r,f,s,S.F] nd
  intro p mem
  by_cases last : p=S.F
  · simp [last]
  have hp : S.P p := ⟨pf p mem,last⟩
  have mid := u.mid
  have hq := S.reflect u.asy hp
  apply Classical.byContradiction
  intro z
  simp at z
  have nn : [r,f,s,p,S.F-p].Nodup := by simp; omega
  have t := subLength _ l nn (by
    intro b hb
    apply (hl.2 b).mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl
    exact hr
    exact u.hf
    exact hs
    exact hp
    exact hq)
  exact Nat.not_succ_le_self 4 (Nat.le_trans t short)

/-- E101-M and E101-A for the very same labels. -/
theorem isolatedTogether (u : S.Isolated f a x) (th : S.Thick) :
    ∃ i j k r s, S.Frame a x i j k ∧ S.P r ∧ S.P s ∧ r+s=S.F ∧ r≠f ∧
      S.Entry r a k ∧ S.Entry s k i ∧ S.Entry r i j ∧ S.Entry s i a ∧ S.ExactPF4 r f s := by
  obtain ⟨i,j,k,r,s,g,hr,hs,pair,df,ra,sk,ri,si⟩ := S.fourReturns u th
  obtain ⟨_,_,t⟩ := S.isolatedThick u th
  exact ⟨i,j,k,r,s,g,hr,hs,pair,df,ra,sk,ri,si,S.exactPF hr u.hf hs u.mid pair df t.1⟩

/-- E101-I. No lower bound on the critical indices is assumed. -/
theorem isolatedMidpoint (u : S.Isolated f a x) :
    ∃ r s, S.P r ∧ S.P s ∧ r+s=S.F ∧ r≠f ∧ S.ExactPF4 r f s := by
  obtain ⟨r,s,hr,hs,pair,df⟩ := S.pairOutside u
  refine ⟨r,s,hr,hs,pair,df,S.exactPF hr u.hf hs u.mid pair df ?_⟩
  by_cases th : S.Thick
  · obtain ⟨_,_,h⟩ := S.isolatedThick u th
    exact h.1
  obtain ⟨l,h⟩ := S.pfList
  exact S.shortWithMiddle u h (S.unitMidpoint u th h) hr hs pair df

theorem isolatedType (u : S.Isolated f a x) : S.Bound 4 ∧ ¬S.Bound 3 := by
  obtain ⟨r,s,hr,hs,_,_,b,d,_⟩ := S.isolatedMidpoint u
  refine ⟨b,?_⟩
  intro three
  have v := three [r,f,s,S.F] d (by
    intro p t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl
    exact hr.1
    exact u.hf.1
    exact hs.1
    exact S.lastPF)
  exact Nat.not_succ_le_self 3 v

end P20.NS
