module

public import P20.MissingColour.Shift107

@[expose] public section

namespace P20.NS
variable (S : NS) {c k g η θ n m p q r w : Int}

/-! Aligned non-AS case: the pure part of S.
`n,m` are the two cores, `η` the common label, `K = F+c = η+n = θ+m`. -/

theorem coreAtoms (t : S.AlignedNG c k g η θ n m) {z : Int} :
    (z=n ∨ z=m) ↔ (z=c ∨ z=k) := by
  rcases t.order with ⟨a,b,_,_⟩|⟨a,b,_,_⟩ <;> subst a <;> subst b <;> omega

/-- An S-element that uses neither core divides `K` or is an external label plus `n`. -/
theorem alignedPure (t : S.AlignedNG c k g η θ n m) (hw : S.mem w)
    (hn : ¬ S.Uses w n) (hm : ¬ S.Uses w m) :
    S.mem (S.F+c-w) ∨ S.ExternalNG g (w-n) := by
  rcases (S.aperyNG t hw).mp ⟨hw,hn⟩ with a|a|a
  · exact .inl a
  · exact .inr a
  · exact (hm a.1).elim

/-- Every residual atom satisfies `r+m-n ∈ S`. -/
theorem residualShift (t : S.AlignedNG c k g η θ n m) (hr : S.Atom r)
    (rm : r≠m) : S.mem (r+m-n) := by
  obtain ⟨L,_,_,e⟩ := S.shiftPower t
  apply Classical.byContradiction
  intro no
  obtain ⟨j,_,eq⟩ := (e r hr.1).mp no
  cases j with
  | zero => rw [zeroMult] at eq; have := hr.2.1; omega
  | succ j =>
    rw [nextMult] at eq
    have s := hr.2.2 _ _ (S.mult_mem t.hm.1 j) t.hm.1 eq
    rcases s with s|s
    · apply rm; omega
    · have := t.hm.2.1; omega

/-- The chain: `θ+n = L·m` with `L ≥ 2`, and `s+m-n ∉ S` exactly on `0,m,…,(L-1)m`. -/
theorem chainData (t : S.AlignedNG c k g η θ n m) :
    ∃ L : Nat, 2≤L ∧ θ+n = mult m L ∧
      ∀ s, S.mem s → (¬ S.mem (s+m-n) ↔ ∃ j : Nat, j<L ∧ s=mult m j) := by
  obtain ⟨L,l,e,f⟩ := S.shiftPower t
  refine ⟨L,l,?_,f⟩
  have := t.second
  rw [nextMult] at e
  omega

/-- A divisor of a single-atom element is single in the same atom. -/
theorem singleDown (s : S.Single w r) (d : S.mem (w-q)) :
    S.Single q r := fun b hb u => s b hb (S.usesMore u d)

/-- More generally a nonzero element off the `m`-chain is shifted into `S` by `m-n`;
the exceptional elements are pure `m`-powers dividing `θ+n-m`. -/
theorem generalShift (t : S.AlignedNG c k g η θ n m) (hs : S.mem w)
    (no : ¬ S.mem (w+m-n)) : ∃ j : Nat, w = mult m j ∧ S.Single w m ∧ S.mem (θ+n-m-w) := by
  obtain ⟨L,l,e,f⟩ := S.chainData t
  obtain ⟨j,lj,eq⟩ := (f w hs).mp no
  obtain ⟨_,s⟩ := S.lastShift t
  have top : θ+n-m = mult m (L-1) := by
    have h := nextMult m (L-1)
    rw [show L-1+1=L by omega] at h
    omega
  have d : S.mem (θ+n-m-w) := by
    rw [top,eq]; exact S.diffMult t.hm.1 (by omega)
  exact ⟨j,eq,S.singleDown s d,d⟩

/-- The reflected label of an external `p` is external and its packet is `p+n`. -/
theorem reflectExternal (t : S.AlignedNG c k g η θ n m) (hp : S.ExternalNG g p) :
    S.ExternalNG g (η-p) ∧ S.F+c-(η-p) = p+n := by
  refine ⟨S.uniformReflect t.toPacketNG hp t.he t.shared,?_⟩
  have := t.first
  omega

/-- An extra `p+n` uses neither core. -/
theorem extraNoCore (t : S.AlignedNG c k g η θ n m) (hp : S.ExternalNG g p) :
    ¬ S.Uses (p+n) n ∧ ¬ S.Uses (p+n) m := by
  refine ⟨fun u => hp.1.1.1 (by unfold Uses at u; rw [show p+n-n=p by omega] at u; exact u),?_⟩
  intro u
  have e := S.onlyTop t hp.1.1 u
  have := hp.1.2
  have := hp.2
  rcases t.order with ⟨_,_,_,a⟩|⟨_,_,_,a⟩ <;> omega

/-- Every axis of an extra is a lower cover inside `[0,K]`, with a residual return. -/
theorem extraCover (t : S.AlignedNG c k g η θ n m) (hp : S.ExternalNG g p)
    (hr : S.Atom r) (u : S.Uses (p+n) r) :
    S.mem (S.F+c-(p+n-r)) ∧ r≠c ∧ r≠k ∧ S.mem (η-p+r) ∧
      ¬ S.Uses (η-p+r) c ∧ ¬ S.Uses (η-p+r) k ∧ ¬ S.Uses (η-p+r) r := by
  obtain ⟨q,e⟩ := S.reflectExternal t hp
  have d := t.deletion _ q r hr (by rw [e]; exact u)
  refine ⟨?_,d⟩
  have := t.first
  rw [show S.F+c-(p+n-r)=η-p+r by omega]
  exact d.2.2.1

/-- Every proper divisor of an extra divides `K`. -/
theorem extraDivisor (t : S.AlignedNG c k g η θ n m) (hp : S.ExternalNG g p)
    (hw : S.mem w) (d : S.mem (p+n-w)) (ne : w≠p+n) : S.mem (S.F+c-w) := by
  have pos := S.pos d
  obtain ⟨r,hr,u⟩ := S.pickDivisor d (by omega)
  have l : S.Uses (p+n) r := S.usesMore (show S.Uses (p+n-w+w) r by
    unfold Uses; rw [show p+n-w+w-r=p+n-w-r+w by omega]; exact S.add u hw)
    (by rw [show p+n-(p+n-w+w)=0 by omega]; exact S.zero)
  have c1 := (S.extraCover t hp hr l).1
  have z := S.add c1 u
  rw [show S.F+c-(p+n-r)+(p+n-w-r)=S.F+c-w by omega] at z
  exact z

/-- The two extras of a reflected pair add up to `K+n = (L+1)m`. -/
theorem pairSum (t : S.AlignedNG c k g η θ n m) :
    ∃ L : Nat, 2≤L ∧ ∀ p, (p+n)+(η-p+n) = mult m (L+1) := by
  obtain ⟨L,l,e,_⟩ := S.shiftPower t
  have := t.first
  exact ⟨L,l,fun p => by omega⟩

/-- Two PF numbers whose `n`-extras are pure powers of the same atom coincide. -/
theorem singleAxis (hp : S.PF p) (hq : S.PF q) (hr : S.Atom r) {i j : Nat}
    (a : p+n = mult r i) (b : q+n = mult r j) : p=q := by
  apply Classical.byContradiction
  intro ne
  rcases Nat.le_total i j with l|l
  · exact S.excludes hp hq ne (by rw [show q-p=mult r j-mult r i by omega]; exact S.diffMult hr.1 l)
  · exact S.excludes hq hp (Ne.symm ne) (by rw [show p-q=mult r i-mult r j by omega]; exact S.diffMult hr.1 l)

/-- The two kinds of pure elements are disjoint. -/
theorem pureExclusive (t : S.AlignedNG c k g η θ n m) (a : S.mem (S.F+c-w))
    (b : S.ExternalNG g (w-n)) : False := by
  have := t.first
  exact S.excludes b.1.1 t.he (by have := b.1.2; have := b.2; rcases t.order with ⟨_,_,h,_⟩|⟨_,_,h,_⟩ <;> omega)
    (by rw [show η-(w-n)=S.F+c-w by omega]; exact a)

/-- Apéry set of `S` at `n`: divisors of `K`, extras, and the chain `m,…,Lm`. -/
theorem aperyPartition (t : S.AlignedNG c k g η θ n m) :
    ∃ L : Nat, 2≤L ∧ θ+n = mult m L ∧ ∀ w, S.mem w →
      (S.Ap n w ↔ S.mem (S.F+c-w) ∨ S.ExternalNG g (w-n) ∨
        ∃ j : Nat, 1≤j ∧ j≤L ∧ w = mult m j) := by
  obtain ⟨L,l,e,_⟩ := S.chainData t
  refine ⟨L,l,e,fun w hw => ?_⟩
  rw [S.aperyNG t hw]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  obtain ⟨_,s⟩ := S.lastShift t
  constructor
  · rintro ⟨u,d⟩
    have top : θ+n-m = mult m (L-1) := by
      have h := nextMult m (L-1)
      rw [show L-1+1=L by omega] at h
      omega
    have s' : S.Single (w-m) m := S.singleDown s (q:=w-m) (by rw [show θ+n-m-(w-m)=θ+n-w by omega]; exact d)
    obtain ⟨j,r⟩ := S.onlyMult u s'
    refine ⟨j+1,by omega,?_,by rw [nextMult]; omega⟩
    apply Classical.byContradiction
    intro no
    have := strictMult t.hm.2.1 (show L < j+1 by omega)
    rw [nextMult] at this
    have := S.pos d
    omega
  · rintro ⟨j,a,b,r⟩
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    refine ⟨?_,?_⟩
    · unfold Uses; rw [r,nextMult,show mult m i+m-m=mult m i by omega]; exact S.mult_mem t.hm.1 i
    · rw [e,r]; exact S.diffMult t.hm.1 b
end P20.NS
