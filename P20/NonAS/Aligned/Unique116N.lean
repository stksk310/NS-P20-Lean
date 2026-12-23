module

public import P20.NonAS.Aligned.Orbit116N

@[expose] public section

namespace P20.NS
variable (S : NS) {c k g η θ n m p w x r a a1 a2 a3 K : Int} {α β γ : Nat}

/-! Aligned non-AS case when `K = F+c` has a unique factorization in the residual atoms.
Then every extra `p+n` is a pure power `(e+1)·a` of a residual atom (an outer corner of
`Div K`), and a non-fixed reflected pair would force `K` to use the core `n`. -/

theorem natMul (ha : S.mem a) (i : Nat) : S.mem ((i:Int)*a) := by
  induction i with
  | zero => simpa using S.zero
  | succ i ih =>
    rw [show ((i+1:Nat):Int)*a = (i:Int)*a + a by push_cast; rw [Int.add_mul, Int.one_mul]]
    exact S.add ih ha

theorem memRep (h1 : S.mem a1) (h2 : S.mem a2) (h3 : S.mem a3) (i j l : Nat) :
    S.mem ((i:Int)*a1+(j:Int)*a2+(l:Int)*a3) :=
  S.add (S.add (S.natMul h1 i) (S.natMul h2 j)) (S.natMul h3 l)

/-- An element using neither `c` nor `k` is a combination of the three other atoms. -/
theorem pureRepr (cover : ∀ z, S.Atom z → z=c ∨ z=k ∨ z=a1 ∨ z=a2 ∨ z=a3)
    (hw : S.mem w) (uc : ¬ S.Uses w c) (uk : ¬ S.Uses w k) :
    ∃ i j l : Nat, w = (i:Int)*a1+(j:Int)*a2+(l:Int)*a3 := by
  suffices h : ∀ N : Nat, ∀ w, w.toNat ≤ N → S.mem w → ¬ S.Uses w c → ¬ S.Uses w k →
      ∃ i j l : Nat, w = (i:Int)*a1+(j:Int)*a2+(l:Int)*a3 from h _ w (Nat.le_refl _) hw uc uk
  intro N
  induction N with
  | zero =>
    intro w hN hw _ _
    have := S.pos hw
    exact ⟨0,0,0,by simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]; omega⟩
  | succ N ih =>
    intro w hN hw uc uk
    have := S.pos hw
    by_cases w0 : w = 0
    · exact ⟨0,0,0,by simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]; omega⟩
    obtain ⟨z,hz,u⟩ := S.pickDivisor hw (by omega)
    have zp := hz.2.1
    have back : S.mem (w-(w-z)) := by rw [show w-(w-z)=z by omega]; exact hz.1
    obtain ⟨i,j,l,e⟩ := ih (w-z) (by omega) u
      (fun h => uc (S.usesMore h back)) (fun h => uk (S.usesMore h back))
    rcases cover z hz with e1|e1|e1|e1|e1
    · rw [e1] at u; exact (uc u).elim
    · rw [e1] at u; exact (uk u).elim
    · exact ⟨i+1,j,l,by rw [e1] at e; push_cast; rw [Int.add_mul, Int.one_mul]; omega⟩
    · exact ⟨i,j+1,l,by rw [e1] at e; push_cast; rw [Int.add_mul, Int.one_mul]; omega⟩
    · exact ⟨i,j,l+1,by rw [e1] at e; push_cast; rw [Int.add_mul, Int.one_mul]; omega⟩

/-- Unique factorization of `K` in the residual atoms. -/
structure UniqueK116N (c k a1 a2 a3 K : Int) (α β γ : Nat) : Prop where
  cover : ∀ z, S.Atom z → z=c ∨ z=k ∨ z=a1 ∨ z=a2 ∨ z=a3
  h1 : S.Atom a1
  h2 : S.Atom a2
  h3 : S.Atom a3
  eK : K = (α:Int)*a1+(β:Int)*a2+(γ:Int)*a3
  uq : ∀ i j l i' j' l' : Nat,
    ((i:Int)*a1+(j:Int)*a2+(l:Int)*a3)+((i':Int)*a1+(j':Int)*a2+(l':Int)*a3) = K →
    i+i'=α ∧ j+j'=β ∧ l+l'=γ

/-- Any representation of a divisor of `K` lies below the unique one. -/
theorem divBound (cover : ∀ z, S.Atom z → z=c ∨ z=k ∨ z=a1 ∨ z=a2 ∨ z=a3)
    (kc : ¬ S.Uses K c) (kk : ¬ S.Uses K k)
    (uq : ∀ i j l i' j' l' : Nat,
      ((i:Int)*a1+(j:Int)*a2+(l:Int)*a3)+((i':Int)*a1+(j':Int)*a2+(l':Int)*a3) = K →
      i+i'=α ∧ j+j'=β ∧ l+l'=γ)
    {i j l : Nat} (hw : S.mem w) (hd : S.mem (K-w))
    (e : w = (i:Int)*a1+(j:Int)*a2+(l:Int)*a3) : i≤α ∧ j≤β ∧ l≤γ := by
  have back : S.mem (K-(K-w)) := by rw [show K-(K-w)=w by omega]; exact hw
  obtain ⟨i',j',l',e'⟩ := S.pureRepr cover hd
    (fun h => kc (S.usesMore h back)) (fun h => kk (S.usesMore h back))
  have := uq i j l i' j' l' (by rw [← e, ← e']; omega)
  omega

theorem fitsMem (h1 : S.mem a1) (h2 : S.mem a2) (h3 : S.mem a3)
    (eK : K = (α:Int)*a1+(β:Int)*a2+(γ:Int)*a3) {I J L : Nat}
    (hx : x = (I:Int)*a1+(J:Int)*a2+(L:Int)*a3) (hI : I ≤ α) (hJ : J ≤ β) (hL : L ≤ γ) :
    S.mem (K-x) := by
  obtain ⟨d1,e1⟩ := Nat.exists_eq_add_of_le hI
  obtain ⟨d2,e2⟩ := Nat.exists_eq_add_of_le hJ
  obtain ⟨d3,e3⟩ := Nat.exists_eq_add_of_le hL
  subst e1 e2 e3
  have := S.memRep h1 h2 h3 d1 d2 d3
  rw [show K-x = (d1:Int)*a1+(d2:Int)*a2+(d3:Int)*a3 by
    rw [eK, hx]; simp only [Int.natCast_add, Int.add_mul]; omega]
  exact this

theorem kNoCore (t : S.AlignedNG c k g η θ n m) :
    ¬ S.Uses (S.F+c) c ∧ ¬ S.Uses (S.F+c) k := by
  have e := t.eq
  constructor
  · unfold Uses; rw [show S.F+c-c=S.F by omega]; exact S.gap
  · unfold Uses; rw [show S.F+c-k=g by omega]; exact t.label.1.1

theorem extraCK (t : S.AlignedNG c k g η θ n m) (hp : S.ExternalNG g p) :
    ¬ S.Uses (p+n) c ∧ ¬ S.Uses (p+n) k := by
  obtain ⟨a,b⟩ := S.extraNoCore t hp
  rcases t.order with ⟨e1,e2,_,_⟩|⟨e1,e2,_,_⟩
  · rw [e1] at a b ⊢; rw [e2] at b; exact ⟨a,b⟩
  · rw [e1] at a b ⊢; rw [e2] at b; exact ⟨b,a⟩

/-- Removing one atom `r` from an extra leaves a divisor of `K`, hence a small representation. -/
theorem coverDiv (t : S.AlignedNG c k g η θ n m) (u : S.UniqueK116N c k a1 a2 a3 (S.F+c) α β γ)
    (hp : S.ExternalNG g p) (hr : S.Atom r) {i j l : Nat}
    (hx : p+n-r = (i:Int)*a1+(j:Int)*a2+(l:Int)*a3) : i≤α ∧ j≤β ∧ l≤γ := by
  have hw : S.mem (p+n-r) := by rw [hx]; exact S.memRep u.h1.1 u.h2.1 u.h3.1 i j l
  have d := S.extraDivisor t hp hw (by rw [show p+n-(p+n-r)=r by omega]; exact hr.1)
    (by have := hr.2.1; omega)
  exact S.divBound u.cover (S.kNoCore t).1 (S.kNoCore t).2 u.uq hw d hx

/-- Every extra is an outer corner `(e+1)·a` of `Div K` along one residual axis. -/
theorem extraPower (t : S.AlignedNG c k g η θ n m) (u : S.UniqueK116N c k a1 a2 a3 (S.F+c) α β γ)
    (hp : S.ExternalNG g p) :
    p+n = (α:Int)*a1+a1 ∨ p+n = (β:Int)*a2+a2 ∨ p+n = (γ:Int)*a3+a3 := by
  obtain ⟨q,e⟩ := S.reflectExternal t hp
  have pk := t.packet _ q
  rw [e] at pk
  obtain ⟨uc,uk⟩ := S.extraCK t hp
  obtain ⟨i,j,l,ex⟩ := S.pureRepr u.cover pk.1 uc uk
  have nd : ¬ S.mem (S.F+c-(p+n)) := by
    rw [show S.F+c-(p+n) = η-p by have := t.first; omega]; exact q.1.1.1
  have pos := pk.2.1
  have fit := fun {I J L : Nat} (hx : p+n = (I:Int)*a1+(J:Int)*a2+(L:Int)*a3)
    (hI : I ≤ α) (hJ : J ≤ β) (hL : L ≤ γ) =>
    nd (S.fitsMem u.h1.1 u.h2.1 u.h3.1 u.eK hx hI hJ hL)
  have c1 := fun {i j l : Nat} (hx : p+n-a1 = (i:Int)*a1+(j:Int)*a2+(l:Int)*a3) =>
    S.coverDiv t u hp u.h1 hx
  have c2 := fun {i j l : Nat} (hx : p+n-a2 = (i:Int)*a1+(j:Int)*a2+(l:Int)*a3) =>
    S.coverDiv t u hp u.h2 hx
  have c3 := fun {i j l : Nat} (hx : p+n-a3 = (i:Int)*a1+(j:Int)*a2+(l:Int)*a3) =>
    S.coverDiv t u hp u.h3 hx
  try simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero, Int.add_mul, Int.one_mul,
    Int.zero_mul] at c1 c2 c3 fit
  rcases i with _|i <;> rcases j with _|j <;> rcases l with _|l <;>
    simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero, Int.add_mul, Int.one_mul,
      Int.zero_mul] at ex
  · omega
  · have := @c3 0 0 l (by simp only [Int.natCast_zero, Int.zero_mul]; omega)
    by_cases h : l+1 ≤ γ
    · exact (@fit 0 0 (l+1) (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega) (Nat.zero_le _) (Nat.zero_le _) h).elim
    · have : l = γ := by omega
      subst this; exact .inr (.inr (by omega))
  · have := @c2 0 j 0 (by simp only [Int.natCast_zero, Int.zero_mul]; omega)
    by_cases h : j+1 ≤ β
    · exact (@fit 0 (j+1) 0 (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega) (Nat.zero_le _) h (Nat.zero_le _)).elim
    · have : j = β := by omega
      subst this; exact .inr (.inl (by omega))
  · have x2 := @c2 0 j (l+1) (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
    have x3 := @c3 0 (j+1) l (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
    exact (@fit 0 (j+1) (l+1) (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega) (Nat.zero_le _) (by omega) (by omega)).elim
  · have := @c1 i 0 0 (by simp only [Int.natCast_zero, Int.zero_mul]; omega)
    by_cases h : i+1 ≤ α
    · exact (@fit (i+1) 0 0 (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega) h (Nat.zero_le _) (Nat.zero_le _)).elim
    · have : i = α := by omega
      subst this; exact .inl (by omega)
  · have x1 := @c1 i 0 (l+1) (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
    have x3 := @c3 (i+1) 0 l (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
    exact (@fit (i+1) 0 (l+1) (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega) (by omega) (Nat.zero_le _) (by omega)).elim
  · have x1 := @c1 i (j+1) 0 (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
    have x2 := @c2 (i+1) j 0 (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
    exact (@fit (i+1) (j+1) 0 (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega) (by omega) (by omega) (Nat.zero_le _)).elim
  · have x1 := @c1 i (j+1) (l+1) (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
    have x2 := @c2 (i+1) j (l+1) (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega)
    exact (@fit (i+1) (j+1) (l+1) (by simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero,
        Int.add_mul, Int.one_mul, Int.zero_mul]; omega) (by omega) (by omega) (by omega)).elim

/-- Two different outer corners cannot be reflected partners: their sum would make `K` use `n`. -/
theorem mixAux {b e : Int} {A' B' C' : Nat} (ha : S.mem a) (hb : S.mem b) (he : S.mem e)
    (hK : ¬ S.mem (K-n)) (eK : K = (A':Int)*a+(B':Int)*b+(C':Int)*e)
    (A1 : 1 ≤ A') (B1 : 1 ≤ B')
    (sum : ((A':Int)*a+a)+((B':Int)*b+b) = K+n) : False := by
  obtain ⟨x,ex⟩ := Nat.exists_eq_add_of_le A1
  obtain ⟨y,ey⟩ := Nat.exists_eq_add_of_le B1
  subst ex ey
  apply hK
  have := S.memRep ha hb he x y (C'+C')
  rw [show K-n = (x:Int)*a+(y:Int)*b+((C'+C':Nat):Int)*e by
    simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at eK sum ⊢; omega]
  exact this

/-- With a unique factorization of `K`, every external label is the fixed point of the
reflection `p ↦ η-p`. -/
theorem externalFixed (t : S.AlignedNG c k g η θ n m)
    (u : S.UniqueK116N c k a1 a2 a3 (S.F+c) α β γ) (hp : S.ExternalNG g p) : η-p = p := by
  obtain ⟨q,e⟩ := S.reflectExternal t hp
  have fst := t.first
  have hx := S.extraPower t u hp
  have hy := S.extraPower t u q
  have px := (t.packet _ q).2.2
  rw [e] at px
  have py := (t.packet _ hp).2.2
  rw [show S.F+c-p = η-p+n by omega] at py
  have hK : ¬ S.mem (S.F+c-n) := by rw [show S.F+c-n=η by omega]; exact t.he.1
  have eK := u.eK
  have one : ∀ {z : Int} {E : Nat}, S.Atom z → ¬ S.Atom ((E:Int)*z+z) → 1 ≤ E := by
    intro z E hz h
    apply Classical.byContradiction
    intro no
    have : E = 0 := by omega
    subst this
    apply h
    rw [show ((0:Nat):Int)*z+z = z by simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add]]
    exact hz
  have m1 := u.h1.1
  have m2 := u.h2.1
  have m3 := u.h3.1
  rcases hx with x|x|x <;> rcases hy with y|y|y
  · omega
  · exact (S.mixAux (b:=a2) (e:=a3) (A':=α) (B':=β) (C':=γ) m1 m2 m3 hK eK
      (one u.h1 (x ▸ px)) (one u.h2 (y ▸ py)) (by omega)).elim
  · exact (S.mixAux (b:=a3) (e:=a2) (A':=α) (B':=γ) (C':=β) m1 m3 m2 hK (by omega)
      (one u.h1 (x ▸ px)) (one u.h3 (y ▸ py)) (by omega)).elim
  · exact (S.mixAux (b:=a1) (e:=a3) (A':=β) (B':=α) (C':=γ) m2 m1 m3 hK (by omega)
      (one u.h2 (x ▸ px)) (one u.h1 (y ▸ py)) (by omega)).elim
  · omega
  · exact (S.mixAux (b:=a3) (e:=a1) (A':=β) (B':=γ) (C':=α) m2 m3 m1 hK (by omega)
      (one u.h2 (x ▸ px)) (one u.h3 (y ▸ py)) (by omega)).elim
  · exact (S.mixAux (b:=a1) (e:=a2) (A':=γ) (B':=α) (C':=β) m3 m1 m2 hK (by omega)
      (one u.h3 (x ▸ px)) (one u.h1 (y ▸ py)) (by omega)).elim
  · exact (S.mixAux (b:=a2) (e:=a1) (A':=γ) (B':=β) (C':=α) m3 m2 m1 hK (by omega)
      (one u.h3 (x ▸ px)) (one u.h2 (y ▸ py)) (by omega)).elim
  · omega

/-- **Unique factorization closes the aligned case**: all external labels coincide. -/
theorem uniqueOrbit116N (t : S.AlignedNG c k g η θ n m)
    (u : S.UniqueK116N c k a1 a2 a3 (S.F+c) α β γ) :
    ∀ p q, S.ExternalNG g p → S.ExternalNG g q → q=p ∨ q=η-p := by
  intro p q hp hq
  have := S.externalFixed t u hp
  have := S.externalFixed t u hq
  exact .inl (by omega)

theorem uniqueBound116N (t : S.AlignedNG c k g η θ n m)
    (u : S.UniqueK116N c k a1 a2 a3 (S.F+c) α β γ) : S.Bound 4 :=
  S.orbitBound (S.uniqueOrbit116N t u)

end P20.NS
