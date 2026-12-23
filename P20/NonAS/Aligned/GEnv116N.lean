module

public import P20.NonAS.Aligned.GDepth116N

@[expose] public section

namespace P20.NS
open P20.Knap116N
variable {S : NS} {c k g : Int} {L : Nat}

namespace GSet
variable (G : S.GSet c k g L)
include G

/-- residual atoms are pure. -/
theorem atomPure {a : Int} (ha : S.Atom a) (hc : a ≠ c) (hk : a ≠ k) : Pure S c k a := by
  refine ⟨⟨ha.1, fun h => ?_⟩, fun h => ?_⟩
  · rcases ha.2.2 _ _ h G.hk.1 (by omega) with e | e
    · exact hk (by omega)
    · have := G.kpos; omega
  · unfold Uses at h
    rcases ha.2.2 _ _ h G.hc.1 (by omega) with e | e
    · exact hc (by omega)
    · have := G.cpos; omega

/-- adding a pure element of positive depth adds depths. -/
theorem addAtom {M a : Int} {D d : Nat} (hD : (D:Int) ≤ k - L - 1) (hd : (d:Int) ≤ k - L - 1)
    (d1 : 0 < d) (eM : M = pt S c k D) (ea : a = pt S c k d) (hp : Pure S c k (M + a)) :
    ((D + d : Nat) : Int) ≤ k - L - 1 ∧ M + a = pt S c k (D + d) := by
  obtain ⟨w, hw, ew⟩ := G.depOf hp
  have := G.addDep hD hd hw d1 (by rw [← eM, ← ea, ← ew])
  subst this
  exact ⟨hw, ew⟩

/-- depth of a monomial in three pure atoms. -/
theorem monoDep {a1 a2 a3 : Int} {d1 d2 d3 : Nat}
    (m1 : S.mem a1) (m2 : S.mem a2) (m3 : S.mem a3)
    (b1 : (d1:Int) ≤ k - L - 1) (b2 : (d2:Int) ≤ k - L - 1) (b3 : (d3:Int) ≤ k - L - 1)
    (p1 : 0 < d1) (p2 : 0 < d2) (p3 : 0 < d3)
    (e1 : a1 = pt S c k d1) (e2 : a2 = pt S c k d2) (e3 : a3 = pt S c k d3) :
    ∀ i j l : Nat, Pure S c k ((i:Int)*a1+(j:Int)*a2+(l:Int)*a3) →
      ((i*d1 + j*d2 + l*d3 : Nat) : Int) ≤ k - L - 1 ∧
      (i:Int)*a1+(j:Int)*a2+(l:Int)*a3 = pt S c k (i*d1 + j*d2 + l*d3) := by
  suffices H : ∀ n i j l : Nat, i + j + l = n → Pure S c k ((i:Int)*a1+(j:Int)*a2+(l:Int)*a3) →
      ((i*d1 + j*d2 + l*d3 : Nat) : Int) ≤ k - L - 1 ∧
      (i:Int)*a1+(j:Int)*a2+(l:Int)*a3 = pt S c k (i*d1 + j*d2 + l*d3) from
    fun i j l => H _ i j l rfl
  intro n
  induction n with
  | zero =>
    intro i j l e hp
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ l = 0 := by omega
    simp only [Nat.zero_mul, Nat.add_zero, Int.natCast_zero, Int.zero_mul, Int.add_zero]
    exact ⟨by have := G.nBound; omega, G.pt0.symm⟩
  | succ n ih =>
    intro i j l e hp
    have mM := S.memRep m1 m2 m3
    by_cases hi : 0 < i
    · obtain ⟨i', rfl⟩ : ∃ i', i = i'+1 := ⟨i-1, by omega⟩
      have eq : ((i'+1:Nat):Int)*a1+(j:Int)*a2+(l:Int)*a3 = ((i':Int)*a1+(j:Int)*a2+(l:Int)*a3) + a1 := by
        push_cast; rw [Int.add_mul, Int.one_mul]; omega
      have hp' := GSet.pureDown hp m1 (by rw [eq, show (i':Int)*a1+(j:Int)*a2+(l:Int)*a3 + a1 - a1 = (i':Int)*a1+(j:Int)*a2+(l:Int)*a3 by omega]; exact mM i' j l)
      rw [eq, show (i':Int)*a1+(j:Int)*a2+(l:Int)*a3 + a1 - a1 = (i':Int)*a1+(j:Int)*a2+(l:Int)*a3 by omega] at hp'
      obtain ⟨b, e'⟩ := ih i' j l (by omega) hp'
      rw [eq] at hp ⊢
      have := G.addAtom b b1 p1 e' e1 hp
      rw [show (i'+1)*d1 + j*d2 + l*d3 = (i'*d1 + j*d2 + l*d3) + d1 by rw [Nat.succ_mul]; omega]
      exact this
    by_cases hj : 0 < j
    · obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
      have eq : (i:Int)*a1+((j'+1:Nat):Int)*a2+(l:Int)*a3 = ((i:Int)*a1+(j':Int)*a2+(l:Int)*a3) + a2 := by
        push_cast; rw [Int.add_mul, Int.one_mul]; omega
      have hp' := GSet.pureDown hp m2 (by rw [eq, show (i:Int)*a1+(j':Int)*a2+(l:Int)*a3 + a2 - a2 = (i:Int)*a1+(j':Int)*a2+(l:Int)*a3 by omega]; exact mM i j' l)
      rw [eq, show (i:Int)*a1+(j':Int)*a2+(l:Int)*a3 + a2 - a2 = (i:Int)*a1+(j':Int)*a2+(l:Int)*a3 by omega] at hp'
      obtain ⟨b, e'⟩ := ih i j' l (by omega) hp'
      rw [eq] at hp ⊢
      have := G.addAtom b b2 p2 e' e2 hp
      rw [show i*d1 + (j'+1)*d2 + l*d3 = (i*d1 + j'*d2 + l*d3) + d2 by rw [Nat.succ_mul]; omega]
      exact this
    have hl : 0 < l := by omega
    obtain ⟨l', rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
    have eq : (i:Int)*a1+(j:Int)*a2+((l'+1:Nat):Int)*a3 = ((i:Int)*a1+(j:Int)*a2+(l':Int)*a3) + a3 := by
      push_cast; rw [Int.add_mul, Int.one_mul]; omega
    have hp' := GSet.pureDown hp m3 (by rw [eq, show (i:Int)*a1+(j:Int)*a2+(l':Int)*a3 + a3 - a3 = (i:Int)*a1+(j:Int)*a2+(l':Int)*a3 by omega]; exact mM i j l')
    rw [eq, show (i:Int)*a1+(j:Int)*a2+(l':Int)*a3 + a3 - a3 = (i:Int)*a1+(j:Int)*a2+(l':Int)*a3 by omega] at hp'
    obtain ⟨b, e'⟩ := ih i j l' (by omega) hp'
    rw [eq] at hp ⊢
    have := G.addAtom b b3 p3 e' e3 hp
    rw [show i*d1 + j*d2 + (l'+1)*d3 = (i*d1 + j*d2 + l'*d3) + d3 by rw [Nat.succ_mul]; omega]
    exact this

/-- the knapsack value: `t·a1 = pt t + G t · k`. -/
noncomputable def gval (S : NS) (c k a1 : Int) (t : Nat) : Nat := (((t:Int)*a1 - pt S c k t)/k).toNat

theorem gvalSpec {a1 : Int} (h1 : S.mem a1) (e1 : a1 = pt S c k 1) {t : Nat}
    (ht : (t:Int) ≤ k - L - 1) (b1 : (1:Int) ≤ k - L - 1) :
    (t:Int)*a1 = pt S c k t + (gval S c k a1 t : Int)*k := by
  have kp := G.kpos
  obtain ⟨_, z1, ez1⟩ := G.ptSpec (t := 1) b1
  obtain ⟨hp, zt, ezt⟩ := G.ptSpec ht
  have eq : (t:Int)*a1 = pt S c k t + ((t:Int)*z1 - zt)*k := by
    have : (t:Int)*(z1*k) = (t:Int)*z1*k := (Int.mul_assoc _ _ _).symm
    rw [e1, ez1, ezt]; simp only [Int.natCast_one, Int.one_mul, Int.mul_add, Int.sub_mul]; omega
  have nn := G.apLe hp.1 (S.natMul h1 t) eq
  have : ((t:Int)*a1 - pt S c k t)/k = (t:Int)*z1 - zt := by
    rw [show (t:Int)*a1 - pt S c k t = ((t:Int)*z1 - zt)*k by omega]
    exact Int.mul_ediv_cancel _ (by omega)
  unfold gval; rw [this, Int.toNat_of_nonneg nn]; omega

/-- strict gain: adding an item to an extra leaves the Apéry set. -/
theorem itemGain {a1 u p : Int} {a du v : Nat} (h1 : S.mem a1) (e1 : a1 = pt S c k 1)
    (b1 : (1:Int) ≤ k - L - 1) (hu : S.mem u) (u0 : 0 < u)
    (eu : u = (du:Int)*a1 - (v:Int)*k) (hp : S.ExternalNG g p)
    (ha : (a:Int) ≤ k - L - 1) (ea : p + k = pt S c k a) (hb : ((a+du : Nat):Int) ≤ k - L - 1) :
    gval S c k a1 a + v < gval S c k a1 (a+du) := by
  have kp := G.kpos
  have ga := G.gvalSpec h1 e1 ha b1
  have gb := G.gvalSpec h1 e1 hb b1
  have hM : S.mem (pt S c k a + u) := by rw [← ea]; exact S.add (hp.1.1.2 k G.hk.1 kp) hu
  have eqM : pt S c k a + u = pt S c k (a+du) +
      ((gval S c k a1 (a+du) : Int) - gval S c k a1 a - v)*k := by
    push_cast at gb; rw [Int.add_mul] at gb; rw [Int.sub_mul, Int.sub_mul]; omega
  have nn := G.apLe (G.ptSpec hb).1.1 hM eqM
  refine Nat.lt_of_le_of_ne (by omega) fun hne => ?_
  have e0 : pt S c k a + u = pt S c k (a+du) := by
    rw [eqM, show (gval S c k a1 (a+du) : Int) - gval S c k a1 a - v = 0 by omega]; simp
  have hpure := (G.ptSpec hb).1
  rw [← e0] at hpure
  rcases (G.part _ hM).mp hpure.1 with d | x | ⟨j, j1, _, ej⟩
  · apply G.excl (p+k) (by rw [show S.F+c-(p+k) = S.F+c-(pt S c k a+u) + u by omega]; exact S.add d hu)
    rw [show p+k-k = p by omega]; exact hp
  · apply S.excludes hp.1.1 x.1.1 (by omega)
    rw [show pt S c k a + u - k - p = u by omega]; exact hu
  · apply hpure.2; unfold Uses
    obtain ⟨j0, rfl⟩ : ∃ j0, j = j0+1 := ⟨j-1, by omega⟩
    rw [ej, show ((j0+1:Nat):Int)*c - c = (j0:Int)*c by push_cast; rw [Int.add_mul, Int.one_mul]; omega]
    exact S.natMul G.hc.1 j0

/-- the external depth (junk off the externals). -/
noncomputable def edep (S : NS) (c k : Int) (L : Nat) (p : Int) : Nat :=
  open Classical in
  if h : ∃ d : Nat, (d:Int) ≤ k - L - 1 ∧ p + k = pt S c k d then Classical.choose h else 0

theorem edepSpec {p : Int} (hp : S.ExternalNG g p) :
    (edep S c k L p : Int) ≤ k - L - 1 ∧ p + k = pt S c k (edep S c k L p) := by
  have kp := G.kpos
  have hm : S.mem (p+k) := hp.1.1.2 k G.hk.1 kp
  have pure : Pure S c k (p+k) :=
    ⟨(G.part _ hm).mpr (.inr (.inl (by rw [show p+k-k = p by omega]; exact hp))), G.extC p hp⟩
  have h := G.depOf pure
  unfold edep; rw [dif_pos h]; exact Classical.choose_spec h

omit G in
/-- monomial identity for the knapsack. -/
theorem monoId {a1 a2 a3 : Int} {r s β γ i j l : Nat}
    (e2 : a2 = (r:Int)*a1 - (β:Int)*k) (e3 : a3 = (s:Int)*a1 - (γ:Int)*k) :
    (i:Int)*a1 + (j:Int)*a2 + (l:Int)*a3 = ((i + j*r + l*s : Nat):Int)*a1 - ((j*β + l*γ : Nat):Int)*k := by
  rw [e2, e3]; push_cast
  simp only [Int.mul_sub, Int.add_mul, Int.mul_assoc]; omega

/-- **The η=g envelope.** With residual atoms `a1, a2, a3` at depths `1 < r < s`,
the aligned case satisfies the knapsack interface. -/
theorem envelope {a1 a2 a3 : Int} {r s : Nat}
    (cover : ∀ z, S.Atom z → z=c ∨ z=k ∨ z=a1 ∨ z=a2 ∨ z=a3)
    (h1 : S.Atom a1) (h2 : S.Atom a2) (h3 : S.Atom a3)
    (e1 : a1 = pt S c k 1) (e2 : a2 = pt S c k r) (e3 : a3 = pt S c k s)
    (hr : 1 < r) (hrs : r < s) (bs : (s:Int) ≤ k - L - 1) : S.EnvelopeNG g g := by
  have kp := G.kpos
  have cp := G.cpos
  have nb := G.nBound
  have b1 : (1:Int) ≤ k - L - 1 := by omega
  have br : (r:Int) ≤ k - L - 1 := by omega
  obtain ⟨N, hN⟩ : ∃ N : Nat, (N:Int) = k - L - 1 := ⟨(k-L-1).toNat, Int.toNat_of_nonneg nb⟩
  have box : ∀ t : Nat, t ≤ N ↔ (t:Int) ≤ k - L - 1 := fun t => by omega
  have gs := fun t (ht : t ≤ N) => G.gvalSpec h1.1 e1 ((box t).mp ht) b1
  obtain ⟨β, hβ⟩ : ∃ β, β = gval S c k a1 r := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = gval S c k a1 s := ⟨_, rfl⟩
  have ea2 : a2 = (r:Int)*a1 - (β:Int)*k := by have := gs r (by omega); rw [hβ, e2]; omega
  have ea3 : a3 = (s:Int)*a1 - (γ:Int)*k := by have := gs s (by omega); rw [hγ, e3]; omega
  have ea1 : a1 = ((1:Nat):Int)*a1 - ((0:Nat):Int)*k := by simp
  refine ⟨r, s, β, γ, N, gval S c k a1, edep S c k L, ⟨?_, ?_⟩, by omega, hrs, ?_, ?_, ?_⟩
  · -- le
    intro t ht j l hw
    have m := S.memRep h1.1 h2.1 h3.1 (t - j*r - l*s) j l
    rw [monoId ea2 ea3, show t - j*r - l*s + j*r + l*s = t by omega] at m
    have g := gs t ht
    have := G.apLe (G.ptSpec ((box t).mp ht)).1.1 m (z := (gval S c k a1 t : Int) - ((j*β + l*γ : Nat) : Int))
      (by rw [Int.sub_mul]; omega)
    push_cast at this ⊢; omega
  · -- ach
    intro t ht
    have hp := (G.ptSpec ((box t).mp ht)).1
    obtain ⟨i, j, l, e⟩ := S.pureRepr cover hp.1.1 hp.2 (GSet.pureNoK hp)
    obtain ⟨bb, ee⟩ := G.monoDep (d1 := 1) (d2 := r) (d3 := s) h1.1 h2.1 h3.1 (by simpa using b1) br bs (by omega) (by omega) (by omega) e1 e2 e3 i j l
      (by rw [← e]; exact hp)
    have tt := G.ptInj ((box t).mp ht) bb (by rw [← ee, ← e])
    simp only [Nat.mul_one] at tt bb
    refine ⟨j, l, by omega, ?_⟩
    have g := gs t ht
    have := monoId (i := i) (j := j) (l := l) ea2 ea3
    rw [← e, ← tt] at this
    have hk : (gval S c k a1 t : Int) * k = ((j*β + l*γ : Nat) : Int) * k := by omega
    have := Int.eq_of_mul_eq_mul_right (by omega) hk
    omega
  · -- β > 0
    refine Nat.pos_of_ne_zero fun b0 => ?_
    rw [b0] at ea2; simp at ea2
    have := h2.2.2 a1 (((r-1 : Nat):Int)*a1) h1.1 (S.natMul h1.1 _) (by
      rw [ea2, show r = (r-1)+1 by omega]; push_cast; rw [Int.add_mul, Int.one_mul]; omega)
    have p1 := h1.2.1
    have : 0 < ((r-1 : Nat):Int)*a1 := Int.mul_pos (by omega) p1
    omega
  · -- externals
    intro p hp
    obtain ⟨ba, ea⟩ := G.edepSpec hp
    obtain ⟨bb, eb⟩ := G.edepSpec (G.refl p hp)
    obtain ⟨hK, eK⟩ := G.topPure
    have pN : S.F + c = pt S c k N := G.ptEq (t := N) (z := (L:Int) - (k-c)) (by omega) hK (by rw [hN]; exact eK)
    obtain ⟨_, za, eza⟩ := G.ptSpec ba
    obtain ⟨_, zb, ezb⟩ := G.ptSpec bb
    obtain ⟨_, zN, ezN⟩ := G.ptSpec (t := N) (by omega)
    have gK := G.gK
    have sum : edep S c k L p + edep S c k L (g-p) = N := by
      have := G.classEq (a := (edep S c k L p : Int) + edep S c k L (g-p) - N) (z := zN + 1 - za - zb)
        (by omega) (by omega) (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul]; omega)
      omega
    have aN : edep S c k L p ≤ N := by omega
    refine ⟨aN, by omega, ?_, ?_⟩
    · -- deficiency one
      have g1 := gs _ aN
      have g2 := gs (N - edep S c k L p) (by omega)
      have g3 := gs N (Nat.le_refl _)
      rw [show N - edep S c k L p = edep S c k L (g-p) by omega] at g2 ⊢
      have hs : ((edep S c k L p : Nat) : Int)*a1 + ((edep S c k L (g-p) : Nat) : Int)*a1 = (N:Int)*a1 := by
        rw [← Int.add_mul]; push_cast; rw [← sum]; push_cast; rfl
      have hk : ((gval S c k a1 N : Nat) : Int) * k =
          ((gval S c k a1 (edep S c k L p) + gval S c k a1 (edep S c k L (g-p)) + 1 : Nat) : Int) * k := by
        push_cast; rw [Int.add_mul, Int.add_mul, Int.one_mul]; omega
      have := Int.eq_of_mul_eq_mul_right (by omega) hk
      omega
    · -- maximality
      refine ⟨fun hb => ?_, fun hb => ?_, fun hb => ?_⟩
      · have := G.itemGain h1.1 e1 b1 h1.1 h1.2.1 ea1 hp ba ea (by push_cast; omega)
        omega
      · exact G.itemGain h1.1 e1 b1 h2.1 h2.2.1 ea2 hp ba ea (by push_cast; omega)
      · exact G.itemGain h1.1 e1 b1 h3.1 h3.2.1 ea3 hp ba ea (by push_cast; omega)
  · -- injectivity
    intro p q hp hq e
    have := (G.edepSpec hp).2
    have := (G.edepSpec hq).2
    rw [e] at *
    omega

end GSet
end P20.NS
