module

public import P20.NonAS.Aligned.WalkAtoms116N
public import P20.NonAS.Aligned.GClose116N

@[expose] public section

/-!
# E116N: `gcd(k, c) = 1` in the η=F aligned case

Put `e = k − c` and `d = gcd(k, c)`. If `d > 1`, some residual atom `a` is not divisible by `d`
(otherwise all of `S` would be, but `F+1, F+2 ∈ S`). By the chain condition `a + e ∈ S`, and a
factorization of `a + e` uses an atom `b` with `d ∤ b`; `b ≠ a` since `e ∉ S` (`k` is an atom).
Iterating `a ↦ b` inside the three residual atoms closes a cycle of length 2 or 3, and summing
`aᵢ + e − aᵢ₊₁ ∈ S` around it gives `2e ∈ S` or `3e ∈ S`. Both are impossible:
`2e + c = 2k − c` and `3e + 2c = 3k − c` lie off `S` by the chain (`L ≥ 3`), while for `L = 2`
`3e = F − c` because `F = g + k − c` and `g + c = 2k`.
So `d = 1`. (In general the argument needs `L + 2` residual atoms coprime to `d`.)
-/

namespace P20.NS
open P20.Walk
variable {S : NS} {c k g η θ n m : Int}

/-- An element of `S` not divisible by `D` has an atom divisor not divisible by `D`. -/
theorem ndvdUse (D : Int) : ∀ (N : Nat) (v : Int), v ≤ N → S.mem v → ¬ D ∣ v →
    ∃ b, S.Atom b ∧ ¬ D ∣ b ∧ S.mem (v - b) := by
  intro N
  induction N with
  | zero =>
    intro v hv mv nd
    have := S.pos mv
    exact absurd (by rw [show v = 0 by omega]; exact Int.dvd_zero D) nd
  | succ N ih =>
    intro v hv mv nd
    have v0 : 0 < v := by
      have := S.pos mv
      by_cases h0 : v = 0
      · exact absurd (by rw [h0]; exact Int.dvd_zero D) nd
      · omega
    obtain ⟨z, hz, uz⟩ := S.anyUse mv v0
    by_cases dz : D ∣ z
    · have nd' : ¬ D ∣ (v - z) := fun h => nd (by have := Int.dvd_add h dz; rwa [Int.sub_add_cancel] at this)
      obtain ⟨b, hb, db, mb⟩ := ih (v - z) (by have := hz.2.1; omega) uz nd'
      refine ⟨b, hb, db, ?_⟩
      have := S.add mb hz.1
      rwa [show v - z - b + z = v - b by omega] at this
    · exact ⟨z, hz, dz, uz⟩

theorem gcdOne (five : S.Five) (t : S.AlignedNG c k g η θ n m) (h : η = S.F) :
    Nat.gcd k.toNat c.toNat = 1 := by
  obtain ⟨L, l2, eL, chain⟩ := fChain t h
  obtain ⟨hn, hm, hθ⟩ := fOrder t h
  have hc := t.left; have hk := t.right; have lt := t.lt
  have cp := hc.2.1
  have second := t.second
  rw [hm, hθ] at second
  -- F = g + k − c
  have eF : S.F = g + k - c := by omega
  have kt : (k.toNat : Int) = k := Int.toNat_of_nonneg (by omega)
  have ct : (c.toNat : Int) = c := Int.toNat_of_nonneg (by omega)
  let d := Nat.gcd k.toNat c.toNat
  let D : Int := d
  have Dk : D ∣ k := by
    have : (d:Int) ∣ (k.toNat:Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
    rwa [kt] at this
  have Dc : D ∣ c := by
    have : (d:Int) ∣ (c.toNat:Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    rwa [ct] at this
  have De : D ∣ (k - c) := Int.dvd_sub Dk Dc
  apply Classical.byContradiction; intro ne
  have d2 : 2 ≤ d := by
    have : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    omega
  -- e ∉ S
  have eNot : ¬ S.mem (k - c) := by
    intro me
    rcases hk.2.2 c (k - c) hc.1 me (by omega) with h0 | h0 <;> omega
  -- 2e, 3e ∉ S
  have e2 : ¬ S.mem (2*(k-c)) := by
    intro me
    have m1 : S.mem ((1:Nat)*k) := by simpa using hk.1
    have := (chain _ m1).mpr ⟨1, by omega, rfl⟩
    apply this
    have := S.add me hc.1
    rwa [show 2*(k-c) + c = (1:Nat)*k + k - c by push_cast; omega] at this
  have e3 : ¬ S.mem (3*(k-c)) := by
    intro me
    by_cases L3 : 3 ≤ L
    · have m2 : S.mem ((2:Nat)*k) := by
        have := S.add hk.1 hk.1; rwa [show k + k = ((2:Nat):Int)*k by push_cast; omega] at this
      have := (chain _ m2).mpr ⟨2, by omega, rfl⟩
      apply this
      have := S.add me (S.add hc.1 hc.1)
      rwa [show 3*(k-c) + (c+c) = (2:Nat)*k + k - c by push_cast; omega] at this
    · have L2 : L = 2 := by omega
      subst L2
      apply S.gap
      have := S.add me hc.1
      rw [eF]; rwa [show 3*(k-c) + c = g + k - c by push_cast at eL; omega] at this
  -- some atom is not divisible by D
  have exAtom : ∃ a, S.Atom a ∧ ¬ D ∣ a := by
    have F1 := S.tail (show S.F < S.F + 1 by omega)
    have F2 := S.tail (show S.F < S.F + 2 by omega)
    by_cases h1 : D ∣ S.F + 1
    · have h2 : ¬ D ∣ S.F + 2 := by
        intro h2
        have := Int.dvd_sub h2 h1
        rw [show S.F + 2 - (S.F + 1) = 1 by omega] at this
        have := Int.eq_one_of_dvd_one (by omega) this
        omega
      obtain ⟨b, hb, db, _⟩ := ndvdUse D (S.F + 2).toNat (S.F + 2) (by omega) F2 h2
      exact ⟨b, hb, db⟩
    · obtain ⟨b, hb, db, _⟩ := ndvdUse D (S.F + 1).toNat (S.F + 1) (by omega) F1 h1
      exact ⟨b, hb, db⟩
  -- the successor map on atoms not divisible by D
  have next : ∀ a, S.Atom a → ¬ D ∣ a → ∃ b, S.Atom b ∧ ¬ D ∣ b ∧ b ≠ a ∧ S.mem (a + (k-c) - b) := by
    intro a ha da
    have me : S.mem (a + k - c) := by
      apply Classical.byContradiction; intro hn
      obtain ⟨j, _, ej⟩ := (chain a ha.1).mp hn
      exact da (by rw [ej]; exact Int.dvd_trans Dk (Int.dvd_mul_left _ _))
    have nd : ¬ D ∣ (a + (k - c)) := fun h => da (by have := Int.dvd_sub h De; rwa [Int.add_sub_cancel] at this)
    obtain ⟨b, hb, db, mb⟩ := ndvdUse D (a + (k-c)).toNat (a + (k-c)) (by omega)
      (by rwa [show a + (k - c) = a + k - c by omega]) nd
    refine ⟨b, hb, db, ?_, mb⟩
    rintro rfl
    exact eNot (by rwa [show b + (k - c) - b = k - c by omega] at mb)
  obtain ⟨a1, a2, a3, h1, h2, h3, c1, k1, c2, k2, c3, k3, n12, n13, n23, cover⟩ :=
    residual3 five hc hk (by omega)
  have inR : ∀ a, S.Atom a → ¬ D ∣ a → a = a1 ∨ a = a2 ∨ a = a3 := by
    intro a ha da
    rcases cover a ha with e | e | e | e | e
    · exact absurd (by rw [e]; exact Dc) da
    · exact absurd (by rw [e]; exact Dk) da
    all_goals simp [e]
  obtain ⟨x0, hx0, dx0⟩ := exAtom
  obtain ⟨x1, hx1, dx1, n01, m01⟩ := next x0 hx0 dx0
  obtain ⟨x2, hx2, dx2, n12', m12⟩ := next x1 hx1 dx1
  obtain ⟨x3, hx3, dx3, n23', m23⟩ := next x2 hx2 dx2
  by_cases a02 : x2 = x0
  · subst a02
    exact e2 (by have := S.add m01 m12; rwa [show x2 + (k-c) - x1 + (x1 + (k-c) - x2) = 2*(k-c) by omega] at this)
  by_cases a13 : x3 = x1
  · subst a13
    exact e2 (by have := S.add m12 m23; rwa [show x3 + (k-c) - x2 + (x2 + (k-c) - x3) = 2*(k-c) by omega] at this)
  have a03 : x3 = x0 := by
    rcases inR x0 hx0 dx0 with e0 | e0 | e0 <;>
    rcases inR x1 hx1 dx1 with e1 | e1 | e1 <;>
    rcases inR x2 hx2 dx2 with f2 | f2 | f2 <;>
    rcases inR x3 hx3 dx3 with f3 | f3 | f3 <;>
    first | (subst e0 e1 f2 f3; first | rfl | exact absurd rfl n01 | exact absurd rfl n12' | exact absurd rfl n23' | exact absurd rfl a02 | exact absurd rfl a13) | omega
  subst a03
  exact e3 (by
    have := S.add (S.add m01 m12) m23
    rwa [show x3 + (k-c) - x1 + (x1 + (k-c) - x2) + (x2 + (k-c) - x3) = 3*(k-c) by omega] at this)

/-- What remains of `RefineHyp116N` once `gcd(k,c)=1` is proved: an ordering of the three
residual atoms with the chain (refinability) property. -/
def ChainHyp116N : Prop := ∀ T : NS, T.Five → T.NG → ¬ T.Bound 4 → ∀ c k g η θ n m : Int,
  T.AlignedNG c k g η θ n m → η = T.F →
  (∀ p, T.ExternalNG g p → ¬ (T.Missing p ∧ T.Missing (η-p))) →
  ∃ X H : Nat → Nat, AtomItems T c k X H ∧ Items X H 3

theorem refineOfChain (R : ChainHyp116N) : RefineHyp116N := by
  intro T five ng b c k g η θ n m t h v
  exact ⟨gcdOne five t h, R T five ng b c k g η θ n m t h v⟩

theorem alignedVisibleOfChain (R : ChainHyp116N) : AlignedVisible107 :=
  alignedVisibleOfRefine (refineOfChain R)

end P20.NS
