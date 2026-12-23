module

public import P20.SingleCell.Schema125

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

/-!
# E125H FormA125: E120-A and E120-A2 (Complete Exclusion of Family A: `S0–10, 21`)

Proves `noFormA125`: no `FormAData125` can exist in a minimally 5-generated almost symmetric
numerical semigroup of type ≥ 6 without crossings (`LargeAS` + `NoCross`).
Covers:
- Separated / pure-`a`-power `p + x` → 3 empty columns (`i, k, a`) → contradiction.
- `h = 0, 1` (`E120/proofs/A.md` §§2–3).
- `h ≥ 2, K_k = ∅` (`E120/proofs/A2.md` §§1–2, using `E124P`'s `noPaired124`).
- `h ≥ 2, K_k ≠ ∅` (`E120/proofs/A2.md` §3).
-/

/-- Reduced parameters for Family A after E120-H, minimizing `B ≥ 1` (non-pure-`a`-power `p+x`). -/
private structure FormARed125 (S : NS) (l g : List Int) (p q a x i j k : Int) (m : Nat) where
  C : S.SingleCell125 l g p q a x i j k m
  A : Int
  B : Int
  D : Int
  M : Int
  N : Int
  V : Int
  R : Int
  S' : Int
  h : Int
  βi : Nat
  βk : Nat
  βa : Nat
  hA1 : 1 ≤ A
  hB1 : 1 ≤ B
  hBN : B ≤ N
  hD1 : 1 ≤ D
  hM1 : 1 ≤ M
  hN1 : 1 ≤ N
  hV1 : 1 ≤ V
  hR1 : 1 ≤ R
  hS2 : 2 ≤ S'
  hh0 : 0 ≤ h
  hm : (m : Int) = S' + h
  hR : R = V + h - 1
  hxk : x + k = a + M * j
  hpx : p + x = A * a + B * i
  hpi : p + i = (1 + h * M) * j + D * k
  hpk : p + k = ((m : Int) - 1) * x + M * j
  hqa : q + a = N * i + k
  hqx : q + x = N * i + M * j
  hqi : q + i = V * a + (D + h) * k
  hqj : q + j = R * a + S' * x
  hNi : (N + 1) * i = (V + 1) * a + (D + h - 1) * k
  hWk : (D + h + 1) * k = (S' - 1) * x + i + h * a + (M - 1) * j
  hAa : (A + R + 1) * a = (M + 1) * j + (N - B) * i + h * x
  hFj : S.F + j = (A + R) * a + (S' - 1) * x + B * i
  hFk : S.F + k = (A + R + 1) * a + (S' - 2) * x + B * i + (M - 1) * j
  hFx : S.F + x = (A + V) * a + (B - 1) * i + (D + h) * k
  hFa1 : S.F + a = ((m : Int) - 1) * x + N * i + M * j
  hFa2 : S.F + a = (N - 1) * i + (D + 1) * k + (1 + h * M) * j
  nKi : ¬ S.FullAt i
  ci : S.Critical i (βi + 1)
  hNβi : N = (βi : Int)
  ck : S.Critical k (βk + 1)
  hβkLe : (βk : Int) ≤ D + h
  ca : S.Critical a (βa + 1)
  hβaLe : (βa : Int) ≤ A + R
  hKkSub : ∀ r b, S.Entry r b k → b = a
  upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = a ∨ z = i
  upiOnly : ∀ z, S.Atom z → S.Uses (p + i) z → z = j ∨ z = k
  upkOnly : ∀ z, S.Atom z → S.Uses (p + k) z → z = x ∨ z = j
  uqaOnly : ∀ z, S.Atom z → S.Uses (q + a) z → z = i ∨ z = k
  uqxOnly : ∀ z, S.Atom z → S.Uses (q + x) z → z = i ∨ z = j
  uqiOnly : ∀ z, S.Atom z → S.Uses (q + i) z → z = a ∨ z = k
  uqjOnly : ∀ z, S.Atom z → S.Uses (q + j) z → z = a ∨ z = x

/-- Helper for `jGeM1_125` when `h = 1` and `ck ≥ 1`. -/
private theorem jGeM1H1_125 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (G : FormARed125 S l g p q a x i j k m) {f cx ci cj ck : Int}
    (hf : S.P f) (nfq : f ≠ q) (hh1 : G.h = 1)
    (hcx : 0 ≤ cx) (hci : 0 ≤ ci) (hcj : 0 ≤ cj) (hck : 1 ≤ ck) (hciLe : ci ≤ G.N)
    (hfa : f + a = cx * x + ci * i + cj * j + ck * k) : G.M + 1 ≤ cj := by
  have C := G.C
  have ⟨hD1, hM1, hN1, hS2⟩ := (⟨G.hD1, G.hM1, G.hN1, G.hS2⟩ : 1 ≤ G.D ∧ 1 ≤ G.M ∧ 1 ≤ G.N ∧ 2 ≤ G.S')
  have hf' : S.P (S.F - f) := S.reflect C.t.asym hf
  have hfaNoA : ¬ S.Uses (f + a) a := S.noLoop hf.1 a
  have hcx0 : cx = 0 := by
    by_cases h0 : cx = 0; exact h0
    exfalso
    have h1 : 0 ≤ cx - 1 := by omega
    have h2 : 0 ≤ cj + G.M := by omega
    have h3 : 0 ≤ ck - 1 := by omega
    have hsub : f + a = ((cx - 1) * x + ci * i + (cj + G.M) * j + (ck - 1) * k) + a := by
      have hxk := G.hxk
      simp only [Int.sub_mul, Int.add_mul, Int.one_mul]; omega
    exact hfaNoA (S.usesOfAdd124
      (S.add (S.add (S.add (S.scaleMem C.fr.hx.1 h1)
        (S.scaleMem C.fr.hi.1 hci)) (S.scaleMem C.fr.hj.1 h2))
        (S.scaleMem C.fr.hk.1 h3)) hsub)
  rw [hcx0, Int.zero_mul, Int.zero_add] at hfa
  have hckLe : ck ≤ G.D + 1 := by
    by_cases hgt : G.D + 2 ≤ ck
    · exfalso
      have hWk1 : (G.D + 2) * k = (G.S' - 1) * x + i + a + (G.M - 1) * j := by
        have := G.hWk; rw [hh1, Int.one_mul] at this
        rw [show G.D + 1 + 1 = G.D + 2 by omega] at this; exact this
      have h1 : 0 ≤ ck - (G.D + 2) := by omega
      have h2 : 0 ≤ G.S' - 1 := by omega
      have h3 : 0 ≤ G.M - 1 := by omega
      have hsub : f + a = (ci * i + cj * j + (ck - (G.D + 2)) * k +
          ((G.S' - 1) * x + i + (G.M - 1) * j)) + a := by
        simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at hWk1 ⊢; omega
      exact hfaNoA (S.usesOfAdd124
        (S.add (S.add (S.add (S.scaleMem C.fr.hi.1 hci) (S.scaleMem C.fr.hj.1 hcj))
          (S.scaleMem C.fr.hk.1 h1))
          (S.add (S.add (S.scaleMem C.fr.hx.1 h2) C.fr.hi.1)
            (S.scaleMem C.fr.hj.1 h3))) hsub)
    · omega
  have hciLt : ci ≤ G.N - 1 := by
    by_cases heq : ci = G.N
    · exfalso
      have hck1 : 0 ≤ ck - 1 := by omega
      have hrem : f = q + (cj * j + (ck - 1) * k) := by
        have hqa := G.hqa; rw [heq] at hfa; rw [Int.sub_mul, Int.one_mul]; omega
      have hm' : S.mem (cj * j + (ck - 1) * k) :=
        S.add (S.scaleMem C.fr.hj.1 hcj) (S.scaleMem C.fr.hk.1 hck1)
      have hnn : 0 ≤ cj * j + (ck - 1) * k := S.pos hm'
      have hpos : 0 < cj * j + (ck - 1) * k := by omega
      exact hf.1.1 (S.via (C.hq.1.2 _ hm' hpos) hrem.symm)
    · omega
  by_cases hle : cj ≤ G.M
  · exfalso
    have hFa2' : S.F + a = (G.N - 1) * i + (G.D + 1) * k + (G.M + 1) * j := by
      have := G.hFa2; rw [hh1, Int.one_mul] at this; rw [show 1 + G.M = G.M + 1 by omega] at this; exact this
    have h1 : 0 ≤ G.N - 1 - ci := by omega
    have h2 : 0 ≤ G.D + 1 - ck := by omega
    have h3 : 0 ≤ G.M + 1 - cj := by omega
    have hm' : S.mem ((G.N - 1 - ci) * i + (G.D + 1 - ck) * k + (G.M + 1 - cj) * j) :=
      S.add (S.add (S.scaleMem C.fr.hi.1 h1) (S.scaleMem C.fr.hk.1 h2)) (S.scaleMem C.fr.hj.1 h3)
    have heq' : (G.N - 1 - ci) * i + (G.D + 1 - ck) * k + (G.M + 1 - cj) * j = S.F - f := by
      simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at hFa2' ⊢; omega
    exact hf'.1.1 (S.via hm' heq')
  · omega

/-- General `j`-coefficient lower bound (`A.md` §3 and `A2.md` §1):
    For any `f ∈ P \ {p, q}`:
    - Any `k`-free word `f + a = cx*x + ci*i + cj*j` has `M + 1 ≤ cj` (all `h ≥ 0`).
    - When `h = 1`, any word `f + a = cx*x + ci*i + cj*j + ck*k` has `M + 1 ≤ cj`. -/
private theorem jGeM1_125 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (G : FormARed125 S l g p q a x i j k m) {f cx ci cj ck : Int}
    (hf : S.P f) (nfp : f ≠ p) (nfq : f ≠ q)
    (hcx : 0 ≤ cx) (hci : 0 ≤ ci) (hcj : 0 ≤ cj) (hck : 0 ≤ ck)
    (hfa : f + a = cx * x + ci * i + cj * j + ck * k)
    (hmode : ck = 0 ∨ G.h = 1) : G.M + 1 ≤ cj := by
  have C := G.C
  have ⟨hD1, hM1, hN1, hV1, hh0⟩ :=
    (⟨G.hD1, G.hM1, G.hN1, G.hV1, G.hh0⟩ : 1 ≤ G.D ∧ 1 ≤ G.M ∧ 1 ≤ G.N ∧ 1 ≤ G.V ∧ 0 ≤ G.h)
  have hAm : p + a = (m : Int) * x := by rw [C.hA, multValue]
  have hf' : S.P (S.F - f) := S.reflect C.t.asym hf
  have hfaNoA : ¬ S.Uses (f + a) a := S.noLoop hf.1 a
  -- ci ≤ N always (since (N+1)*i uses a)
  have hciLe : ci ≤ G.N := by
    by_cases hgt : G.N + 1 ≤ ci
    · exfalso
      have hsub : f + a = ((G.V + 1) * a) + ((G.D + G.h - 1) * k + cx * x + (ci - (G.N + 1)) * i + cj * j + ck * k) := by
        rw [hfa]; have := G.hNi; simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at this ⊢; omega
      exact hfaNoA (S.usesOfScale124 C.fr.ha (c := G.V + 1) (by omega)
        (S.add (S.add (S.add (S.add (S.scaleMem C.fr.hk.1 (n := G.D + G.h - 1) (by omega))
          (S.scaleMem C.fr.hx.1 hcx)) (S.scaleMem C.fr.hi.1 (n := ci - (G.N + 1)) (by omega)))
          (S.scaleMem C.fr.hj.1 hcj)) (S.scaleMem C.fr.hk.1 hck)) hsub)
    · omega
  by_cases hck0 : ck = 0
  · -- k-free case: cx ≤ m - 1, ci ≤ N ⇒ if cj ≤ M then F - f ∈ S
    rw [hck0, Int.zero_mul, Int.add_zero] at hfa
    have hcxLe : cx ≤ (m : Int) - 1 := by
      by_cases hgt : (m : Int) ≤ cx
      · exfalso
        have hrem : f = p + ((cx - (m : Int)) * x + ci * i + cj * j) := by
          rw [Int.sub_mul]; omega
        have hm' : S.mem ((cx - (m : Int)) * x + ci * i + cj * j) :=
          S.add (S.add (S.scaleMem C.fr.hx.1 (n := cx - (m : Int)) (by omega))
            (S.scaleMem C.fr.hi.1 hci)) (S.scaleMem C.fr.hj.1 hcj)
        have hpos : 0 < (cx - (m : Int)) * x + ci * i + cj * j := by
          have hnn := S.pos hm'; omega
        exact hf.1.1 (hrem ▸ C.hp.1.2 _ hm' hpos)
      · omega
    by_cases hle : cj ≤ G.M
    · exfalso
      have hm' : S.mem (((m : Int) - 1 - cx) * x + (G.N - ci) * i + (G.M - cj) * j) :=
        S.add (S.add (S.scaleMem C.fr.hx.1 (n := (m : Int) - 1 - cx) (by omega))
          (S.scaleMem C.fr.hi.1 (n := G.N - ci) (by omega)))
          (S.scaleMem C.fr.hj.1 (n := G.M - cj) (by omega))
      exact hf'.1.1 (S.via hm' (by
        have := G.hFa1; simp only [Int.sub_mul, Int.one_mul] at this ⊢; omega))
    · omega
  · have hh1 : G.h = 1 := by rcases hmode with h0 | h1; exact absurd h0 hck0; exact h1
    exact jGeM1H1_125 G hf nfq hh1 hcx hci hcj (by omega) hciLe hfa

/-- Helper: given any `v ∈ S`, decompose `v = cx*x + ci*i + cj*j + ck*k` when `¬ Uses v a`. -/
private theorem factorNoA125 {l g : List Int} {p q a x i j k v : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) (hm : S.mem v) (na : ¬ S.Uses v a) :
    ∃ cx ci cj ck : Int, 0 ≤ cx ∧ 0 ≤ ci ∧ 0 ≤ cj ∧ 0 ≤ ck ∧
      v = cx * x + ci * i + cj * j + ck * k := by
  obtain ⟨ca, cx, ci, cj, ck, eq⟩ := S.factor5 C.fr hm
  have hca : ca = 0 := by
    by_cases h0 : ca = 0; exact h0
    exfalso; exact na ((S.wordUses C.fr eq).1 (by omega))
  subst hca
  refine ⟨(cx : Int), (ci : Int), (cj : Int), (ck : Int), by omega, by omega, by omega, by omega, ?_⟩
  simp only [word5, multValue, Int.natCast_zero, Int.zero_mul, Int.zero_add] at eq
  omega

/-- Convenience wrapper for `mixedEntry125` when `v = S.F + b`: gives `S.F ∈ S`, hence `False`. -/
private theorem mixedGap125 {y c u r b : Int} {β : Nat}
    (hy : S.Atom y) (cy : S.Critical y (β + 1))
    (hc : (β : Int) ≤ c) (hu : S.mem u) (hup : 0 < u) (ev : S.F + b = c * y + u)
    (er : S.Entry r b y) : False :=
  S.gap (S.via (S.mixedEntry125 hy cy hc hu hup ev er) (by omega))

/-- Helper: in `h = 1, β_j ≤ 2M`, column `j` is filled and its entry uses generator `a`. -/
private theorem formAH1N0_kjA_125 {l g : List Int} {p q a x i j k : Int} {m βj : Nat}
    (G : FormARed125 S l g p q a x i j k m)
    (hh1' : G.h = 1) (nKk : ¬ S.FullAt k)
    (cj : S.Critical j (βj + 1)) (hβjLe : (βj : Int) ≤ 2 * G.M) :
    ∃ r', S.Entry r' a j := by
  have C := G.C
  have ⟨hD1, hM1, hN1, hV1⟩ := (⟨G.hD1, G.hM1, G.hN1, G.hV1⟩ : 1 ≤ G.D ∧ 1 ≤ G.M ∧ 1 ≤ G.N ∧ 1 ≤ G.V)
  have ⟨_, _, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have ⟨_, _, mi, mj, mgk⟩ := C.memG
  have hFx2 : S.F + x = (2 * G.M + 1) * j + (G.D * k + (G.N - 1) * i) := by
    have h1 := G.hpi; rw [hh1', Int.one_mul] at h1
    have h2 := G.hqx; have h3 := C.pq
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_assoc] at h1 ⊢; omega
  have hFk2 : S.F + k = (2 * G.M) * j + (((m : Int) - 2) * x + G.N * i) := by
    have h1 := G.hpk; have h2 := G.hqx; have h3 := C.pq
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_assoc] at h1 ⊢; omega
  have hFi2 : S.F + i = (2 * G.M) * j + (((m : Int) - 2) * x + (G.V + 1) * a + (G.D - 1) * k) := by
    have h1 := G.hqi; rw [hh1'] at h1
    have h2 : p + a = (m : Int) * x := by rw [C.hA, multValue]
    have h3 := G.hxk; have h4 := C.pq
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_assoc] at h1 h3 ⊢; omega
  have hKjFull : S.FullAt j := by
    by_cases h : S.FullAt j; exact h
    exfalso
    obtain ⟨r2, hr2, nr2p, nr2q, _, _⟩ := S.thirdColour124 (r1 := p) (r2 := p) C.t
    obtain ⟨r3, hr3, nr3p, nr3q, nr32, nr32'⟩ := S.thirdColour124 (r1 := p) (r2 := r2) C.t
    have hsum := S.sumExclusiveThree124 (g := g) (r1 := p) (r2 := r2) (r3 := r3)
      ⟨nr2p, nr2q⟩ ⟨nr3p, nr3q⟩ ⟨nr32, nr32'⟩
    have ho1 := S.exclusiveOwned124 C.t C.nc C.hp
    have ho2 := S.exclusiveOwned124 C.t C.nc hr2
    have ho3 := S.exclusiveOwned124 C.t C.nc hr3
    have hle := S.fullAtBoundThreeEmpty124 C.t.nd C.t.len mi mgk mj ik ij (Ne.symm jk)
      G.nKi nKk h
    omega
  obtain ⟨r', b', ej⟩ := hKjFull
  have hb'a : b' = a := by
    have hneJ : b' ≠ j := fun h => by subst b'; exact S.noLoop ej.1.1 j (S.atSingle ej.1.1 C.fr.hj ej.2.2)
    have hneX : b' ≠ x := fun h => by
      subst b'
      have hpos : 0 < G.D * k + (G.N - 1) * i := by
        have p1 := Int.mul_le_mul_of_nonneg_right hD1 (by have := C.fr.hk.2.1; omega : (0 : Int) ≤ k)
        have p2 := Int.mul_nonneg (by omega : (0 : Int) ≤ G.N - 1) (by have := C.fr.hi.2.1; omega : (0 : Int) ≤ i)
        have := C.fr.hk.2.1; omega
      exact mixedGap125 C.fr.hj cj (c := 2 * G.M + 1) (by omega)
        (S.add (S.scaleMem C.fr.hk.1 (n := G.D) (by omega)) (S.scaleMem C.fr.hi.1 (n := G.N - 1) (by omega)))
        hpos hFx2 ej
    have hneK : b' ≠ k := fun h => by
      subst b'
      have hpos : 0 < ((m : Int) - 2) * x + G.N * i := by
        have p1 := Int.mul_nonneg (by have := C.mGe; omega : (0 : Int) ≤ (m : Int) - 2) (by have := C.fr.hx.2.1; omega : (0 : Int) ≤ x)
        have p2 := Int.mul_le_mul_of_nonneg_right hN1 (by have := C.fr.hi.2.1; omega : (0 : Int) ≤ i)
        have := C.fr.hi.2.1; omega
      exact mixedGap125 C.fr.hj cj hβjLe
        (S.add (S.scaleMem C.fr.hx.1 (n := (m : Int) - 2) (by have := C.mGe; omega))
          (S.scaleMem C.fr.hi.1 (n := G.N) (by omega)))
        hpos hFk2 ej
    have hneI : b' ≠ i := fun h => by
      subst b'
      have hpos : 0 < ((m : Int) - 2) * x + (G.V + 1) * a + (G.D - 1) * k := by
        have p1 := Int.mul_nonneg (by have := C.mGe; omega : (0 : Int) ≤ (m : Int) - 2) (by have := C.fr.hx.2.1; omega : (0 : Int) ≤ x)
        have p2 := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ G.V + 1) (by have := C.fr.ha.2.1; omega : (0 : Int) ≤ a)
        have p3 := Int.mul_nonneg (by omega : (0 : Int) ≤ G.D - 1) (by have := C.fr.hk.2.1; omega : (0 : Int) ≤ k)
        have := C.fr.ha.2.1; omega
      exact mixedGap125 C.fr.hj cj hβjLe
        (S.add (S.add (S.scaleMem C.fr.hx.1 (n := (m : Int) - 2) (by have := C.mGe; omega))
          (S.scaleMem C.fr.ha.1 (n := G.V + 1) (by omega)))
          (S.scaleMem C.fr.hk.1 (n := G.D - 1) (by omega)))
        hpos hFi2 ej
    rcases C.fr.gen b' ej.2.1 with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hneI
    · rfl
    · exact absurd rfl hneX
    · exact absurd rfl hneJ
    · exact absurd rfl hneK
  subst b'
  exact ⟨r', ej⟩

/-- Helper for `formAH01_125` when `h = 1, z = 0, n0 = 0, β_j ≤ 2M`. -/
private theorem formAH1N0_125 {l g : List Int} {p q a x i j k r s : Int} {m βj : Nat}
    (G : FormARed125 S l g p q a x i j k m)
    (hh1' : G.h = 1) (nKk : ¬ S.FullAt k)
    (hr : S.P r) (hs : S.P s) (hrs : r + s = S.F)
    (hDiffSP : s ≠ p ∧ s ≠ S.F - p)
    (cj : S.Critical j (βj + 1)) (hβjLe : (βj : Int) ≤ 2 * G.M)
    (hrkEq : r + k = (2 * G.M + 1) * j)
    (hsk : s + k = a + (G.S' - 2) * x + (G.B + 1) * i + (G.M - 1) * j)
    (nsaI : ¬ S.Uses (s + a) i) (nsaA : ¬ S.Uses (s + a) a)
    (noRSinJ : ∀ u h, S.Entry u h j → u = r ∨ u = s → False) : False := by
  have C := G.C
  have ⟨hB1, hD1, hM1, hN1, hS2⟩ :=
    (⟨G.hB1, G.hD1, G.hM1, G.hN1, G.hS2⟩ : 1 ≤ G.B ∧ 1 ≤ G.D ∧ 1 ≤ G.M ∧ 1 ≤ G.N ∧ 2 ≤ G.S')
  have ⟨⟨ax, ai, aj, _⟩, ⟨xi, xj, _⟩, ⟨ij, ik⟩, _⟩ := C.neAtoms
  have ⟨ma, mx, mi, mj, mgk⟩ := C.memG
  obtain ⟨r', ej⟩ := formAH1N0_kjA_125 G hh1' nKk cj hβjLe
  have urkA : S.Uses (r + k) a := by
    have hpos : 0 < (2 * G.M + 1 - (βj : Int)) * j := by
      have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ 2 * G.M + 1 - (βj : Int))
        (by have := C.fr.hj.2.1; omega : (0 : Int) ≤ j)
      have := C.fr.hj.2.1; omega
    exact S.mixedEntry125 C.fr.hj (v := r + k) cj (by omega : (βj : Int) ≤ (βj : Int))
      (S.scaleMem C.fr.hj.1 (n := 2 * G.M + 1 - (βj : Int)) (by omega)) hpos
      (by rw [hrkEq, Int.sub_mul]; omega) ej
  have nsaK : ¬ S.Uses (s + a) k := fun u => S.noBothUsesPair125 hrs urkA u
  have nsaX : ¬ S.Uses (s + a) x := by
    intro ux
    obtain ⟨cx, ci, cj', ck', hcx, hci, hcj', hck', hfa⟩ :=
      factorNoA125 C ux (by
        intro u'; exact S.noLoop hs.1 a (S.via (S.add u' C.fr.hx.1) (by omega)))
    have hfa' : s + a = (cx + 1) * x + ci * i + cj' * j + ck' * k := by
      rw [Int.add_mul, Int.one_mul]; omega
    have nsq : s ≠ q := fun h => hDiffSP.2 (by have := C.pq; omega)
    have hcjGe : G.M + 1 ≤ cj' :=
      jGeM1_125 G hs hDiffSP.1 nsq (cx := cx + 1) (by omega) hci hcj' hck' hfa' (.inr hh1')
    have hsrMem : S.mem (s - r) := by
      have eq1 : s - r = cx * x + ci * i + (cj' - (G.M + 1)) * j + ck' * k := by
        have hskx : s + k = (s + a - x) + G.M * j := by have := G.hxk; omega
        simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_assoc] at hrkEq ⊢; omega
      exact S.via (S.add (S.add (S.add (S.scaleMem C.fr.hx.1 hcx) (S.scaleMem C.fr.hi.1 hci))
        (S.scaleMem C.fr.hj.1 (n := cj' - (G.M + 1)) (by omega))) (S.scaleMem C.fr.hk.1 hck'))
        eq1.symm
    by_cases hsr : s = r
    · have uskA : S.Uses (s + k) a := hsr ▸ urkA
      have uskI : S.Uses (s + k) i :=
        S.usesOfScale124 C.fr.hi (c := G.B + 1) (by omega)
          (S.add (S.add C.fr.ha.1 (S.scaleMem C.fr.hx.1 (n := G.S' - 2) (by omega)))
            (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by rw [hsk]; omega)
      have uskJ : S.Uses (s + k) j :=
        S.usesOfScale124 C.fr.hj (c := 2 * G.M + 1) (by omega) S.zero (by rw [hsr, hrkEq]; omega)
      by_cases hS3 : 3 ≤ G.S'
      · have uskX : S.Uses (s + k) x :=
          S.usesOfScale124 C.fr.hx (c := G.S' - 2) (by omega)
            (S.add (S.add C.fr.ha.1 (S.scaleMem C.fr.hi.1 (n := G.B + 1) (by omega)))
              (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by rw [hsk]; omega)
        have occ4 := S.occGeFour124 C.t.nd ma mx mi mj ax ai aj xi xj ij uskA uskX uskI uskJ
        have h2 := S.exGeTwoOfFour124 C.t C.nc hs mgk occ4
        exact S.noTwoExclusiveWhenTwoEmpty125 C.t C.nc C.hp hs hDiffSP mi mgk ik G.nKi nKk h2
      · have hS2' : G.S' = 2 := by omega
        have hM2j : (G.M + 2) * j = a + (G.B + 1) * i := by
          rw [hsr, hrkEq, hS2'] at hsk
          simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul, Int.zero_add, Int.mul_assoc] at hsk ⊢
          omega
        have hβjLe2 : (βj : Int) ≤ G.M + 1 := by
          have ua : S.Uses ((G.M + 2) * j) a :=
            S.usesOfAdd124 (S.scaleMem C.fr.hi.1 (n := G.B + 1) (by omega)) (by omega)
          have ge := S.critGeOfUses124 C.fr.hj C.fr.ha aj cj (by omega) ua
          omega
        have hFa2' : S.F + a = (G.M + 1) * j + ((G.N - 1) * i + (G.D + 1) * k) := by
          have := G.hFa2; rw [hh1', Int.one_mul] at this
          rw [show 1 + G.M = G.M + 1 by omega] at this; omega
        have hpos : 0 < (G.N - 1) * i + (G.D + 1) * k := by
          have p1 := Int.mul_nonneg (by omega : (0 : Int) ≤ G.N - 1) (by have := C.fr.hi.2.1; omega : (0 : Int) ≤ i)
          have p2 := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ G.D + 1) (by have := C.fr.hk.2.1; omega : (0 : Int) ≤ k)
          have := C.fr.hk.2.1; omega
        exact mixedGap125 C.fr.hj cj hβjLe2
          (S.add (S.scaleMem C.fr.hi.1 (n := G.N - 1) (by omega))
            (S.scaleMem C.fr.hk.1 (n := G.D + 1) (by omega))) hpos hFa2' ej
    · have hpos : 0 < s - r := by have := S.pos hsrMem; omega
      exact hs.1.1 (S.via (hr.1.2 (s - r) hsrMem hpos) (by omega))
  have sglSa : S.Single (s + a) j := by
    intro y hy uy
    rcases C.fr.gen y hy with rfl | rfl | rfl | rfl | rfl
    · exact absurd uy nsaI
    · exact absurd uy nsaA
    · exact absurd uy nsaX
    · rfl
    · exact absurd uy nsaK
  exact noRSinJ s a ⟨hs, C.fr.ha, sglSa⟩ (.inr rfl)

/-- **E120-A §§2–3**: `h = 0` or `h = 1` is impossible in `FormARed125`. -/
private theorem formAH01_125 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (G : FormARed125 S l g p q a x i j k m) (hh1 : G.h ≤ 1) : False := by
  have C := G.C
  have ⟨hA1, hB1, hBN, hD1, hM1, hN1, hV1, hR1, hS2, hh0⟩ :=
    (⟨G.hA1, G.hB1, G.hBN, G.hD1, G.hM1, G.hN1, G.hV1, G.hR1, G.hS2, G.hh0⟩ :
      1 ≤ G.A ∧ 1 ≤ G.B ∧ G.B ≤ G.N ∧ 1 ≤ G.D ∧ 1 ≤ G.M ∧ 1 ≤ G.N ∧
      1 ≤ G.V ∧ 1 ≤ G.R ∧ 2 ≤ G.S' ∧ 0 ≤ G.h)
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have ⟨ma, mx, mi, mj, mgk⟩ := C.memG
  -- 1. K_k = ∅
  have nKk : ¬ S.FullAt k := by
    by_cases hleD : (G.βk : Int) ≤ G.D
    · have hCjPos : 0 < (1 + G.h * G.M) * j := by
        have h1 : 1 ≤ 1 + G.h * G.M := by have := Int.mul_nonneg hh0 (by omega : (0 : Int) ≤ G.M); omega
        have := Int.mul_le_mul_of_nonneg_right h1 (by have := C.fr.hj.2.1; omega : (0 : Int) ≤ j)
        have := C.fr.hj.2.1; omega
      have hVaPos : 0 < G.V * a := by
        have := Int.mul_le_mul_of_nonneg_right hV1 (by have := C.fr.ha.2.1; omega : (0 : Int) ≤ a)
        have := C.fr.ha.2.1; omega
      refine S.twoDisjointNoFull125 C.fr.hk (v1 := p + i) (v2 := q + i) (c2 := G.D + G.h) G.ck hleD
        (S.scaleMem C.fr.hj.1 (n := 1 + G.h * G.M) (by have := Int.mul_nonneg hh0 (by omega : (0 : Int) ≤ G.M); omega))
        hCjPos (by rw [G.hpi]; omega) (by omega)
        (S.scaleMem C.fr.ha.1 (n := G.V) (by omega)) hVaPos (by rw [G.hqi]; omega) ?_
      intro z hz u1 u2
      rcases G.upiOnly z hz u1 with h1 | h1
      · rw [h1] at u2; rcases G.uqiOnly j C.fr.hj u2 with h2 | h2 <;> omega
      · exact h1
    · -- Must have h = 1 and β_k = D + 1; then r = W*k - a = p + i - j - x ⇒ F - r ∈ S!
      have hh1' : G.h = 1 := by have := G.hβkLe; omega
      have hβkEq : (G.βk : Int) = G.D + 1 := by have := G.hβkLe; omega
      rintro ⟨r, b, e⟩
      have hba := G.hKkSub r b e
      subst b
      obtain ⟨hr, _, n, ck', er⟩ := (S.entryIff C.fr.hk).mp e
      have hn : n = G.βk := Nat.succ.inj (S.criticalUnique ck' G.ck)
      subst n
      have hFr : S.F - r = (G.N - 1) * i + (G.M + 1) * j := by
        have h1 := G.hpi; rw [hh1', Int.one_mul] at h1
        have h2 := G.hqx; have h3 := G.hxk; have h4 := C.pq
        rw [multValue k G.βk, hβkEq] at er
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 er ⊢; omega
      exact (S.reflect C.t.asym hr).1.1 (S.via
        (S.add (S.scaleMem C.fr.hi.1 (n := G.N - 1) (by omega))
          (S.scaleMem C.fr.hj.1 (n := G.M + 1) (by omega))) hFr.symm)
  -- 2. K_a must be non-empty (else i, k, a all empty → contradicts 3 colours!)
  have hKaFull : S.FullAt a := by
    by_cases h : S.FullAt a; exact h
    exfalso
    obtain ⟨r2, hr2, nr2p, nr2q, _, _⟩ := S.thirdColour124 (r1 := p) (r2 := p) C.t
    obtain ⟨r3, hr3, nr3p, nr3q, nr32, nr32'⟩ := S.thirdColour124 (r1 := p) (r2 := r2) C.t
    have hsum := S.sumExclusiveThree124 (g := g) (r1 := p) (r2 := r2) (r3 := r3)
      ⟨nr2p, nr2q⟩ ⟨nr3p, nr3q⟩ ⟨nr32, nr32'⟩
    have ho1 := S.exclusiveOwned124 C.t C.nc C.hp
    have ho2 := S.exclusiveOwned124 C.t C.nc hr2
    have ho3 := S.exclusiveOwned124 C.t C.nc hr3
    have hle := S.fullAtBoundThreeEmpty124 C.t.nd C.t.len mi mgk ma ik (Ne.symm ai) (Ne.symm ak)
      G.nKi nKk h
    omega
  -- 3. Take r + b = D_a; show b = i
  obtain ⟨r, b, era⟩ := hKaFull
  have hba : b = i := by
    obtain ⟨hr, hb, n, ca', er⟩ := (S.entryIff C.fr.ha).mp era
    have hn : n = G.βa := Nat.succ.inj (S.criticalUnique ca' G.ca)
    subst n
    have hDaeq : mult a G.βa = (G.βa : Int) * a := multValue a G.βa
    have hneA : b ≠ a := fun h => by subst b; exact S.noLoop hr.1 a (S.atSingle hr.1 C.fr.ha era.2.2)
    have hneJ : b ≠ j := by
      intro h; subst b
      have hpos : 0 < (G.S' - 1) * x + G.B * i := by
        have p1 := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ G.S' - 1) (by have := C.fr.hx.2.1; omega : (0 : Int) ≤ x)
        have p2 := Int.mul_nonneg (by omega : (0 : Int) ≤ G.B) (by have := C.fr.hi.2.1; omega : (0 : Int) ≤ i)
        have := C.fr.hx.2.1; omega
      exact mixedGap125 C.fr.ha G.ca G.hβaLe
        (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 1) (by omega)) (S.scaleMem C.fr.hi.1 (n := G.B) (by omega)))
        hpos (by rw [G.hFj]; omega) era
    have hneK : b ≠ k := by
      intro h; subst b
      have hpos : 0 < (G.S' - 2) * x + G.B * i + (G.M - 1) * j := by
        have p1 := Int.mul_nonneg (by omega : (0 : Int) ≤ G.S' - 2) (by have := C.fr.hx.2.1; omega : (0 : Int) ≤ x)
        have p2 := Int.mul_le_mul_of_nonneg_right hB1 (by have := C.fr.hi.2.1; omega : (0 : Int) ≤ i)
        have p3 := Int.mul_nonneg (by omega : (0 : Int) ≤ G.M - 1) (by have := C.fr.hj.2.1; omega : (0 : Int) ≤ j)
        have := C.fr.hi.2.1; omega
      exact mixedGap125 C.fr.ha G.ca (c := G.A + G.R + 1) (by have := G.hβaLe; omega)
        (S.add (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 2) (by omega))
          (S.scaleMem C.fr.hi.1 (n := G.B) (by omega)))
          (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega)))
        hpos (by rw [G.hFk]; omega) era
    have hneX : b ≠ x := by
      intro h; subst b
      have hpos : 0 < (G.B - 1) * i + (G.D + G.h) * k := by
        have p1 := Int.mul_nonneg (by omega : (0 : Int) ≤ G.B - 1) (by have := C.fr.hi.2.1; omega : (0 : Int) ≤ i)
        have p2 := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ G.D + G.h) (by have := C.fr.hk.2.1; omega : (0 : Int) ≤ k)
        have := C.fr.hk.2.1; omega
      have hβleV : (G.βa : Int) ≤ G.A + G.V := by have := G.hβaLe; have := G.hR; omega
      exact mixedGap125 C.fr.ha G.ca hβleV
        (S.add (S.scaleMem C.fr.hi.1 (n := G.B - 1) (by omega))
          (S.scaleMem C.fr.hk.1 (n := G.D + G.h) (by omega)))
        hpos (by rw [G.hFx]; omega) era
    rcases C.fr.gen b hb with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd rfl hneA
    · exact absurd rfl hneX
    · exact absurd rfl hneJ
    · exact absurd rfl hneK
  subst b
  obtain ⟨hr, _, n, ca', er⟩ := (S.entryIff C.fr.ha).mp era
  have hn : n = G.βa := Nat.succ.inj (S.criticalUnique ca' G.ca)
  subst n
  let s := S.F - r
  have hs : S.P s := S.reflect C.t.asym hr
  have hDiffRP : r ≠ p ∧ r ≠ S.F - p := by
    constructor <;> intro hEq
    · rw [hEq] at era; exact ax (C.onlyCol a C.fr.ha (.inl ⟨i, era⟩))
    · have : r = q := by have := C.pq; omega
      rw [this] at era; exact ax (C.onlyCol a C.fr.ha (.inr ⟨i, era⟩))
  have hDiffSP : s ≠ p ∧ s ≠ S.F - p := ⟨fun h => hDiffRP.2 (by omega), fun h => hDiffRP.1 (by omega)⟩
  let z : Int := G.A + G.R - (G.βa : Int)
  have hz0 : 0 ≤ z := by have := G.hβaLe; omega
  have hsj : s + j = z * a + (G.S' - 1) * x + (G.B + 1) * i := by
    have h1 := G.hFj; rw [multValue a G.βa] at er
    simp only [s, z, Int.sub_mul, Int.add_mul, Int.one_mul] at h1 ⊢; omega
  have hsk : s + k = (z + 1) * a + (G.S' - 2) * x + (G.B + 1) * i + (G.M - 1) * j := by
    have h1 := G.hFk; rw [multValue a G.βa] at er
    simp only [s, z, Int.sub_mul, Int.add_mul, Int.one_mul] at h1 ⊢; omega
  have hsx : s + x = (z + 1 - G.h) * a + G.B * i + (G.D + G.h) * k := by
    have h1 := G.hFx; have hR := G.hR; rw [multValue a G.βa] at er
    simp only [s, z, hR, Int.sub_mul, Int.add_mul, Int.one_mul] at h1 ⊢; omega
  -- 4. Eliminate h = 0 and (h = 1, z ≥ 1) via surplus ≥ 2 on {r, s}
  by_cases hh0' : G.h = 0
  · have usxA : S.Uses (s + x) a :=
      S.usesOfScale124 C.fr.ha (c := z + 1 - G.h) (by omega)
        (S.add (S.scaleMem C.fr.hi.1 (n := G.B) (by omega))
          (S.scaleMem C.fr.hk.1 (n := G.D + G.h) (by omega))) (by omega)
    have usxI : S.Uses (s + x) i :=
      S.usesOfScale124 C.fr.hi (c := G.B) (by omega)
        (S.add (S.scaleMem C.fr.ha.1 (n := z + 1 - G.h) (by omega))
          (S.scaleMem C.fr.hk.1 (n := G.D + G.h) (by omega))) (by omega)
    have usxK : S.Uses (s + x) k :=
      S.usesOfScale124 C.fr.hk (c := G.D + G.h) (by omega)
        (S.add (S.scaleMem C.fr.ha.1 (n := z + 1 - G.h) (by omega))
          (S.scaleMem C.fr.hi.1 (n := G.B) (by omega))) (by omega)
    have occSx : 3 ≤ S.occ g (s + x) := S.occGeThree124 C.t.nd ma mi mgk ai ak ik usxA usxI usxK
    by_cases hM2 : 2 ≤ G.M
    · have uskA : S.Uses (s + k) a :=
        S.usesOfScale124 C.fr.ha (c := z + 1) (by omega)
          (S.add (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 2) (by omega))
            (S.scaleMem C.fr.hi.1 (n := G.B + 1) (by omega)))
            (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by omega)
      have uskI : S.Uses (s + k) i :=
        S.usesOfScale124 C.fr.hi (c := G.B + 1) (by omega)
          (S.add (S.add (S.scaleMem C.fr.ha.1 (n := z + 1) (by omega))
            (S.scaleMem C.fr.hx.1 (n := G.S' - 2) (by omega)))
            (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by omega)
      have uskJ : S.Uses (s + k) j :=
        S.usesOfScale124 C.fr.hj (c := G.M - 1) (by omega)
          (S.add (S.add (S.scaleMem C.fr.ha.1 (n := z + 1) (by omega))
            (S.scaleMem C.fr.hx.1 (n := G.S' - 2) (by omega)))
            (S.scaleMem C.fr.hi.1 (n := G.B + 1) (by omega))) (by omega)
      have occSk : 3 ≤ S.occ g (s + k) := S.occGeThree124 C.t.nd ma mi mj ai aj ij uskA uskI uskJ
      have h2 := S.exGeTwoOfTwoThree124 C.t C.nc hs mx mgk xk occSx occSk
      exact S.noTwoExclusiveWhenTwoEmpty125 C.t C.nc C.hp hs hDiffSP mi mgk ik G.nKi nKk h2
    · have hM1' : G.M = 1 := by omega
      have hWk0 : (G.D + 1) * k = (G.S' - 1) * x + i := by
        have := G.hWk; rw [hh0', hM1'] at this; simp at this; exact this
      have usjX : S.Uses (s + j) x :=
        S.usesOfScale124 C.fr.hx (c := G.S' - 1) (by omega)
          (S.add (S.scaleMem C.fr.ha.1 hz0) (S.scaleMem C.fr.hi.1 (n := G.B + 1) (by omega))) (by omega)
      have usjI : S.Uses (s + j) i :=
        S.usesOfScale124 C.fr.hi (c := G.B + 1) (by omega)
          (S.add (S.scaleMem C.fr.ha.1 hz0) (S.scaleMem C.fr.hx.1 (n := G.S' - 1) (by omega))) (by omega)
      have usjK : S.Uses (s + j) k :=
        S.usesOfScale124 C.fr.hk (c := G.D + 1) (by omega)
          (S.add (S.scaleMem C.fr.ha.1 hz0) (S.scaleMem C.fr.hi.1 (n := G.B) (by omega))) (by
            rw [hsj, Int.add_mul, Int.one_mul]; omega)
      have occSj : 3 ≤ S.occ g (s + j) := S.occGeThree124 C.t.nd mx mi mgk xi xk ik usjX usjI usjK
      have h2 := S.exGeTwoOfTwoThree124 C.t C.nc hs mx mj xj occSx occSj
      exact S.noTwoExclusiveWhenTwoEmpty125 C.t C.nc C.hp hs hDiffSP mi mgk ik G.nKi nKk h2
  · have hh1' : G.h = 1 := by omega
    by_cases hz1 : 1 ≤ z
    · have hsx1 : s + x = z * a + G.B * i + (G.D + 1) * k := by
        rw [hsx, hh1']; simp only [Int.add_sub_cancel]
      have usxA : S.Uses (s + x) a :=
        S.usesOfScale124 C.fr.ha (c := z) (by omega)
          (S.add (S.scaleMem C.fr.hi.1 (n := G.B) (by omega))
            (S.scaleMem C.fr.hk.1 (n := G.D + 1) (by omega))) (by omega)
      have usxI : S.Uses (s + x) i :=
        S.usesOfScale124 C.fr.hi (c := G.B) (by omega)
          (S.add (S.scaleMem C.fr.ha.1 (n := z) (by omega))
            (S.scaleMem C.fr.hk.1 (n := G.D + 1) (by omega))) (by omega)
      have usxK : S.Uses (s + x) k :=
        S.usesOfScale124 C.fr.hk (c := G.D + 1) (by omega)
          (S.add (S.scaleMem C.fr.ha.1 (n := z) (by omega))
            (S.scaleMem C.fr.hi.1 (n := G.B) (by omega))) (by omega)
      have occSx : 3 ≤ S.occ g (s + x) := S.occGeThree124 C.t.nd ma mi mgk ai ak ik usxA usxI usxK
      have usjA : S.Uses (s + j) a :=
        S.usesOfScale124 C.fr.ha (c := z) (by omega)
          (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 1) (by omega))
            (S.scaleMem C.fr.hi.1 (n := G.B + 1) (by omega))) (by omega)
      have usjX : S.Uses (s + j) x :=
        S.usesOfScale124 C.fr.hx (c := G.S' - 1) (by omega)
          (S.add (S.scaleMem C.fr.ha.1 (n := z) (by omega))
            (S.scaleMem C.fr.hi.1 (n := G.B + 1) (by omega))) (by omega)
      have usjI : S.Uses (s + j) i :=
        S.usesOfScale124 C.fr.hi (c := G.B + 1) (by omega)
          (S.add (S.scaleMem C.fr.ha.1 (n := z) (by omega))
            (S.scaleMem C.fr.hx.1 (n := G.S' - 1) (by omega))) (by omega)
      have occSj : 3 ≤ S.occ g (s + j) := S.occGeThree124 C.t.nd ma mx mi ax ai xi usjA usjX usjI
      have h2 := S.exGeTwoOfTwoThree124 C.t C.nc hs mx mj xj occSx occSj
      exact S.noTwoExclusiveWhenTwoEmpty125 C.t C.nc C.hp hs hDiffSP mi mgk ik G.nKi nKk h2
    · -- 5. A.md §3: h = 1, z = 0
      have hz0' : z = 0 := by omega
      have hβaEq : (G.βa : Int) = G.A + G.R := by omega
      have hRaI : r + a + i = (G.M + 1) * j + x + (G.N - G.B) * i := by
        have h1 := G.hAa; rw [hh1', Int.one_mul] at h1
        rw [multValue a G.βa, hβaEq] at er
        simp only [Int.add_mul, Int.one_mul] at h1 er ⊢; omega
      have hNBgt : G.B < G.N := by
        by_cases heq : G.N = G.B
        · exfalso
          rw [heq, Int.sub_self, Int.zero_mul, Int.add_zero] at hRaI
          obtain ⟨cx, ci, cj, ck, hcx, hci, hcj, hck, hfa⟩ :=
            factorNoA125 C (hr.1.2 a C.fr.ha.1 C.fr.ha.2.1) (S.noLoop hr.1 a)
          have hcjGe := jGeM1_125 G hr hDiffRP.1 (by have := C.pq; omega)
            hcx hci hcj hck hfa (.inr hh1')
          have hxi : x - i = cx * x + ci * i + (cj - (G.M + 1)) * j + ck * k := by
            rw [Int.sub_mul]; omega
          have hmxi : S.mem (x - i) := S.via
            (S.add (S.add (S.add (S.scaleMem C.fr.hx.1 hcx) (S.scaleMem C.fr.hi.1 hci))
              (S.scaleMem C.fr.hj.1 (n := cj - (G.M + 1)) (by omega))) (S.scaleMem C.fr.hk.1 hck))
            hxi.symm
          exact xi (S.atomNoSum124 C.fr.hx C.fr.hi.1 hmxi C.fr.hi.2.1 (by
            have := S.pos hmxi; by_cases h0 : x - i = 0; exact absurd (by omega : x = i) xi; omega)
            (by omega)).elim
        · omega
      let n0 : Int := G.N - G.B - 1
      have hn0 : 0 ≤ n0 := by omega
      have hraEq : r + a = (G.M + 1) * j + x + n0 * i := by
        simp only [n0, Int.sub_mul, Int.one_mul] at hRaI ⊢; omega
      have hrkEq : r + k = (2 * G.M + 1) * j + n0 * i := by
        have h1 : (r + k) + a = (r + a) + k := by omega
        have h2 := G.hxk
        simp only [Int.add_mul, Int.one_mul, Int.mul_assoc] at hraEq ⊢; omega
      have noRSinJ : ∀ u h, S.Entry u h j → u = r ∨ u = s → False := by
        intro u h ej hu
        obtain ⟨r3, hr3, nr3p, nr3q, nr3r, nr3s⟩ := S.thirdColour124 (r1 := p) (r2 := r) C.t
        have ho3 := S.exclusiveOwned124 C.t C.nc hr3
        obtain ⟨y, my, ex3⟩ := (numPos C.t.nd).mp ho3
        have hy := (C.t.atoms y).mp my
        obtain ⟨u3, b3, _, e3⟩ := ex3.2.1
        have nyx : y ≠ x := fun hEq => by
          subst y; rcases S.exclusiveDisjoint124 C.exX ex3 with h1 | h1
          · exact nr3p h1
          · exact nr3q h1
        have nyi : y ≠ i := fun hEq => by subst y; exact G.nKi ⟨u3, b3, e3⟩
        have nyk : y ≠ k := fun hEq => by subst y; exact nKk ⟨u3, b3, e3⟩
        have nya : y ≠ a := fun hEq => by
          subst y; rcases ex3.2.2 r i era with h1 | h1
          · exact nr3r h1.symm
          · exact nr3s (by omega)
        have nyj : y ≠ j := fun hEq => by
          subst y; rcases ex3.2.2 u h ej with h1 | h1
          · rcases hu with rfl | rfl
            · exact nr3r h1.symm
            · exact nr3s (by omega)
          · rcases hu with rfl | rfl
            · exact nr3s (by omega)
            · exact nr3r (by omega)
        rcases C.fr.gen y hy with rfl | rfl | rfl | rfl | rfl
        · exact nyi rfl
        · exact nya rfl
        · exact nyx rfl
        · exact nyj rfl
        · exact nyk rfl
      have nsaI : ¬ S.Uses (s + a) i := fun u =>
        S.noBothUsesPair125 (r := r) (s := s) (by omega) (S.atSingle hr.1 C.fr.hi era.2.2) u
      have nsaA : ¬ S.Uses (s + a) a := S.noLoop hs.1 a
      by_cases hnPos : 1 ≤ n0
      · have uraJ : S.Uses (r + a) j :=
          S.usesOfScale124 C.fr.hj (c := G.M + 1) (by omega)
            (S.add C.fr.hx.1 (S.scaleMem C.fr.hi.1 hn0)) (by omega)
        have uraX : S.Uses (r + a) x :=
          S.usesOfAdd124 (S.add (S.scaleMem C.fr.hj.1 (n := G.M + 1) (by omega))
            (S.scaleMem C.fr.hi.1 hn0)) (by omega)
        have uraI : S.Uses (r + a) i :=
          S.usesOfScale124 C.fr.hi hnPos
            (S.add (S.scaleMem C.fr.hj.1 (n := G.M + 1) (by omega)) C.fr.hx.1) (by omega)
        have occRa : 3 ≤ S.occ g (r + a) := S.occGeThree124 C.t.nd mj mx mi (Ne.symm xj) (Ne.symm ij) xi uraJ uraX uraI
        have nsaK : ¬ S.Uses (s + a) k := by
          intro uk
          have hsx0 : s + x = G.B * i + (G.D + 1) * k := by
            rw [hsx, hz0', hh1']; simp only [Int.zero_add, Int.sub_self, Int.zero_mul, Int.zero_add]
          have usxJ : S.Uses (s + x) j :=
            S.usesOfScale124 C.fr.hj hM1 uk (by have := G.hxk; omega)
          have usxI : S.Uses (s + x) i :=
            S.usesOfScale124 C.fr.hi hB1 (S.scaleMem C.fr.hk.1 (n := G.D + 1) (by omega)) hsx0
          have usxK : S.Uses (s + x) k :=
            S.usesOfScale124 C.fr.hk (c := G.D + 1) (by omega) (S.scaleMem C.fr.hi.1 (n := G.B) (by omega))
              (by rw [hsx0]; omega)
          have occSx : 3 ≤ S.occ g (s + x) := S.occGeThree124 C.t.nd mj mi mgk (Ne.symm ij) jk ik usxJ usxI usxK
          have h2 := S.exGeTwoOfTwoThreeSameColour125 C.t C.nc hr (.inr rfl) ma mx ax occRa occSx
          exact S.noTwoExclusiveWhenTwoEmpty125 C.t C.nc C.hp hr hDiffRP mi mgk ik G.nKi nKk h2
        have nsaX : ¬ S.Uses (s + a) x := by
          intro ux
          have hsk0 : s + k = a + (G.S' - 2) * x + (G.B + 1) * i + (G.M - 1) * j := by
            rw [hsk, hz0']; simp only [Int.zero_add, Int.one_mul]
          have uskJ : S.Uses (s + k) j :=
            S.usesOfScale124 C.fr.hj hM1 ux (by have := G.hxk; omega)
          have uskA : S.Uses (s + k) a :=
            S.usesOfAdd124 (S.add (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 2) (by omega))
              (S.scaleMem C.fr.hi.1 (n := G.B + 1) (by omega)))
              (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by rw [hsk0]; omega)
          have uskI : S.Uses (s + k) i :=
            S.usesOfScale124 C.fr.hi (c := G.B + 1) (by omega)
              (S.add (S.add C.fr.ha.1 (S.scaleMem C.fr.hx.1 (n := G.S' - 2) (by omega)))
                (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by rw [hsk0]; omega)
          have occSk : 3 ≤ S.occ g (s + k) := S.occGeThree124 C.t.nd ma mi mj ai aj ij uskA uskI uskJ
          have h2 := S.exGeTwoOfTwoThreeSameColour125 C.t C.nc hr (.inr rfl) ma mgk ak occRa occSk
          exact S.noTwoExclusiveWhenTwoEmpty125 C.t C.nc C.hp hr hDiffRP mi mgk ik G.nKi nKk h2
        have sglSa : S.Single (s + a) j := by
          intro y hy uy
          rcases C.fr.gen y hy with rfl | rfl | rfl | rfl | rfl
          · exact absurd uy nsaI
          · exact absurd uy nsaA
          · exact absurd uy nsaX
          · rfl
          · exact absurd uy nsaK
        exact noRSinJ s a ⟨hs, C.fr.ha, sglSa⟩ (.inr rfl)
      · have hn0' : n0 = 0 := by omega
        rw [hn0', Int.zero_mul, Int.add_zero] at hrkEq
        obtain ⟨βj, _, cj⟩ := S.critExistsNat124 C.fr.hj C.fr.ha aj
        by_cases hβjBig : 2 * G.M + 1 ≤ (βj : Int)
        · have sglRk : S.Single (r + k) j := by
            have lt : (2 * G.M + 1).toNat < βj + 1 := by omega
            have eq : mult j (2 * G.M + 1).toNat = r + k := by
              rw [multValue, show ((2 * G.M + 1).toNat : Int) = 2 * G.M + 1 by omega, hrkEq]
            rw [← eq]; exact S.shortSingle cj lt
          exact noRSinJ r k ⟨hr, C.fr.hk, sglRk⟩ (.inl rfl)
        · have hsk0 : s + k = a + (G.S' - 2) * x + (G.B + 1) * i + (G.M - 1) * j := by
            rw [hsk, hz0']; simp only [Int.zero_add, Int.one_mul]
          exact formAH1N0_125 G hh1' nKk hr hs (by simp only [s]; omega) hDiffSP cj (by omega)
            hrkEq hsk0 nsaI nsaA noRSinJ

/-- **E120-A2 §1**: for `h ≥ 2`, `C_k` cannot have 2-support `{j, k}`, and any entry `Entry t b a`
    in column `a` forces `b ∈ {x, i}`, `β_a = A + R`, and equations (2) for `t + a` and `t + k`. -/
private theorem formA2KaEq_125 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (G : FormARed125 S l g p q a x i j k m) (hh2 : 2 ≤ G.h) :
    (¬ ∀ y, S.Atom y → S.Uses (mult k (G.βk + 1)) y → y = k ∨ y = j) ∧
    ∀ t b, S.Entry t b a →
      (b = x ∨ b = i) ∧ (G.βa : Int) = G.A + G.R ∧
      let e : Int := if b = x then 1 else 0
      let d : Int := G.h - e
      let n : Int := G.N - G.B - 1 + e
      1 ≤ d ∧ 0 ≤ n ∧
      t + a = (G.M + 1) * j + d * x + n * i ∧
      t + k = (2 * G.M + 1) * j + (d - 1) * x + n * i ∧
      (S.F - t) + j = (G.S' - 1 + e) * x + (G.B + 1 - e) * i ∧
      (S.F - t) + k = a + (G.S' - 2 + e) * x + (G.B + 1 - e) * i + (G.M - 1) * j := by
  have C := G.C
  have ⟨hA1, hB1, hBN, hD1, hM1, hN1, hV1, hR1, hS2, hh0⟩ :=
    (⟨G.hA1, G.hB1, G.hBN, G.hD1, G.hM1, G.hN1, G.hV1, G.hR1, G.hS2, G.hh0⟩ :
      1 ≤ G.A ∧ 1 ≤ G.B ∧ G.B ≤ G.N ∧ 1 ≤ G.D ∧ 1 ≤ G.M ∧ 1 ≤ G.N ∧
      1 ≤ G.V ∧ 1 ≤ G.R ∧ 2 ≤ G.S' ∧ 0 ≤ G.h)
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have hCkNotKJ : ¬ ∀ y, S.Atom y → S.Uses (mult k (G.βk + 1)) y → y = k ∨ y = j := by
    intro onlyKJ
    by_cases hlt : (G.βk : Int) < G.D + G.h
    · obtain ⟨y, hy, yne, uy⟩ := S.critUsesOther124 C.fr.hk G.ck
      have hyj : y = j := by rcases onlyKJ y hy uy with h1 | h1; exact absurd h1 yne; exact h1
      subst y
      have uqiJ := S.critSubUses124 C.fr.hk (v := q + i) (by omega : ((G.βk + 1 : Nat) : Int) ≤ G.D + G.h)
        (S.scaleMem C.fr.ha.1 (n := G.V) (by omega)) (by rw [G.hqi]; omega) uy
      rcases G.uqiOnly j C.fr.hj uqiJ with h1 | h1 <;> omega
    · have hEq : (G.βk : Int) = G.D + G.h := by have := G.hβkLe; omega
      have hCkEq : mult k (G.βk + 1) = (G.S' - 1) * x + i + G.h * a + (G.M - 1) * j := by
        rw [multValue k (G.βk + 1), Int.natCast_add, Int.natCast_one, hEq]; exact G.hWk
      have uI : S.Uses (mult k (G.βk + 1)) i :=
        S.usesOfAdd124 (S.add (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 1) (by omega))
          (S.scaleMem C.fr.ha.1 hh0)) (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by omega)
      rcases onlyKJ i C.fr.hi uI with h1 | h1 <;> omega
  refine ⟨hCkNotKJ, ?_⟩
  intro t b eta
  obtain ⟨ht, hb, n, ca', et⟩ := (S.entryIff C.fr.ha).mp eta
  have hn : n = G.βa := Nat.succ.inj (S.criticalUnique ca' G.ca)
  subst n
  have hDiffTP : t ≠ p ∧ t ≠ q := by
    constructor <;> intro hEq
    · rw [hEq] at eta; exact ax (C.onlyCol a C.fr.ha (.inl ⟨b, eta⟩))
    · rw [hEq] at eta; exact ax (C.onlyCol a C.fr.ha (.inr ⟨b, eta⟩))
  -- b ∈ {x, i} since F + j and F + k contain D_a + positive
  have hbXI : b = x ∨ b = i := by
    have hneA : b ≠ a := fun h => by subst b; exact S.noLoop ht.1 a (S.atSingle ht.1 C.fr.ha eta.2.2)
    have hneJ : b ≠ j := fun h => by
      subst b
      have hpos : 0 < (G.S' - 1) * x + G.B * i := by
        have p1 := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ G.S' - 1) (by have := C.fr.hx.2.1; omega : (0 : Int) ≤ x)
        have p2 := Int.mul_nonneg (by omega : (0 : Int) ≤ G.B) (by have := C.fr.hi.2.1; omega : (0 : Int) ≤ i)
        have := C.fr.hx.2.1; omega
      exact mixedGap125 C.fr.ha G.ca G.hβaLe
        (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 1) (by omega)) (S.scaleMem C.fr.hi.1 (n := G.B) (by omega)))
        hpos (by rw [G.hFj]; omega) eta
    have hneK : b ≠ k := fun h => by
      subst b
      have hpos : 0 < (G.S' - 2) * x + G.B * i + (G.M - 1) * j := by
        have p1 := Int.mul_nonneg (by omega : (0 : Int) ≤ G.S' - 2) (by have := C.fr.hx.2.1; omega : (0 : Int) ≤ x)
        have p2 := Int.mul_le_mul_of_nonneg_right hB1 (by have := C.fr.hi.2.1; omega : (0 : Int) ≤ i)
        have p3 := Int.mul_nonneg (by omega : (0 : Int) ≤ G.M - 1) (by have := C.fr.hj.2.1; omega : (0 : Int) ≤ j)
        have := C.fr.hi.2.1; omega
      exact mixedGap125 C.fr.ha G.ca (c := G.A + G.R + 1) (by have := G.hβaLe; omega)
        (S.add (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 2) (by omega))
          (S.scaleMem C.fr.hi.1 (n := G.B) (by omega)))
          (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega)))
        hpos (by rw [G.hFk]; omega) eta
    rcases C.fr.gen b hb with rfl | rfl | rfl | rfl | rfl
    · exact .inr rfl
    · exact absurd rfl hneA
    · exact .inl rfl
    · exact absurd rfl hneJ
    · exact absurd rfl hneK
  let e : Int := if b = x then 1 else 0
  have heEq : b = e * x + (1 - e) * i := by
    rcases hbXI with rfl | rfl
    · simp [e]
    · simp [e, Ne.symm xi]
  let z : Int := G.A + G.R - (G.βa : Int)
  have hz0 : 0 ≤ z := by have := G.hβaLe; omega
  let u := S.F - t
  have huj : u + j = z * a + (G.S' - 1 + e) * x + (G.B + 1 - e) * i := by
    have h1 := G.hFj; rw [multValue a G.βa] at et
    simp only [u, z, Int.sub_mul, Int.add_mul, Int.one_mul] at h1 heEq ⊢; omega
  have huk : u + k = (z + 1) * a + (G.S' - 2 + e) * x + (G.B + 1 - e) * i + (G.M - 1) * j := by
    have h1 := G.hFk; rw [multValue a G.βa] at et
    simp only [u, z, Int.sub_mul, Int.add_mul, Int.one_mul] at h1 heEq ⊢; omega
  have uukA : S.Uses (u + k) a :=
    S.usesOfScale124 C.fr.ha (c := z + 1) (by omega)
      (S.add (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 2 + e) (by simp only [e]; split <;> omega))
        (S.scaleMem C.fr.hi.1 (n := G.B + 1 - e) (by simp only [e]; split <;> omega)))
        (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by omega)
  have ntaK : ¬ S.Uses (t + a) k := fun uk => S.noBothUsesPair125 (r := t) (s := u) (by omega) uk uukA
  obtain ⟨cx, ci, cj, ck, hcx, hci, hcj, hck, hta⟩ :=
    factorNoA125 C (ht.1.2 a C.fr.ha.1 C.fr.ha.2.1) (S.noLoop ht.1 a)
  have hck0 : ck = 0 := by
    by_cases h0 : ck = 0; exact h0
    exfalso
    exact ntaK (S.usesOfScale124 C.fr.hk (c := ck) (by omega)
      (S.add (S.add (S.scaleMem C.fr.hx.1 hcx) (S.scaleMem C.fr.hi.1 hci))
        (S.scaleMem C.fr.hj.1 hcj)) (by omega))
  have hcjGe := jGeM1_125 G ht hDiffTP.1 hDiffTP.2 hcx hci hcj hck hta (.inl hck0)
  let T : Int := cx * x + ci * i + (cj - (G.M + 1)) * j
  have hTm : S.mem T :=
    S.add (S.add (S.scaleMem C.fr.hx.1 hcx) (S.scaleMem C.fr.hi.1 hci))
      (S.scaleMem C.fr.hj.1 (n := cj - (G.M + 1)) (by omega))
  have hTrel : T + b + z * a = G.h * x + (G.N - G.B) * i := by
    have := G.hAa; rw [multValue a G.βa] at et; rw [hck0, Int.zero_mul, Int.add_zero] at hta
    simp only [T, z, Int.sub_mul, Int.add_mul, Int.one_mul] at this ⊢; omega
  have hzZero : z = 0 := by
    by_cases h0 : z = 0; exact h0
    exfalso
    have uA : S.Uses (G.h * x + (G.N - G.B) * i) a :=
      S.usesOfScale124 C.fr.ha (c := z) (by omega) (S.add hTm hb.1) (by omega)
    have hrem : S.mem (((m : Int) - 1 - G.h) * x + G.B * i + G.M * j) :=
      S.add (S.add (S.scaleMem C.fr.hx.1 (n := (m : Int) - 1 - G.h) (by have := G.hm; omega))
        (S.scaleMem C.fr.hi.1 (n := G.B) (by omega))) (S.scaleMem C.fr.hj.1 (n := G.M) (by omega))
    exact S.gap (S.via (S.add uA hrem) (by
      have := G.hFa1; simp only [Int.sub_mul, Int.one_mul] at this ⊢; omega))
  have hβaEq : (G.βa : Int) = G.A + G.R := by omega
  have hn0 : 0 ≤ G.N - G.B - 1 + e := by
    by_cases he : b = x
    · simp only [e, he, ↓reduceIte]; omega
    · simp only [e, he, ↓reduceIte]
      have hbi : b = i := by rcases hbXI with h1 | h1; exact absurd h1 he; exact h1
      by_cases hNB : G.N = G.B
      · exfalso
        rw [hbi, hzZero, Int.zero_mul, Int.add_zero, hNB, Int.sub_self, Int.zero_mul, Int.add_zero] at hTrel
        have hSgl : S.Single (G.h * x) x := by
          have lt : G.h.toNat < m + 1 := by have := G.hm; omega
          have eq : mult x G.h.toNat = G.h * x := by
            rw [multValue, show (G.h.toNat : Int) = G.h by omega]
          rw [← eq]; exact S.shortSingle C.critX lt
        exact xi (hSgl i C.fr.hi (S.usesOfAdd124 hTm (by omega))).symm
      · omega
  have hd1 : 1 ≤ G.h - e := by simp only [e]; split <;> omega
  have htaEq : t + a = (G.M + 1) * j + (G.h - e) * x + (G.N - G.B - 1 + e) * i := by
    rw [hck0, Int.zero_mul, Int.add_zero] at hta
    rw [hzZero, Int.zero_mul, Int.add_zero] at hTrel
    simp only [T, Int.sub_mul, Int.add_mul, Int.one_mul] at hTrel heEq ⊢; omega
  have htkEq : t + k = (2 * G.M + 1) * j + (G.h - e - 1) * x + (G.N - G.B - 1 + e) * i := by
    have h1 : (t + k) + a = (t + a) + k := by omega
    have h2 := G.hxk
    simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_assoc] at htaEq ⊢; omega
  simp only [hzZero, Int.zero_mul, Int.zero_add, Int.one_mul] at huj huk
  exact ⟨hbXI, hβaEq, hd1, hn0, htaEq, htkEq, huj, huk⟩

/-- Part 3 of `formAH2NoK_125` (steps 7–10: `v + a` analysis and final `shortSingle` contradiction). -/
private theorem formAH2NoK_part3_125 {l g : List Int} {p q a x i j k v w J : Int} {m βj : Nat}
    (G : FormARed125 S l g p q a x i j k m)
    (nKk : ¬ S.FullAt k)
    (hv : S.P v) (hw : S.P w) (hvw : v + w = S.F)
    (hDiffVP : v ≠ p ∧ v ≠ S.F - p) (hDiffWP : w ≠ p ∧ w ≠ S.F - p)
    (ev : S.Entry v i j) (cj : S.Critical j (βj + 1)) (hβjEqJ : (βj : Int) = J)
    (evEq : v + i = mult j βj)
    (uwaX : S.Uses (w + a) x) (occWa : 3 ≤ S.occ g (w + a))
    (nWentry : ∀ h' y', S.Entry w h' y' → False)
    (hCiNotIJ : ¬ ∀ z, S.Atom z → S.Uses (mult i (G.βi + 1)) z → z = i ∨ z = j) : False := by
  have C := G.C
  have ⟨hD1, hM1, hN1, hV1, hh0⟩ :=
    (⟨G.hD1, G.hM1, G.hN1, G.hV1, G.hh0⟩ : 1 ≤ G.D ∧ 1 ≤ G.M ∧ 1 ≤ G.N ∧ 1 ≤ G.V ∧ 0 ≤ G.h)
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have ⟨ma, mx, mi, mj, mgk⟩ := C.memG
  have hwjMixed : ∀ z, ¬ S.Single (w + j) z := fun z sgl => nWentry j z ⟨hw, C.fr.hj, sgl⟩
  have nwjI : ¬ S.Uses (w + j) i := fun u' =>
    S.noBothUsesPair125 hvw (S.atSingle hv.1 C.fr.hi ev.2.2) u'
  have nwjJ : ¬ S.Uses (w + j) j := S.noLoop hw.1 j
  -- 7. v + a cannot use x
  have nvaX : ¬ S.Uses (v + a) x := by
    intro ux
    obtain ⟨cx, ci, cj', ck', hcx, hci, hcj', hck', hfa⟩ :=
      factorNoA125 C ux (by intro u'; exact S.noLoop hv.1 a (S.via (S.add u' C.fr.hx.1) (by omega)))
    have hfa' : v + a = (cx + 1) * x + ci * i + cj' * j + ck' * k := by rw [Int.add_mul, Int.one_mul]; omega
    have hck0 : ck' = 0 := by
      by_cases h0 : ck' = 0; exact h0
      exfalso
      exact S.noLoop hv.1 a (S.usesOfAdd124
        (S.add (S.add (S.add (S.scaleMem C.fr.hx.1 hcx) (S.scaleMem C.fr.hi.1 hci))
          (S.scaleMem C.fr.hj.1 (n := cj' + G.M) (by omega)))
          (S.scaleMem C.fr.hk.1 (n := ck' - 1) (by omega)))
        (by have := G.hxk; simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at hfa' ⊢; omega))
    have nvq : v ≠ q := fun h => hDiffVP.2 (by have := C.pq; omega)
    have hcjGe := jGeM1_125 G hv hDiffVP.1 nvq
      (cx := cx + 1) (by omega) hci hcj' hck' hfa' (.inl hck0)
    have uvaJ : S.Uses (v + a) j :=
      S.usesOfScale124 C.fr.hj (c := cj') (by omega)
        (S.add (S.add (S.scaleMem C.fr.hx.1 (n := cx + 1) (by omega)) (S.scaleMem C.fr.hi.1 hci))
          (S.scaleMem C.fr.hk.1 hck')) (by omega)
    have uvkJ : S.Uses (v + k) j := S.usesOfScale124 C.fr.hj hM1 ux (by have := G.hxk; omega)
    have nwjA : ¬ S.Uses (w + j) a := fun u' => S.noBothUsesPair125 hvw uvaJ u'
    have nwjK : ¬ S.Uses (w + j) k := fun u' => S.noBothUsesPair125 hvw uvkJ u'
    exact hwjMixed x (fun z hz uz => by
      rcases C.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
      · exact absurd uz nwjI
      · exact absurd uz nwjA
      · rfl
      · exact absurd uz nwjJ
      · exact absurd uz nwjK)
  -- 8. v + a cannot use both k and j
  have nvaKJ : ¬ (S.Uses (v + a) k ∧ S.Uses (v + a) j) := by
    rintro ⟨uk, uj⟩
    have uvxJ : S.Uses (v + x) j := S.usesOfScale124 C.fr.hj hM1 uk (by have := G.hxk; omega)
    have nwjA : ¬ S.Uses (w + j) a := fun u' => S.noBothUsesPair125 hvw uj u'
    have nwjX : ¬ S.Uses (w + j) x := fun u' => S.noBothUsesPair125 hvw uvxJ u'
    exact hwjMixed k (fun z hz uz => by
      rcases C.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
      · exact absurd uz nwjI
      · exact absurd uz nwjA
      · exact absurd uz nwjX
      · exact absurd uz nwjJ
      · rfl)
  -- v + a cannot be single-supported
  have hvaMixed : ∀ z, ¬ S.Single (v + a) z := by
    intro z sgl
    have eva : S.Entry v a z := ⟨hv, C.fr.ha, sgl⟩
    have hz : S.Atom z := by
      obtain ⟨y, hy, uy⟩ := S.anyUse (hv.1.2 a C.fr.ha.1 C.fr.ha.2.1) (by
        have := S.pfPositive hv.1; have := C.fr.ha.2.1; omega)
      exact (sgl y hy uy) ▸ hy
    rcases C.fr.gen z hz with h | h | h | h | h
    · subst z; exact G.nKi ⟨v, a, eva⟩
    · subst z; exact S.noLoop hv.1 a (S.atSingle hv.1 C.fr.ha sgl)
    · subst z; rcases C.exX.2.2 v a eva with h1 | h1; exact hDiffVP.1 h1; exact hDiffVP.2 h1
    · subst z; have := S.sameColumn C.fr.hj eva ev; exact ai (by omega)
    · subst z; exact nKk ⟨v, a, eva⟩
  have nvaA : ¬ S.Uses (v + a) a := S.noLoop hv.1 a
  have hCiEq : mult i (G.βi + 1) = (G.V + 1) * a + (G.D + G.h - 1) * k := by
    rw [multValue i (G.βi + 1), Int.natCast_add, Int.natCast_one, ← G.hNβi]; exact G.hNi
  have uCiA : S.Uses (mult i (G.βi + 1)) a :=
    S.usesOfScale124 C.fr.ha (c := G.V + 1) (by omega)
      (S.scaleMem C.fr.hk.1 (n := G.D + G.h - 1) (by omega)) hCiEq
  -- 9. v + a cannot use k
  have nvaK : ¬ S.Uses (v + a) k := by
    intro uk
    have nvaJ : ¬ S.Uses (v + a) j := fun uj => nvaKJ ⟨uk, uj⟩
    have onlyVaIK : ∀ z, S.Atom z → S.Uses (v + a) z → z = i ∨ z = k := fun z hz uz => by
      rcases C.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact absurd uz nvaA
      · exact absurd uz nvaX
      · exact absurd uz nvaJ
      · exact .inr rfl
    have uvaI : S.Uses (v + a) i := by
      by_cases h : S.Uses (v + a) i; exact h
      exfalso; exact hvaMixed k (fun z hz uz => by
        rcases onlyVaIK z hz uz with h1 | h1; exact absurd (h1 ▸ uz) h; exact h1)
    have hCiNotIK : ¬ ∀ z, S.Atom z → S.Uses (mult i (G.βi + 1)) z → z = i ∨ z = k := fun onlyIK => by
      rcases onlyIK a C.fr.ha uCiA with h1 | h1 <;> omega
    obtain ⟨L', K', hL'1, hK'1, hvaEq⟩ :=
      S.mixedWordOfNotTwo125 (hv.1.2 a C.fr.ha.1 C.fr.ha.2.1) C.fr.hi C.fr.hk ik G.ci onlyVaIK uvaI uk hCiNotIK
    have hL'le : L' ≤ G.N := by
      by_cases hgt : G.N + 1 ≤ L'
      · exfalso
        exact nvaA (S.critSubUses124 C.fr.hi (v := v + a)
          (by have := G.hNβi; omega : ((G.βi + 1 : Nat) : Int) ≤ L')
          (S.scaleMem C.fr.hk.1 (n := K') (by omega)) hvaEq uCiA)
      · omega
    have hK'2 : 2 ≤ K' := by
      by_cases h1 : K' = 1
      · exfalso
        have hqv : q = v + (G.N - L') * i := by
          have := G.hqa; rw [h1, Int.one_mul] at hvaEq; rw [Int.sub_mul]; omega
        have hm' := S.scaleMem C.fr.hi.1 (n := G.N - L') (by omega)
        have hpos : 0 < (G.N - L') * i := by have := S.pos hm'; have := C.pq; omega
        exact C.hq.1.1 (hqv ▸ hv.1.2 _ hm' hpos)
      · omega
    have hvxEq : v + x = L' * i + G.M * j + (K' - 1) * k := by
      have h1 : (v + x) + k = (v + a) + G.M * j := by have := G.hxk; omega
      rw [hvaEq] at h1; rw [Int.sub_mul, Int.one_mul]; omega
    have uvxI : S.Uses (v + x) i :=
      S.usesOfScale124 C.fr.hi hL'1
        (S.add (S.scaleMem C.fr.hj.1 (n := G.M) (by omega)) (S.scaleMem C.fr.hk.1 (n := K' - 1) (by omega))) (by omega)
    have uvxJ : S.Uses (v + x) j :=
      S.usesOfScale124 C.fr.hj hM1
        (S.add (S.scaleMem C.fr.hi.1 (n := L') (by omega)) (S.scaleMem C.fr.hk.1 (n := K' - 1) (by omega))) (by omega)
    have uvxK : S.Uses (v + x) k :=
      S.usesOfScale124 C.fr.hk (c := K' - 1) (by omega)
        (S.add (S.scaleMem C.fr.hi.1 (n := L') (by omega)) (S.scaleMem C.fr.hj.1 (n := G.M) (by omega))) (by omega)
    have occVx : 3 ≤ S.occ g (v + x) := S.occGeThree124 C.t.nd mi mj mgk ij ik jk uvxI uvxJ uvxK
    have h2 := S.exGeTwoOfTwoThreeSameColour125 C.t C.nc hw (.inr (by omega)) ma mx ax occWa occVx
    exact S.noTwoExclusiveWhenTwoEmpty125 C.t C.nc C.hp hw hDiffWP mi mgk ik G.nKi nKk h2
  -- 10. Therefore U(v + a) = {i, j} ⇒ (J - P')*j = V*a + (W - 1)*k → contradicts shortSingle!
  have onlyVaIJ : ∀ z, S.Atom z → S.Uses (v + a) z → z = i ∨ z = j := fun z hz uz => by
    rcases C.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact absurd uz nvaA
    · exact absurd uz nvaX
    · exact .inr rfl
    · exact absurd uz nvaK
  have uvaI : S.Uses (v + a) i := by
    by_cases h : S.Uses (v + a) i; exact h
    exfalso; exact hvaMixed j (fun z hz uz => by
      rcases onlyVaIJ z hz uz with h1 | h1; exact absurd (h1 ▸ uz) h; exact h1)
  have uvaJ : S.Uses (v + a) j := by
    by_cases h : S.Uses (v + a) j; exact h
    exfalso; exact hvaMixed i (fun z hz uz => by
      rcases onlyVaIJ z hz uz with h1 | h1; exact h1; exact absurd (h1 ▸ uz) h)
  obtain ⟨L', P', hL'1, hP'1, hvaEq⟩ :=
    S.mixedWordOfNotTwo125 (hv.1.2 a C.fr.ha.1 C.fr.ha.2.1) C.fr.hi C.fr.hj ij G.ci onlyVaIJ uvaI uvaJ hCiNotIJ
  have hL'le : L' ≤ G.N := by
    by_cases hgt : G.N + 1 ≤ L'
    · exfalso
      exact nvaA (S.critSubUses124 C.fr.hi (v := v + a)
        (by have := G.hNβi; omega : ((G.βi + 1 : Nat) : Int) ≤ L')
        (S.scaleMem C.fr.hj.1 (n := P') (by omega)) hvaEq uCiA)
    · omega
  have hRel : a + (J - P') * j = (L' + 1) * i := by
    rw [multValue j βj, hβjEqJ] at evEq
    have h1 : (v + i) + a = (v + a) + i := by omega
    rw [evEq, hvaEq] at h1
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega
  have hP'ltJ : P' < J := by
    by_cases hge : J ≤ P'
    · exfalso
      have haEq : a = i + (L' * i + (P' - J) * j) := by
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hRel ⊢; omega
      have hpos : 0 < L' * i + (P' - J) * j := by
        have p1 := Int.mul_le_mul_of_nonneg_right hL'1 (by have := C.fr.hi.2.1; omega : (0 : Int) ≤ i)
        have p2 := Int.mul_nonneg (by omega : (0 : Int) ≤ P' - J) (by have := C.fr.hj.2.1; omega : (0 : Int) ≤ j)
        have := C.fr.hi.2.1; omega
      exact S.atomNoSum124 C.fr.ha C.fr.hi.1
        (S.add (S.scaleMem C.fr.hi.1 (n := L') (by omega)) (S.scaleMem C.fr.hj.1 (n := P' - J) (by omega)))
        C.fr.hi.2.1 hpos haEq
    · omega
  have hL'eqN : L' = G.N := by
    by_cases hlt : L' < G.N
    · exfalso
      have hSgl : S.Single ((L' + 1) * i) i := by
        have lt : (L' + 1).toNat < G.βi + 1 := by have := G.hNβi; omega
        have eq : mult i (L' + 1).toNat = (L' + 1) * i := by
          rw [multValue, show ((L' + 1).toNat : Int) = L' + 1 by omega]
        rw [← eq]; exact S.shortSingle G.ci lt
      have uA : S.Uses ((L' + 1) * i) a :=
        S.usesOfAdd124 (S.scaleMem C.fr.hj.1 (n := J - P') (by omega)) (by omega)
      exact ai (hSgl a C.fr.ha uA)
    · omega
  have hJPeq : (J - P') * j = G.V * a + (G.D + G.h - 1) * k := by
    rw [hL'eqN, G.hNi] at hRel; simp only [Int.add_mul, Int.one_mul] at hRel; omega
  have hSglJ : S.Single ((J - P') * j) j := by
    have lt : (J - P').toNat < βj + 1 := by omega
    have eq : mult j (J - P').toNat = (J - P') * j := by
      rw [multValue, show ((J - P').toNat : Int) = J - P' by omega]
    rw [← eq]; exact S.shortSingle cj lt
  have uA : S.Uses ((J - P') * j) a :=
    S.usesOfScale124 C.fr.ha hV1 (S.scaleMem C.fr.hk.1 (n := G.D + G.h - 1) (by omega)) hJPeq
  exact aj (hSglJ a C.fr.ha uA)

/-- Part 2 of `formAH2NoK_125` (steps 4–6: extract third colour `{v, w}` in column `j`, prove `d = 2` and `nWentry`). -/
private theorem formAH2NoK_part2_125 {l g : List Int} {p q a x i j k t u d I J : Int} {m βj : Nat}
    (G : FormARed125 S l g p q a x i j k m)
    (nKk : ¬ S.FullAt k)
    (ht : S.P t) (htu : t + u = S.F) (hDiffTP : t ≠ p ∧ t ≠ S.F - p)
    (hd2 : 2 ≤ d) (hI1 : 1 ≤ I) (_hJ1 : 1 ≤ J)
    (htaEq' : t + a = (G.M + 1) * j + d * x)
    (htkEq' : t + k = (2 * G.M + 1) * j + (d - 1) * x)
    (huxEq : u + x = I * i + J * j)
    (onlyUx : ∀ z, S.Atom z → S.Uses (u + x) z → z = i ∨ z = j)
    (noTUinJ : ∀ r' h', S.Entry r' h' j → r' = t ∨ r' = u → False)
    (cj : S.Critical j (βj + 1)) (hβjEqJ : (βj : Int) = J)
    (hCiNotIJ : ¬ ∀ z, S.Atom z → S.Uses (mult i (G.βi + 1)) z → z = i ∨ z = j) : False := by
  have C := G.C
  have hM1 := G.hM1
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have ⟨ma, mx, mi, mj, mgk⟩ := C.memG
  -- 4. Take third colour v + h = D_j; show h = i
  have hKjFull : S.FullAt j := by
    by_cases h : S.FullAt j; exact h
    exfalso
    obtain ⟨r2, hr2, nr2p, nr2q, _, _⟩ := S.thirdColour124 (r1 := p) (r2 := p) C.t
    obtain ⟨r3, hr3, nr3p, nr3q, nr32, nr32'⟩ := S.thirdColour124 (r1 := p) (r2 := r2) C.t
    have hsum := S.sumExclusiveThree124 (g := g) (r1 := p) (r2 := r2) (r3 := r3)
      ⟨nr2p, nr2q⟩ ⟨nr3p, nr3q⟩ ⟨nr32, nr32'⟩
    have ho1 := S.exclusiveOwned124 C.t C.nc C.hp
    have ho2 := S.exclusiveOwned124 C.t C.nc hr2
    have ho3 := S.exclusiveOwned124 C.t C.nc hr3
    have hle := S.fullAtBoundThreeEmpty124 C.t.nd C.t.len mi mgk mj ik ij (Ne.symm jk)
      G.nKi nKk h
    omega
  obtain ⟨v, b', ev⟩ := hKjFull
  have hb'i : b' = i := by
    have hpos : 0 < I * i := by
      have := Int.mul_le_mul_of_nonneg_right hI1 (by have := C.fr.hi.2.1; omega : (0 : Int) ≤ i)
      have := C.fr.hi.2.1; omega
    have uvb := S.mixedEntry125 C.fr.hj (v := u + x) cj (by omega : (βj : Int) ≤ J)
      (S.scaleMem C.fr.hi.1 (n := I) (by omega)) hpos (by rw [huxEq]; omega) ev
    rcases onlyUx b' ev.2.1 uvb with h1 | h1
    · exact h1
    · exfalso; subst b'; exact S.noLoop ev.1.1 j (S.atSingle ev.1.1 C.fr.hj ev.2.2)
  subst b'
  obtain ⟨hv, _, n', cj', evEq⟩ := (S.entryIff C.fr.hj).mp ev
  have hn' : n' = βj := Nat.succ.inj (S.criticalUnique cj' cj)
  subst n'
  let w := S.F - v
  have hw : S.P w := S.reflect C.t.asym hv
  have hDiffVP : v ≠ p ∧ v ≠ S.F - p := by
    constructor <;> intro hEq
    · rw [hEq] at ev; exact xj (C.onlyCol j C.fr.hj (.inl ⟨i, ev⟩)).symm
    · have : v = q := by have := C.pq; omega
      rw [this] at ev; exact xj (C.onlyCol j C.fr.hj (.inr ⟨i, ev⟩)).symm
  have hDiffVT : v ≠ t ∧ v ≠ S.F - t :=
    ⟨fun h => noTUinJ v i ev (.inl h), fun h => noTUinJ v i ev (.inr (by omega))⟩
  -- w = t + (I + 1)*i - x ⇒ w + a, w + k equations
  have hwEq : w = t + (I + 1) * i - x := by
    rw [multValue j βj, hβjEqJ] at evEq
    simp only [w, Int.add_mul, Int.one_mul] at huxEq htu ⊢; omega
  have hwa : w + a = (G.M + 1) * j + (d - 1) * x + (I + 1) * i := by
    rw [hwEq]; simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at htaEq' ⊢; omega
  have hwk : w + k = (2 * G.M + 1) * j + (d - 2) * x + (I + 1) * i := by
    rw [hwEq]; simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at htkEq' ⊢; omega
  -- w + a always has support ≥ 3 ({j, x, i})
  have uwaJ : S.Uses (w + a) j :=
    S.usesOfScale124 C.fr.hj (c := G.M + 1) (by omega)
      (S.add (S.scaleMem C.fr.hx.1 (n := d - 1) (by omega)) (S.scaleMem C.fr.hi.1 (n := I + 1) (by omega))) (by omega)
  have uwaX : S.Uses (w + a) x :=
    S.usesOfScale124 C.fr.hx (c := d - 1) (by omega)
      (S.add (S.scaleMem C.fr.hj.1 (n := G.M + 1) (by omega)) (S.scaleMem C.fr.hi.1 (n := I + 1) (by omega))) (by omega)
  have uwaI : S.Uses (w + a) i :=
    S.usesOfScale124 C.fr.hi (c := I + 1) (by omega)
      (S.add (S.scaleMem C.fr.hj.1 (n := G.M + 1) (by omega)) (S.scaleMem C.fr.hx.1 (n := d - 1) (by omega))) (by omega)
  have occWa : 3 ≤ S.occ g (w + a) := S.occGeThree124 C.t.nd mj mx mi (Ne.symm xj) (Ne.symm ij) xi uwaJ uwaX uwaI
  have hDiffWP : w ≠ p ∧ w ≠ S.F - p := ⟨fun h => hDiffVP.2 (by omega), fun h => hDiffVP.1 (by omega)⟩
  -- 5. d = 2 (else d ≥ 3 gives w + k support ≥ 3 too!)
  have _hdEq2 : d = 2 := by
    by_cases h3 : 3 ≤ d
    · exfalso
      have uwkJ : S.Uses (w + k) j :=
        S.usesOfScale124 C.fr.hj (c := 2 * G.M + 1) (by omega)
          (S.add (S.scaleMem C.fr.hx.1 (n := d - 2) (by omega)) (S.scaleMem C.fr.hi.1 (n := I + 1) (by omega))) (by omega)
      have uwkX : S.Uses (w + k) x :=
        S.usesOfScale124 C.fr.hx (c := d - 2) (by omega)
          (S.add (S.scaleMem C.fr.hj.1 (n := 2 * G.M + 1) (by omega)) (S.scaleMem C.fr.hi.1 (n := I + 1) (by omega))) (by omega)
      have uwkI : S.Uses (w + k) i :=
        S.usesOfScale124 C.fr.hi (c := I + 1) (by omega)
          (S.add (S.scaleMem C.fr.hj.1 (n := 2 * G.M + 1) (by omega)) (S.scaleMem C.fr.hx.1 (n := d - 2) (by omega))) (by omega)
      have occWk : 3 ≤ S.occ g (w + k) := S.occGeThree124 C.t.nd mj mx mi (Ne.symm xj) (Ne.symm ij) xi uwkJ uwkX uwkI
      have h2 := S.exGeTwoOfTwoThree124 C.t C.nc hw ma mgk ak occWa occWk
      exact S.noTwoExclusiveWhenTwoEmpty125 C.t C.nc C.hp hw hDiffWP mi mgk ik G.nKi nKk h2
    · omega
  -- 6. w cannot appear in any column
  have exTa : S.exclusive113 t a := by
    have hoT := S.exclusiveOwned124 C.t C.nc ht
    obtain ⟨y0, my0, exT⟩ := (numPos C.t.nd).mp hoT
    have hy0 := (C.t.atoms y0).mp my0
    obtain ⟨u0, b0, _, e0⟩ := exT.2.1
    have hy0a : y0 = a := by
      rcases C.fr.gen y0 hy0 with rfl | rfl | rfl | rfl | rfl
      · exact absurd ⟨u0, b0, e0⟩ G.nKi
      · rfl
      · exfalso; rcases S.exclusiveDisjoint124 C.exX exT with h1 | h1; exact hDiffTP.1 h1; exact hDiffTP.2 h1
      · exfalso; rcases exT.2.2 v i ev with h1 | h1; exact hDiffVT.1 h1; exact hDiffVT.2 h1
      · exact absurd ⟨u0, b0, e0⟩ nKk
    rwa [← hy0a]
  have nWentry : ∀ h' y', S.Entry w h' y' → False := by
    intro h' y' ew
    have hy' : S.Atom y' := by
      obtain ⟨z, hz, uz⟩ := S.anyUse (hw.1.2 h' ew.2.1.1 ew.2.1.2.1) (by
        have := S.pfPositive hw.1; have := ew.2.1.2.1; omega)
      exact (ew.2.2 z hz uz) ▸ hz
    have hy'j : y' = j := by
      rcases C.fr.gen y' hy' with h | h | h | h | h
      · exfalso; subst y'; exact G.nKi ⟨w, h', ew⟩
      · exfalso; subst y'
        rcases exTa.2.2 w h' ew with h1 | h1
        · exact hDiffVT.2 (by omega)
        · exact hDiffVT.1 (by omega)
      · exfalso; subst y'; rcases C.exX.2.2 w h' ew with h1 | h1; exact hDiffWP.1 h1; exact hDiffWP.2 h1
      · exact h
      · exfalso; subst y'; exact nKk ⟨w, h', ew⟩
    subst y'
    by_cases hvw : v = w
    · have uvaX : S.Uses (v + a) x := hvw ▸ uwaX
      have uvaJ : S.Uses (v + a) j := hvw ▸ uwaJ
      have uvkJ : S.Uses (v + k) j :=
        S.usesOfScale124 C.fr.hj hM1 uvaX (by have := G.hxk; omega)
      have nwjJ : ¬ S.Uses (w + j) j := S.noLoop hw.1 j
      have nwjI : ¬ S.Uses (w + j) i := fun u' =>
        S.noBothUsesPair125 (r := v) (s := w) (by omega) (S.atSingle hv.1 C.fr.hi ev.2.2) u'
      have nwjA : ¬ S.Uses (w + j) a := fun u' =>
        S.noBothUsesPair125 (r := v) (s := w) (by omega) uvaJ u'
      have nwjK : ¬ S.Uses (w + j) k := fun u' =>
        S.noBothUsesPair125 (r := v) (s := w) (by omega) uvkJ u'
      have sglWj : S.Single (w + j) x := fun z hz uz => by
        rcases C.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
        · exact absurd uz nwjI
        · exact absurd uz nwjA
        · rfl
        · exact absurd uz nwjJ
        · exact absurd uz nwjK
      rcases C.exX.2.2 w j ⟨hw, C.fr.hj, sglWj⟩ with h1 | h1
      · exact hDiffWP.1 h1
      · exact hDiffWP.2 h1
    · have onlyColV : ∀ z, S.Atom z → (∃ h1, S.Entry v h1 z) ∨ (∃ h1, S.Entry w h1 z) → z = j := by
        intro z hz h
        rcases C.fr.gen z hz with h0 | h0 | h0 | h0 | h0
        · exfalso; subst z; rcases h with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> exact G.nKi ⟨_, h1, e1⟩
        · exfalso; subst z
          rcases h with ⟨h1, e1⟩ | ⟨h1, e1⟩
          · rcases exTa.2.2 v h1 e1 with h2 | h2; exact hDiffVT.1 h2; exact hDiffVT.2 h2
          · rcases exTa.2.2 w h1 e1 with h2 | h2; exact hDiffVT.2 (by omega); exact hDiffVT.1 (by omega)
        · exfalso; subst z
          rcases h with ⟨h1, e1⟩ | ⟨h1, e1⟩
          · rcases C.exX.2.2 v h1 e1 with h2 | h2; exact hDiffVP.1 h2; exact hDiffVP.2 h2
          · rcases C.exX.2.2 w h1 e1 with h2 | h2; exact hDiffWP.1 h2; exact hDiffWP.2 h2
        · exact h0
        · exfalso; subst z; rcases h with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> exact nKk ⟨_, h1, e1⟩
      by_cases hlv : v + v < S.F
      · have hseen : S.seen g v = 1 := by
          have eq : S.seen g v = num g (fun z => z = j) := by
            unfold seen num; apply totEq; intro z mz; congr 1; apply propext
            have hz := (C.t.atoms z).mp mz
            constructor
            · rintro ⟨_, h⟩; exact onlyColV z hz h
            · rintro rfl; exact ⟨hlv, .inl ⟨i, ev⟩⟩
          rw [eq, numExact (d := [j]) C.t.nd (by intro z; simp; intro h; subst h; exact mj) (by simp)]
          simp
        exact S.noPaired124 C.t C.nc ((C.t.complete.2 v).mpr hv) hlv hseen ev ew
      · have hlw : S.Low w := by unfold Low; omega
        have hseen : S.seen g w = 1 := by
          have eq : S.seen g w = num g (fun z => z = j) := by
            unfold seen num; apply totEq; intro z mz; congr 1; apply propext
            have hz := (C.t.atoms z).mp mz
            constructor
            · rintro ⟨_, h⟩
              rw [show S.F - w = v by omega] at h
              exact onlyColV z hz h.symm
            · rintro rfl; exact ⟨hlw, .inl ⟨h', ew⟩⟩
          rw [eq, numExact (d := [j]) C.t.nd (by intro z; simp; intro h; subst h; exact mj) (by simp)]
          simp
        have ev' : S.Entry (S.F - w) i j := by rw [show S.F - w = v by omega]; exact ev
        exact S.noPaired124 C.t C.nc ((C.t.complete.2 w).mpr hw) hlw hseen ew ev'
  exact formAH2NoK_part3_125 (J := J) G nKk hv hw (by simp only [w]; omega)
    hDiffVP hDiffWP ev cj hβjEqJ evEq uwaX occWa nWentry hCiNotIJ

/-- Helper for `formAH2NoK_125`: forces `n = 0`. -/
private theorem formAH2NoK_n0_125 {l g : List Int} {p q a x i j k t u e d n : Int} {m : Nat}
    (G : FormARed125 S l g p q a x i j k m)
    (hh2 : 2 ≤ G.h) (nKk : ¬ S.FullAt k)
    (ht : S.P t) (htu : u = S.F - t) (hDiffTP : t ≠ p ∧ t ≠ S.F - p)
    (he01 : e = 0 ∨ e = 1) (hdDef : d = G.h - e) (hd1' : 1 ≤ d) (hn0' : 0 ≤ n)
    (htaEq' : t + a = (G.M + 1) * j + d * x + n * i)
    (htkEq' : t + k = (2 * G.M + 1) * j + (d - 1) * x + n * i)
    (hukEq' : u + k = a + (G.S' - 2 + e) * x + (G.B + 1 - e) * i + (G.M - 1) * j) : n = 0 := by
  have C := G.C
  have ⟨hB1, hM1, hS2⟩ := (⟨G.hB1, G.hM1, G.hS2⟩ : 1 ≤ G.B ∧ 1 ≤ G.M ∧ 2 ≤ G.S')
  have ⟨⟨ax, ai, _, ak⟩, ⟨xi, xj, _⟩, ⟨ij, ik⟩, _⟩ := C.neAtoms
  have ⟨ma, mx, mi, mj, mgk⟩ := C.memG
  by_cases hnpos : 1 ≤ n
  · exfalso
    have utaJ : S.Uses (t + a) j :=
      S.usesOfScale124 C.fr.hj (c := G.M + 1) (by omega)
        (S.add (S.scaleMem C.fr.hx.1 (n := d) (by omega)) (S.scaleMem C.fr.hi.1 hn0')) (by omega)
    have utaX : S.Uses (t + a) x :=
      S.usesOfScale124 C.fr.hx hd1'
        (S.add (S.scaleMem C.fr.hj.1 (n := G.M + 1) (by omega)) (S.scaleMem C.fr.hi.1 hn0')) (by omega)
    have utaI : S.Uses (t + a) i :=
      S.usesOfScale124 C.fr.hi hnpos
        (S.add (S.scaleMem C.fr.hj.1 (n := G.M + 1) (by omega)) (S.scaleMem C.fr.hx.1 (n := d) (by omega))) (by omega)
    have occTa : 3 ≤ S.occ g (t + a) := S.occGeThree124 C.t.nd mj mx mi (Ne.symm xj) (Ne.symm ij) xi utaJ utaX utaI
    by_cases hd2 : 2 ≤ d
    · have utkJ : S.Uses (t + k) j :=
        S.usesOfScale124 C.fr.hj (c := 2 * G.M + 1) (by omega)
          (S.add (S.scaleMem C.fr.hx.1 (n := d - 1) (by omega)) (S.scaleMem C.fr.hi.1 hn0')) (by omega)
      have utkX : S.Uses (t + k) x :=
        S.usesOfScale124 C.fr.hx (c := d - 1) (by omega)
          (S.add (S.scaleMem C.fr.hj.1 (n := 2 * G.M + 1) (by omega)) (S.scaleMem C.fr.hi.1 hn0')) (by omega)
      have utkI : S.Uses (t + k) i :=
        S.usesOfScale124 C.fr.hi hnpos
          (S.add (S.scaleMem C.fr.hj.1 (n := 2 * G.M + 1) (by omega)) (S.scaleMem C.fr.hx.1 (n := d - 1) (by omega))) (by omega)
      have occTk : 3 ≤ S.occ g (t + k) := S.occGeThree124 C.t.nd mj mx mi (Ne.symm xj) (Ne.symm ij) xi utkJ utkX utkI
      have h2 := S.exGeTwoOfTwoThree124 C.t C.nc ht ma mgk ak occTa occTk
      exact S.noTwoExclusiveWhenTwoEmpty125 C.t C.nc C.hp ht hDiffTP mi mgk ik G.nKi nKk h2
    · have he1 : e = 1 := by omega
      have huk1 : u + k = a + (G.S' - 1) * x + G.B * i + (G.M - 1) * j := by
        rw [hukEq', he1, show G.S' - 2 + 1 = G.S' - 1 by omega, show G.B + 1 - 1 = G.B by omega]
      have uukA : S.Uses (u + k) a :=
        S.usesOfAdd124 (S.add (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 1) (by omega))
          (S.scaleMem C.fr.hi.1 (n := G.B) (by omega)))
          (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by omega)
      have uukX : S.Uses (u + k) x :=
        S.usesOfScale124 C.fr.hx (c := G.S' - 1) (by omega)
          (S.add (S.add C.fr.ha.1 (S.scaleMem C.fr.hi.1 (n := G.B) (by omega)))
            (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by omega)
      have uukI : S.Uses (u + k) i :=
        S.usesOfScale124 C.fr.hi hB1
          (S.add (S.add C.fr.ha.1 (S.scaleMem C.fr.hx.1 (n := G.S' - 1) (by omega)))
            (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by omega)
      have occUk : 3 ≤ S.occ g (u + k) := S.occGeThree124 C.t.nd ma mx mi ax ai xi uukA uukX uukI
      have h2 := S.exGeTwoOfTwoThreeSameColour125 C.t C.nc ht (.inr htu) ma mgk ak occTa occUk
      exact S.noTwoExclusiveWhenTwoEmpty125 C.t C.nc C.hp ht hDiffTP mi mgk ik G.nKi nKk h2
  · omega

/-- **E120-A2 §2**: `h ≥ 2` and `¬ S.FullAt k` is impossible. -/
private theorem formAH2NoK_125 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (G : FormARed125 S l g p q a x i j k m) (hh2 : 2 ≤ G.h) (nKk : ¬ S.FullAt k) : False := by
  have C := G.C
  have ⟨hA1, hB1, hBN, hD1, hM1, hN1, hV1, hR1, hS2, hh0⟩ :=
    (⟨G.hA1, G.hB1, G.hBN, G.hD1, G.hM1, G.hN1, G.hV1, G.hR1, G.hS2, G.hh0⟩ :
      1 ≤ G.A ∧ 1 ≤ G.B ∧ G.B ≤ G.N ∧ 1 ≤ G.D ∧ 1 ≤ G.M ∧ 1 ≤ G.N ∧
      1 ≤ G.V ∧ 1 ≤ G.R ∧ 2 ≤ G.S' ∧ 0 ≤ G.h)
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have ⟨ma, mx, mi, mj, mgk⟩ := C.memG
  obtain ⟨hCkNotKJ, hKaEq⟩ := formA2KaEq_125 G hh2
  -- 1. Column a must be non-empty (else 3 empty columns)
  have hKaFull : S.FullAt a := by
    by_cases h : S.FullAt a; exact h
    exfalso
    obtain ⟨r2, hr2, nr2p, nr2q, _, _⟩ := S.thirdColour124 (r1 := p) (r2 := p) C.t
    obtain ⟨r3, hr3, nr3p, nr3q, nr32, nr32'⟩ := S.thirdColour124 (r1 := p) (r2 := r2) C.t
    have hsum := S.sumExclusiveThree124 (g := g) (r1 := p) (r2 := r2) (r3 := r3)
      ⟨nr2p, nr2q⟩ ⟨nr3p, nr3q⟩ ⟨nr32, nr32'⟩
    have ho1 := S.exclusiveOwned124 C.t C.nc C.hp
    have ho2 := S.exclusiveOwned124 C.t C.nc hr2
    have ho3 := S.exclusiveOwned124 C.t C.nc hr3
    have hle := S.fullAtBoundThreeEmpty124 C.t.nd C.t.len mi mgk ma ik (Ne.symm ai) (Ne.symm ak)
      G.nKi nKk h
    omega
  obtain ⟨t, b, eta⟩ := hKaFull
  have ht := eta.1
  let u := S.F - t
  have hu : S.P u := S.reflect C.t.asym ht
  have hDiffTP : t ≠ p ∧ t ≠ S.F - p := by
    constructor <;> intro hEq
    · rw [hEq] at eta; exact ax (C.onlyCol a C.fr.ha (.inl ⟨b, eta⟩))
    · have : t = q := by have := C.pq; omega
      rw [this] at eta; exact ax (C.onlyCol a C.fr.ha (.inr ⟨b, eta⟩))
  obtain ⟨_, _, hd1, hn0, htaEq, htkEq, hujEq, hukEq⟩ := hKaEq t b eta
  let e : Int := if b = x then 1 else 0
  let d : Int := G.h - e
  let n : Int := G.N - G.B - 1 + e
  have hd1' : 1 ≤ d := hd1
  have hn0' : 0 ≤ n := hn0
  have htaEq' : t + a = (G.M + 1) * j + d * x + n * i := htaEq
  have htkEq' : t + k = (2 * G.M + 1) * j + (d - 1) * x + n * i := htkEq
  have hujEq' : u + j = (G.S' - 1 + e) * x + (G.B + 1 - e) * i := hujEq
  have hukEq' : u + k = a + (G.S' - 2 + e) * x + (G.B + 1 - e) * i + (G.M - 1) * j := hukEq
  have he01 : e = 0 ∨ e = 1 := by simp only [e]; split <;> simp
  -- 2. Force n = 0 and d ≥ 2
  have hnZero : n = 0 :=
    formAH2NoK_n0_125 G hh2 nKk ht rfl hDiffTP he01 rfl hd1' hn0' htaEq' htkEq' hukEq'
  rw [hnZero, Int.zero_mul, Int.add_zero] at htaEq' htkEq'
  -- Helper: {t, u} cannot also appear in column j (leaves 0 columns for 3rd colour)
  have noTUinJ : ∀ r' h', S.Entry r' h' j → r' = t ∨ r' = u → False := by
    intro r' h' ej hr'
    obtain ⟨r3, hr3, nr3p, nr3q, nr3t, nr3u⟩ := S.thirdColour124 (r1 := p) (r2 := t) C.t
    have ho3 := S.exclusiveOwned124 C.t C.nc hr3
    obtain ⟨y, my, ex3⟩ := (numPos C.t.nd).mp ho3
    have hy := (C.t.atoms y).mp my
    obtain ⟨u3, b3, _, e3⟩ := ex3.2.1
    have nyx : y ≠ x := fun hEq => by
      subst y; rcases S.exclusiveDisjoint124 C.exX ex3 with h1 | h1; exact nr3p h1; exact nr3q h1
    have nyi : y ≠ i := fun hEq => by subst y; exact G.nKi ⟨u3, b3, e3⟩
    have nyk : y ≠ k := fun hEq => by subst y; exact nKk ⟨u3, b3, e3⟩
    have nya : y ≠ a := fun hEq => by
      subst y; rcases ex3.2.2 t b eta with h1 | h1; exact nr3t h1.symm; exact nr3u (by omega)
    have nyj : y ≠ j := fun hEq => by
      subst y; rcases ex3.2.2 r' h' ej with h1 | h1
      · rcases hr' with rfl | rfl; exact nr3t h1.symm; exact nr3u (by omega)
      · rcases hr' with rfl | rfl; exact nr3u (by omega); exact nr3t (by omega)
    rcases C.fr.gen y hy with rfl | rfl | rfl | rfl | rfl
    · exact nyi rfl
    · exact nya rfl
    · exact nyx rfl
    · exact nyj rfl
    · exact nyk rfl
  -- C_j has β_j ≥ 1 + h*M
  obtain ⟨βj, _, cj⟩ := S.critExistsNat124 C.fr.hj C.fr.hk (Ne.symm jk)
  have hCjLe : 1 + G.h * G.M ≤ (βj : Int) := by
    by_cases hgt : ((βj + 1 : Nat) : Int) ≤ 1 + G.h * G.M
    · exfalso
      have onlyJ : ∀ y, S.Atom y → S.Uses (mult j (βj + 1)) y → y = j ∨ y = k := fun y hy uy =>
        G.upiOnly y hy (S.critSubUses124 C.fr.hj hgt (S.scaleMem C.fr.hk.1 (n := G.D) (by omega)) G.hpi uy)
      have eq := S.critTwo124 C.fr.hj C.fr.hk jk cj G.ck onlyJ
      exact hCkNotKJ (fun y hy uy => (onlyJ y hy (eq ▸ uy)).symm)
    · omega
  have hd2 : 2 ≤ d := by
    by_cases h1 : d = 1
    · exfalso
      have htkJ : t + k = (2 * G.M + 1) * j := by rw [htkEq', h1]; simp
      have hle : 2 * G.M + 1 ≤ (βj : Int) := by
        have := Int.mul_le_mul_of_nonneg_right hh2 (by omega : (0 : Int) ≤ G.M); omega
      have sglTk : S.Single (t + k) j := by
        have lt : (2 * G.M + 1).toNat < βj + 1 := by omega
        have eq : mult j (2 * G.M + 1).toNat = t + k := by
          rw [multValue, show ((2 * G.M + 1).toNat : Int) = 2 * G.M + 1 by omega, htkJ]
        rw [← eq]; exact S.shortSingle cj lt
      exact noTUinJ t k ⟨ht, C.fr.hk, sglTk⟩ (.inl rfl)
    · omega
  -- 3. u + x = I*i + J*j with I, J ≥ 1
  have nuxA : ¬ S.Uses (u + x) a := fun ua =>
    S.noBothUsesPair125 (r := t) (s := u) (by omega)
      (S.usesOfScale124 C.fr.hx hd1' (S.scaleMem C.fr.hj.1 (n := G.M + 1) (by omega)) (by omega)) ua
  have nuxK : ¬ S.Uses (u + x) k := fun uk =>
    S.noBothUsesPair125 (r := t) (s := u) (by omega)
      (S.usesOfScale124 C.fr.hx (c := d - 1) (by omega)
        (S.scaleMem C.fr.hj.1 (n := 2 * G.M + 1) (by omega)) (by omega)) uk
  have nuxX : ¬ S.Uses (u + x) x := S.noLoop hu.1 x
  have onlyUx : ∀ z, S.Atom z → S.Uses (u + x) z → z = i ∨ z = j := by
    intro z hz uz
    rcases C.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact absurd uz nuxA
    · exact absurd uz nuxX
    · exact .inr rfl
    · exact absurd uz nuxK
  have uuxI : S.Uses (u + x) i := by
    by_cases h : S.Uses (u + x) i; exact h
    exfalso
    have sgl : S.Single (u + x) j := fun z hz uz => by
      rcases onlyUx z hz uz with h1 | h1; exact absurd (h1 ▸ uz) h; exact h1
    exact noTUinJ u x ⟨hu, C.fr.hx, sgl⟩ (.inr rfl)
  have uuxJ : S.Uses (u + x) j := by
    by_cases h : S.Uses (u + x) j; exact h
    exfalso
    have sgl : S.Single (u + x) i := fun z hz uz => by
      rcases onlyUx z hz uz with h1 | h1; exact h1; exact absurd (h1 ▸ uz) h
    exact G.nKi ⟨u, x, hu, C.fr.hx, sgl⟩
  have hCiEq : mult i (G.βi + 1) = (G.V + 1) * a + (G.D + G.h - 1) * k := by
    rw [multValue i (G.βi + 1), Int.natCast_add, Int.natCast_one, ← G.hNβi]; exact G.hNi
  have uCiA : S.Uses (mult i (G.βi + 1)) a :=
    S.usesOfScale124 C.fr.ha (c := G.V + 1) (by omega)
      (S.scaleMem C.fr.hk.1 (n := G.D + G.h - 1) (by omega)) hCiEq
  have hCiNotIJ : ¬ ∀ z, S.Atom z → S.Uses (mult i (G.βi + 1)) z → z = i ∨ z = j := fun onlyIJ => by
    rcases onlyIJ a C.fr.ha uCiA with h1 | h1
    · exact ai h1
    · exact aj h1
  obtain ⟨I, J, hI1, hJ1, huxEq⟩ :=
    S.mixedWordOfNotTwo125 (hu.1.2 x C.fr.hx.1 C.fr.hx.2.1) C.fr.hi C.fr.hj ij G.ci onlyUx uuxI uuxJ hCiNotIJ
  have hIleN : I ≤ G.N := by
    by_cases hgt : G.N + 1 ≤ I
    · exfalso
      exact nuxA (S.critSubUses124 C.fr.hi (v := u + x)
        (by have := G.hNβi; omega : ((G.βi + 1 : Nat) : Int) ≤ I)
        (S.scaleMem C.fr.hj.1 (n := J) (by omega)) huxEq uCiA)
    · omega
  -- (J + 1)*j = (S' + e)*x + (N - I)*i ⇒ β_j = J
  have hJ1Eq : (J + 1) * j = (G.S' + e) * x + (G.N - I) * i := by
    have h1 : (u + j) + x = (u + x) + j := by omega
    have hBN' : G.B + 1 - e = G.N := by omega
    rw [hujEq', hBN', huxEq] at h1
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega
  have hβjLeJ : (βj : Int) ≤ J := by
    have ux : S.Uses ((J + 1) * j) x :=
      S.usesOfScale124 C.fr.hx (c := G.S' + e) (by omega)
        (S.scaleMem C.fr.hi.1 (n := G.N - I) (by omega)) hJ1Eq
    have ge := S.critGeOfUses124 C.fr.hj C.fr.hx xj cj (by omega) ux
    omega
  have hβjEqJ : (βj : Int) = J := by
    by_cases hlt : (βj : Int) < J
    · exfalso
      have onlyJ : ∀ z, S.Atom z → S.Uses (mult j (βj + 1)) z → z = j ∨ z = i := fun z hz uz =>
        (onlyUx z hz (S.critSubUses124 C.fr.hj (v := u + x)
          (by omega : ((βj + 1 : Nat) : Int) ≤ J)
          (S.scaleMem C.fr.hi.1 (n := I) (by omega)) (by rw [huxEq]; omega) uz)).symm
      have eq := S.critTwo124 C.fr.hj C.fr.hi (Ne.symm ij) cj G.ci onlyJ
      exact hCiNotIJ (fun z hz uz => (onlyJ z hz (eq ▸ uz)).symm)
    · omega
  exact formAH2NoK_part2_125 G nKk ht (by simp only [u]; omega) hDiffTP hd2 hI1 hJ1
    htaEq' htkEq' huxEq onlyUx noTUinJ cj hβjEqJ hCiNotIJ

/-- Second half of `formAH2HasKTail_125` (steps 5–9, after locking `N = 2` and `v, w`). -/
private theorem formAH2HasKTail2_125 {l g : List Int} {p q a x i j k r s v w t l0 : Int} {m βj : Nat}
    (G : FormARed125 S l g p q a x i j k m)
    (hh2 : G.h = 2) (hM1' : G.M = 1) (hB1' : G.B = 1) (hN2eq : G.N = 2)
    (hβkEq : (G.βk : Int) = G.D + 2) (hβaEq : (G.βa : Int) = G.A + G.R)
    (_hr : S.P r) (_hs : S.P s) (hrs : r + s = S.F)
    (hv : S.P v) (hw : S.P w) (hvw : v + w = S.F)
    (hDiffRP : r ≠ p ∧ r ≠ S.F - p)
    (hDiffVP : v ≠ p ∧ v ≠ S.F - p) (hDiffVR : v ≠ r ∧ v ≠ S.F - r)
    (hDiffWP : w ≠ p ∧ w ≠ S.F - p) (hDiffWR : w ≠ r ∧ w ≠ S.F - r)
    (ek : S.Entry r a k) (ev : S.Entry v x j) (cj : S.Critical j (βj + 1))
    (hβjEq : (βj : Int) = l0) (evEq : v + x = mult j βj)
    (ht1 : 1 ≤ t) (htLt : t < G.S') (hl5 : 5 ≤ l0)
    (hl1Eq : (l0 + 1) * j = (G.S' - t) * x + 2 * i)
    (hsk : s + k = 3 * j + (G.N - 1) * i)
    (hwa : w + a = 2 * j + (t + 2) * x)
    (hva : v + a = (l0 - 1) * j + k)
    (h2rs : 2 ≤ num g (S.exclusive113 r)) : False := by
  have C := G.C
  have ⟨hA1, hB1, hD1, hV1, hS2⟩ :=
    (⟨G.hA1, G.hB1, G.hD1, G.hV1, G.hS2⟩ :
      1 ≤ G.A ∧ 1 ≤ G.B ∧ 1 ≤ G.D ∧ 1 ≤ G.V ∧ 2 ≤ G.S')
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have ⟨ma, mx, mi, mj, mgk⟩ := C.memG
  -- 5. w + j has support {i, k} ⇒ w + j = α*i + b*k with 1 ≤ α ≤ 2, b ≥ 3
  have nwjX : ¬ S.Uses (w + j) x := fun u' =>
    S.noBothUsesPair125 hvw (S.atSingle hv.1 C.fr.hx ev.2.2) u'
  have nwjA : ¬ S.Uses (w + j) a := fun u' =>
    S.noBothUsesPair125 hvw
      (S.usesOfScale124 C.fr.hj (c := l0 - 1) (by omega) C.fr.hk.1 (by omega)) u'
  have nwjJ : ¬ S.Uses (w + j) j := S.noLoop hw.1 j
  have onlyWj : ∀ z, S.Atom z → S.Uses (w + j) z → z = i ∨ z = k := fun z hz uz => by
    rcases C.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact absurd uz nwjA
    · exact absurd uz nwjX
    · exact absurd uz nwjJ
    · exact .inr rfl
  have noWinNonJ : ∀ z, ¬ S.Single (w + j) z := by
    intro z sgl
    have hz : S.Atom z := by
      obtain ⟨y, hy, uy⟩ := S.anyUse (hw.1.2 j C.fr.hj.1 C.fr.hj.2.1) (by
        have := S.pfPositive hw.1; have := C.fr.hj.2.1; omega)
      exact (sgl y hy uy) ▸ hy
    have ewj : S.Entry w j z := ⟨hw, C.fr.hj, sgl⟩
    rcases C.fr.gen z hz with h | h | h | h | h
    · subst z; exact G.nKi ⟨w, j, ewj⟩
    · subst z
      have hle1 : num g (S.exclusive113 r) ≤ 1 := by
        have hsub := numMono (l := g) (q := S.exclusive113 r) (r := fun z0 => z0 = k) (by
          intro z0 mz0 exr
          have hz0 := (C.t.atoms z0).mp mz0
          obtain ⟨u3, b3, _, e3⟩ := exr.2.1
          rcases C.fr.gen z0 hz0 with rfl | rfl | rfl | rfl | rfl
          · exact absurd ⟨u3, b3, e3⟩ G.nKi
          · exfalso; rcases exr.2.2 w j ewj with h1 | h1; exact hDiffWR.1 h1; exact hDiffWR.2 h1
          · exfalso; rcases S.exclusiveDisjoint124 C.exX exr with h1 | h1; exact hDiffRP.1 h1; exact hDiffRP.2 h1
          · exfalso; rcases exr.2.2 v x ev with h1 | h1; exact hDiffVR.1 h1; exact hDiffVR.2 h1
          · rfl)
        have h1 : num g (fun z0 => z0 = k) = 1 := by
          rw [numExact (d := [k]) C.t.nd (by intro z0; simp; intro h'; subst h'; exact mgk) (by simp)]; simp
        omega
      omega
    · subst z; rcases C.exX.2.2 w j ewj with h1 | h1; exact hDiffWP.1 h1; exact hDiffWP.2 h1
    · subst z; exact S.noLoop hw.1 j (S.atSingle hw.1 C.fr.hj sgl)
    · subst z
      have hle1 : num g (S.exclusive113 r) ≤ 1 := by
        have hsub := numMono (l := g) (q := S.exclusive113 r) (r := fun z0 => z0 = a) (by
          intro z0 mz0 exr
          have hz0 := (C.t.atoms z0).mp mz0
          obtain ⟨u3, b3, _, e3⟩ := exr.2.1
          rcases C.fr.gen z0 hz0 with rfl | rfl | rfl | rfl | rfl
          · exact absurd ⟨u3, b3, e3⟩ G.nKi
          · rfl
          · exfalso; rcases S.exclusiveDisjoint124 C.exX exr with h1 | h1; exact hDiffRP.1 h1; exact hDiffRP.2 h1
          · exfalso; rcases exr.2.2 v x ev with h1 | h1; exact hDiffVR.1 h1; exact hDiffVR.2 h1
          · exfalso; rcases exr.2.2 w j ewj with h1 | h1; exact hDiffWR.1 h1; exact hDiffWR.2 h1)
        have h1 : num g (fun z0 => z0 = a) = 1 := by
          rw [numExact (d := [a]) C.t.nd (by intro z0; simp; intro h'; subst h'; exact ma) (by simp)]; simp
        omega
      omega
  have uwjI : S.Uses (w + j) i := by
    by_cases h : S.Uses (w + j) i; exact h
    exfalso; exact noWinNonJ k (fun z hz uz => by
      rcases onlyWj z hz uz with h1 | h1; exact absurd (h1 ▸ uz) h; exact h1)
  have uwjK : S.Uses (w + j) k := by
    by_cases h : S.Uses (w + j) k; exact h
    exfalso; exact noWinNonJ i (fun z hz uz => by
      rcases onlyWj z hz uz with h1 | h1; exact h1; exact absurd (h1 ▸ uz) h)
  have hCiEq : mult i (G.βi + 1) = (G.V + 1) * a + (G.D + 1) * k := by
    rw [multValue i (G.βi + 1), Int.natCast_add, Int.natCast_one, ← G.hNβi, G.hNi, hh2]
    rw [show G.D + 2 - 1 = G.D + 1 by omega]
  have hCiNotIK : ¬ ∀ z, S.Atom z → S.Uses (mult i (G.βi + 1)) z → z = i ∨ z = k := by
    intro onlyIK
    have uA : S.Uses (mult i (G.βi + 1)) a :=
      S.usesOfScale124 C.fr.ha (c := G.V + 1) (by omega)
        (S.scaleMem C.fr.hk.1 (n := G.D + 1) (by omega)) hCiEq
    rcases onlyIK a C.fr.ha uA with h1 | h1 <;> omega
  obtain ⟨α, b0, hα1, hb01, hwjEq⟩ :=
    S.mixedWordOfNotTwo125 (hw.1.2 j C.fr.hj.1 C.fr.hj.2.1) C.fr.hi C.fr.hk ik G.ci onlyWj uwjI uwjK hCiNotIK
  have hαLe2 : α ≤ 2 := by
    by_cases hgt : 3 ≤ α
    · exfalso
      have uA : S.Uses (mult i (G.βi + 1)) a :=
        S.usesOfScale124 C.fr.ha (c := G.V + 1) (by omega)
          (S.scaleMem C.fr.hk.1 (n := G.D + 1) (by omega)) hCiEq
      exact nwjA (S.critSubUses124 C.fr.hi (v := w + j)
        (by have := G.hNβi; omega : ((G.βi + 1 : Nat) : Int) ≤ α)
        (S.scaleMem C.fr.hk.1 (n := b0) (by omega)) hwjEq uA)
    · omega
  -- 6. (D + b0)*k = (A - 1)*a + (2 - α)*i + (t + 1)*x ⇒ b0 ≥ 3
  have hDbk : (G.D + b0) * k = (G.A - 1) * a + (2 - α) * i + (t + 1) * x := by
    have h1 : (w + j) + a = (w + a) + j := by omega
    have h2 := G.hpi; rw [hh2, hM1'] at h2
    have h3 : p + a = (m : Int) * x := by rw [C.hA, multValue]
    have h4 := G.hpx; rw [hB1', Int.one_mul] at h4
    have h5 : (p + a) + x = (p + x) + a := by omega
    have h6 : (p + i) + a = (p + a) + i := by omega
    rw [hwjEq, hwa] at h1
    rw [h2, h3] at h6
    rw [h3, h4] at h5
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 h5 h6 ⊢; omega
  have hb03 : 3 ≤ b0 := by
    have ux : S.Uses ((G.D + b0) * k) x :=
      S.usesOfScale124 C.fr.hx (c := t + 1) (by omega)
        (S.add (S.scaleMem C.fr.ha.1 (n := G.A - 1) (by omega))
          (S.scaleMem C.fr.hi.1 (n := 2 - α) (by omega))) (by omega)
    have ge := S.critGeOfUses124 C.fr.hk C.fr.hx xk G.ck (by omega) ux
    omega
  -- 7. w + x = a + α*i + (b0 - 1)*k ⇒ v + k has support {a, i}
  have hwxEq : w + x = a + α * i + (b0 - 1) * k := by
    have h1 : (w + x) + k = (w + j) + a := by have := G.hxk; rw [hM1', Int.one_mul] at this; omega
    rw [hwjEq] at h1; rw [Int.sub_mul, Int.one_mul]; omega
  have uwxK : S.Uses (w + x) k :=
    S.usesOfScale124 C.fr.hk (c := b0 - 1) (by omega) (S.add C.fr.ha.1 (S.scaleMem C.fr.hi.1 (n := α) (by omega))) (by omega)
  have nvkJ : ¬ S.Uses (v + k) j := fun u' => S.noBothUsesPair125 hvw u' uwjK
  have nvkX : ¬ S.Uses (v + k) x := fun u' => S.noBothUsesPair125 hvw u' uwxK
  have nvkK : ¬ S.Uses (v + k) k := S.noLoop hv.1 k
  have onlyVk : ∀ z, S.Atom z → S.Uses (v + k) z → z = a ∨ z = i := fun z hz uz => by
    rcases C.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
    · exact .inr rfl
    · exact .inl rfl
    · exact absurd uz nvkX
    · exact absurd uz nvkJ
    · exact absurd uz nvkK
  have hvkNotSgl : ∀ z, ¬ S.Single (v + k) z := by
    intro z sgl
    have hz : S.Atom z := by
      obtain ⟨y, hy, uy⟩ := S.anyUse (hv.1.2 k C.fr.hk.1 C.fr.hk.2.1) (by
        have := S.pfPositive hv.1; have := C.fr.hk.2.1; omega)
      exact (sgl y hy uy) ▸ hy
    have evk : S.Entry v k z := ⟨hv, C.fr.hk, sgl⟩
    rcases C.fr.gen z hz with h | h | h | h | h
    · subst z; exact G.nKi ⟨v, k, evk⟩
    · subst z
      have hle1 : num g (S.exclusive113 r) ≤ 1 := by
        have hsub := numMono (l := g) (q := S.exclusive113 r) (r := fun z0 => z0 = k) (by
          intro z0 mz0 exr
          have hz0 := (C.t.atoms z0).mp mz0
          obtain ⟨u3, b3, _, e3⟩ := exr.2.1
          rcases C.fr.gen z0 hz0 with rfl | rfl | rfl | rfl | rfl
          · exact absurd ⟨u3, b3, e3⟩ G.nKi
          · exfalso; rcases exr.2.2 v k evk with h1 | h1; exact hDiffVR.1 h1; exact hDiffVR.2 h1
          · exfalso; rcases S.exclusiveDisjoint124 C.exX exr with h1 | h1; exact hDiffRP.1 h1; exact hDiffRP.2 h1
          · exfalso; rcases exr.2.2 v x ev with h1 | h1; exact hDiffVR.1 h1; exact hDiffVR.2 h1
          · rfl)
        have h1 : num g (fun z0 => z0 = k) = 1 := by
          rw [numExact (d := [k]) C.t.nd (by intro z0; simp; intro h'; subst h'; exact mgk) (by simp)]; simp
        omega
      omega
    · subst z; rcases C.exX.2.2 v k evk with h1 | h1; exact hDiffVP.1 h1; exact hDiffVP.2 h1
    · subst z; have := S.sameColumn C.fr.hj evk ev; exact xk (by omega)
    · subst z; exact S.noLoop hv.1 k (S.atSingle hv.1 C.fr.hk sgl)
  have uvkA : S.Uses (v + k) a := by
    by_cases h : S.Uses (v + k) a; exact h
    exfalso; exact hvkNotSgl i (fun z hz uz => by
      rcases onlyVk z hz uz with h1 | h1; exact absurd (h1 ▸ uz) h; exact h1)
  have uvkI : S.Uses (v + k) i := by
    by_cases h : S.Uses (v + k) i; exact h
    exfalso; exact hvkNotSgl a (fun z hz uz => by
      rcases onlyVk z hz uz with h1 | h1; exact h1; exact absurd (h1 ▸ uz) h)
  have hCaEq : mult a (G.βa + 1) = 2 * j + i + 2 * x := by
    rw [multValue a (G.βa + 1), Int.natCast_add, Int.natCast_one, hβaEq, G.hAa, hM1', hN2eq, hB1', hh2]
    simp
  have hCaNotAI : ¬ ∀ z, S.Atom z → S.Uses (mult a (G.βa + 1)) z → z = a ∨ z = i := by
    intro onlyAI
    have uj : S.Uses (mult a (G.βa + 1)) j :=
      S.usesOfScale124 C.fr.hj (c := 2) (by omega)
        (S.add C.fr.hi.1 (S.scaleMem C.fr.hx.1 (n := 2) (by omega))) (by omega)
    rcases onlyAI j C.fr.hj uj with h1 | h1 <;> omega
  obtain ⟨Y0, Z0, hY01, hZ01, hvkEq⟩ :=
    S.mixedWordOfNotTwo125 (hv.1.2 k C.fr.hk.1 C.fr.hk.2.1) C.fr.ha C.fr.hi ai G.ca onlyVk uvkA uvkI hCaNotAI
  have hZ0le2 : Z0 ≤ 2 := by
    by_cases hgt : 3 ≤ Z0
    · exfalso
      have uk : S.Uses (mult i (G.βi + 1)) k :=
        S.usesOfScale124 C.fr.hk (c := G.D + 1) (by omega)
          (S.scaleMem C.fr.ha.1 (n := G.V + 1) (by omega)) (by rw [hCiEq]; omega)
      exact nvkK (S.critSubUses124 C.fr.hi (v := v + k)
        (by have := G.hNβi; omega : ((G.βi + 1 : Nat) : Int) ≤ Z0)
        (S.scaleMem C.fr.ha.1 (n := Y0) (by omega)) (by rw [hvkEq]; omega) uk)
    · omega
  have hY0le : Y0 ≤ (G.βa : Int) := by
    by_cases hgt : ((G.βa + 1 : Nat) : Int) ≤ Y0
    · exfalso
      have uj : S.Uses (mult a (G.βa + 1)) j :=
        S.usesOfScale124 C.fr.hj (c := 2) (by omega)
          (S.add C.fr.hi.1 (S.scaleMem C.fr.hx.1 (n := 2) (by omega))) (by omega)
      exact nvkJ (S.critSubUses124 C.fr.ha (v := v + k) hgt
        (S.scaleMem C.fr.hi.1 (n := Z0) (by omega)) hvkEq uj)
    · omega
  -- 8. v + j = (S' - t - 1)*x + 2*i ⇒ S' - t ≥ 2, and (Y0 - 1)*a = (S' - t - 2)*x + (2 - Z0)*i ⇒ S' - t = 2!
  have hvjEq : v + j = (G.S' - t - 1) * x + 2 * i := by
    rw [multValue j βj, hβjEq] at evEq
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hl1Eq ⊢; omega
  have hSt2 : 2 ≤ G.S' - t := by
    by_cases h1 : G.S' - t = 1
    · exfalso
      have hvjI : v + j = 2 * i := by rw [hvjEq, h1]; simp
      have sgl : S.Single (v + j) i := by
        have lt : 2 < G.βi + 1 := by have := G.hNβi; omega
        have eq : mult i 2 = v + j := by rw [multValue, hvjI]; simp
        rw [← eq]; exact S.shortSingle G.ci lt
      exact G.nKi ⟨v, j, hv, C.fr.hj, sgl⟩
    · omega
  have hYaEq : (Y0 - 1) * a = (G.S' - t - 2) * x + (2 - Z0) * i := by
    have h1 : (v + k) + x = (v + j) + a := by have := G.hxk; rw [hM1', Int.one_mul] at this; omega
    rw [hvkEq, hvjEq] at h1
    simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at h1 ⊢; omega
  have hSglA : S.Single ((Y0 - 1) * a) a := by
    have lt : (Y0 - 1).toNat < G.βa + 1 := by omega
    have eq : mult a (Y0 - 1).toNat = (Y0 - 1) * a := by
      rw [multValue, show ((Y0 - 1).toNat : Int) = Y0 - 1 by omega]
    rw [← eq]; exact S.shortSingle G.ca lt
  have hStEq2 : G.S' - t = 2 := by
    by_cases h : G.S' - t = 2; exact h
    exfalso
    have ux : S.Uses ((Y0 - 1) * a) x :=
      S.usesOfScale124 C.fr.hx (c := G.S' - t - 2) (by omega)
        (S.scaleMem C.fr.hi.1 (n := 2 - Z0) (by omega)) hYaEq
    exact ax (hSglA x C.fr.hx ux).symm
  -- 9. Final single-line identity: r + a - j = (l0 - 6)*j + (α - 1)*i + (b0 + 2)*k ⇒ l0 ≤ 5 ⇒ 3*j = x + i!
  have hlLe5 : l0 ≤ 5 := by
    by_cases h6 : 6 ≤ l0
    · exfalso
      have nraJ : ¬ S.Uses (r + a) j := fun uj => jk (ek.2.2 j C.fr.hj uj)
      have hId : (l0 - 6) * j + (α - 1) * i + (b0 + 2) * k = (r + a) - j := by
        have h1 : (r + a) - j = -(s + k - k) + (v + a - a) + (w + j - j) + a - j := by omega
        rw [hsk, hN2eq, hva, hwjEq] at h1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega
      exact nraJ (S.via (S.add (S.add (S.scaleMem C.fr.hj.1 (n := l0 - 6) (by omega))
        (S.scaleMem C.fr.hi.1 (n := α - 1) (by omega)))
        (S.scaleMem C.fr.hk.1 (n := b0 + 2) (by omega))) hId)
    · omega
  have hlEq5 : l0 = 5 := by omega
  have h3j : 3 * j = x + i := by
    rw [hlEq5, hStEq2] at hl1Eq; omega
  have hSgl3 : S.Single (3 * j) j := by
    have lt : 3 < βj + 1 := by omega
    have eq : mult j 3 = 3 * j := by rw [multValue]; simp
    rw [← eq]; exact S.shortSingle cj lt
  exact xj (hSgl3 x C.fr.hx (S.usesOfAdd124 C.fr.hi.1 (by omega)))

/-- Tail of **E120-A2 §3** once `h = 2, M = 1, B = 1, N ≥ 2` and `r, s` are locked. -/
private theorem formAH2HasKTail_125 {l g : List Int} {p q a x i j k r s : Int} {m : Nat}
    (G : FormARed125 S l g p q a x i j k m)
    (hh2 : G.h = 2) (hM1' : G.M = 1) (hB1' : G.B = 1) (hN2 : 2 ≤ G.N)
    (hβkEq : (G.βk : Int) = G.D + 2) (hβaEq : (G.βa : Int) = G.A + G.R)
    (hr : S.P r) (hs : S.P s) (hrs : r + s = S.F) (_hrsNe : r ≠ s)
    (hDiffRP : r ≠ p ∧ r ≠ S.F - p)
    (ek : S.Entry r a k) (ea : S.Entry s x a)
    (_hrk : r + k = (G.S' - 1) * x + i + a)
    (hrj : r + j = G.S' * x + i)
    (hsa : s + a = 2 * j + x + (G.N - 1) * i)
    (hsk : s + k = 3 * j + (G.N - 1) * i)
    (h2rs : 2 ≤ num g (S.exclusive113 r)) : False := by
  have C := G.C
  have ⟨hD1, hS2⟩ := (⟨G.hD1, G.hS2⟩ : 1 ≤ G.D ∧ 2 ≤ G.S')
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have ⟨ma, mx, mi, mj, mgk⟩ := C.memG
  -- Helper: any 3rd colour distinct from {p,q} and {r,s} owns j (and {r,s} cannot appear in j!)
  have noRSinJ : ∀ u' h', S.Entry u' h' j → u' = r ∨ u' = s → False := by
    intro u' h' ej hu'
    obtain ⟨r3, hr3, nr3p, nr3q, nr3r, nr3s⟩ := S.thirdColour124 (r1 := p) (r2 := r) C.t
    have ho3 := S.exclusiveOwned124 C.t C.nc hr3
    obtain ⟨y, my, ex3⟩ := (numPos C.t.nd).mp ho3
    have hy := (C.t.atoms y).mp my
    obtain ⟨u3, b3, _, e3⟩ := ex3.2.1
    have nyx : y ≠ x := fun hEq => by
      subst y; rcases S.exclusiveDisjoint124 C.exX ex3 with h1 | h1; exact nr3p h1; exact nr3q h1
    have nyi : y ≠ i := fun hEq => by subst y; exact G.nKi ⟨u3, b3, e3⟩
    have nyk : y ≠ k := fun hEq => by
      subst y; rcases ex3.2.2 r a ek with h1 | h1; exact nr3r h1.symm; exact nr3s (by omega)
    have nya : y ≠ a := fun hEq => by
      subst y; rcases ex3.2.2 s x ea with h1 | h1; exact nr3s (by omega); exact nr3r (by omega)
    have nyj : y ≠ j := fun hEq => by
      subst y; rcases ex3.2.2 u' h' ej with h1 | h1
      · rcases hu' with rfl | rfl; exact nr3r h1.symm; exact nr3s (by omega)
      · rcases hu' with rfl | rfl; exact nr3s (by omega); exact nr3r (by omega)
    rcases C.fr.gen y hy with rfl | rfl | rfl | rfl | rfl
    · exact nyi rfl
    · exact nya rfl
    · exact nyx rfl
    · exact nyj rfl
    · exact nyk rfl
  -- 1. U(r + i) = {x, j} ⇒ r + i = t*x + l*j with t, l ≥ 1
  have nriA : ¬ S.Uses (r + i) a := fun u =>
    S.noBothUsesPair125 hrs u (S.usesOfScale124 C.fr.hi (c := G.N - 1) (by omega)
      (S.add (S.scaleMem C.fr.hj.1 (n := 2) (by omega)) C.fr.hx.1) (by omega))
  have nriK : ¬ S.Uses (r + i) k := fun u =>
    S.noBothUsesPair125 hrs u (S.usesOfScale124 C.fr.hi (c := G.N - 1) (by omega)
      (S.scaleMem C.fr.hj.1 (n := 3) (by omega)) (by omega))
  have nriI : ¬ S.Uses (r + i) i := S.noLoop hr.1 i
  have onlyRi : ∀ z, S.Atom z → S.Uses (r + i) z → z = x ∨ z = j := fun z hz uz => by
    rcases C.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
    · exact absurd uz nriI
    · exact absurd uz nriA
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd uz nriK
  have uriX : S.Uses (r + i) x := by
    by_cases h : S.Uses (r + i) x; exact h
    exfalso
    have sgl : S.Single (r + i) j := fun z hz uz => by
      rcases onlyRi z hz uz with h1 | h1; exact absurd (h1 ▸ uz) h; exact h1
    exact noRSinJ r i ⟨hr, C.fr.hi, sgl⟩ (.inl rfl)
  have uriJ : S.Uses (r + i) j := by
    by_cases h : S.Uses (r + i) j; exact h
    exfalso
    have sgl : S.Single (r + i) x := fun z hz uz => by
      rcases onlyRi z hz uz with h1 | h1; exact h1; exact absurd (h1 ▸ uz) h
    rcases C.exX.2.2 r i ⟨hr, C.fr.hi, sgl⟩ with h1 | h1; exact hDiffRP.1 h1; exact hDiffRP.2 h1
  obtain ⟨t, l0, ht1, hl1, hriEq⟩ :=
    S.mixedWordOfNotTwo125 (hr.1.2 i C.fr.hi.1 C.fr.hi.2.1) C.fr.hx C.fr.hj xj C.critX onlyRi uriX uriJ
      (C.critXNotTwo C.fr.hj)
  -- 2. (l0 + 1)*j = (S' - t)*x + 2*i ⇒ t < S', β_j = l0, K_j = {x}
  have hl1Eq : (l0 + 1) * j = (G.S' - t) * x + 2 * i := by
    have h1 : (r + j) + i = (r + i) + j := by omega
    rw [hrj, hriEq] at h1
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega
  have htLt : t < G.S' := by
    by_cases hge : G.S' ≤ t
    · exfalso
      have h2i : 2 * i = (t - G.S') * x + (l0 + 1) * j := by
        simp only [Int.sub_mul, Int.add_mul] at hl1Eq ⊢; omega
      have hSgl : S.Single (2 * i) i := by
        have lt : 2 < G.βi + 1 := by have := G.hNβi; omega
        have eq : mult i 2 = 2 * i := by rw [multValue]; simp
        rw [← eq]; exact S.shortSingle G.ci lt
      have uj : S.Uses (2 * i) j :=
        S.usesOfScale124 C.fr.hj (c := l0 + 1) (by omega)
          (S.scaleMem C.fr.hx.1 (n := t - G.S') (by omega)) (by omega)
      exact ij (hSgl j C.fr.hj uj).symm
    · omega
  obtain ⟨βj, _, cj⟩ := S.critExistsNat124 C.fr.hj C.fr.hx xj
  have hβjLe : (βj : Int) ≤ l0 := by
    have ux : S.Uses ((l0 + 1) * j) x :=
      S.usesOfScale124 C.fr.hx (c := G.S' - t) (by omega)
        (S.scaleMem C.fr.hi.1 (n := 2) (by omega)) hl1Eq
    have ge := S.critGeOfUses124 C.fr.hj C.fr.hx xj cj (by omega) ux
    omega
  have hβjEq : (βj : Int) = l0 := by
    by_cases hlt : (βj : Int) < l0
    · exfalso
      have onlyJ : ∀ z, S.Atom z → S.Uses (mult j (βj + 1)) z → z = j ∨ z = x := fun z hz uz =>
        (onlyRi z hz (S.critSubUses124 C.fr.hj (v := r + i)
          (by omega : ((βj + 1 : Nat) : Int) ≤ l0)
          (S.scaleMem C.fr.hx.1 (n := t) (by omega)) (by rw [hriEq]; omega) uz)).symm
      have eq := S.critTwo124 C.fr.hj C.fr.hx (Ne.symm xj) cj C.critX onlyJ
      exact C.critXNotTwo C.fr.hj (fun z hz uz => (onlyJ z hz (eq ▸ uz)).symm)
    · omega
  -- 3. Third colour owns j ⇒ K_j = {x} and l0 ≥ 5
  obtain ⟨r3, hr3, nr3p, nr3q, nr3r, nr3s⟩ := S.thirdColour124 (r1 := p) (r2 := r) C.t
  have hKjFull : S.FullAt j := by
    have ho3 := S.exclusiveOwned124 C.t C.nc hr3
    obtain ⟨y, my, ex3⟩ := (numPos C.t.nd).mp ho3
    have hy := (C.t.atoms y).mp my
    obtain ⟨u3, b3, _, e3⟩ := ex3.2.1
    have hyj : y = j := by
      rcases C.fr.gen y hy with rfl | rfl | rfl | rfl | rfl
      · exact absurd ⟨u3, b3, e3⟩ G.nKi
      · exfalso; rcases ex3.2.2 s x ea with h1 | h1; exact nr3s (by omega); exact nr3r (by omega)
      · exfalso; rcases S.exclusiveDisjoint124 C.exX ex3 with h1 | h1; exact nr3p h1; exact nr3q h1
      · rfl
      · exfalso; rcases ex3.2.2 r a ek with h1 | h1; exact nr3r h1.symm; exact nr3s (by omega)
    rw [← hyj]; exact ⟨u3, b3, e3⟩
  obtain ⟨v, b', ev⟩ := hKjFull
  have hb'x : b' = x := by
    have hpos : 0 < t * x := by
      have := Int.mul_le_mul_of_nonneg_right ht1 (by have := C.fr.hx.2.1; omega : (0 : Int) ≤ x)
      have := C.fr.hx.2.1; omega
    have uvb := S.mixedEntry125 C.fr.hj (v := r + i) cj (by omega : (βj : Int) ≤ l0)
      (S.scaleMem C.fr.hx.1 (n := t) (by omega)) hpos (by rw [hriEq]; omega) ev
    rcases onlyRi b' ev.2.1 uvb with h1 | h1
    · exact h1
    · exfalso; subst b'; exact S.noLoop ev.1.1 j (S.atSingle ev.1.1 C.fr.hj ev.2.2)
  subst b'
  obtain ⟨hv, _, n', cj', evEq⟩ := (S.entryIff C.fr.hj).mp ev
  have hn' : n' = βj := Nat.succ.inj (S.criticalUnique cj' cj)
  subst n'
  let w := S.F - v
  have hw : S.P w := S.reflect C.t.asym hv
  have hDiffVP : v ≠ p ∧ v ≠ S.F - p := by
    constructor <;> intro hEq
    · rw [hEq] at ev; exact xj (C.onlyCol j C.fr.hj (.inl ⟨x, ev⟩)).symm
    · have : v = q := by have := C.pq; omega
      rw [this] at ev; exact xj (C.onlyCol j C.fr.hj (.inr ⟨x, ev⟩)).symm
  have hDiffVR : v ≠ r ∧ v ≠ S.F - r :=
    ⟨fun h => noRSinJ v x ev (.inl h), fun h => noRSinJ v x ev (.inr (by omega))⟩
  have hDiffWP : w ≠ p ∧ w ≠ S.F - p := ⟨fun h => hDiffVP.2 (by omega), fun h => hDiffVP.1 (by omega)⟩
  have hDiffWR : w ≠ r ∧ w ≠ S.F - r := ⟨fun h => hDiffVR.2 (by omega), fun h => hDiffVR.1 (by omega)⟩
  -- l0 ≥ 5 from F + x = 4*j + D*k + (N - 1)*i
  have hl5 : 5 ≤ l0 := by
    by_cases hle4 : l0 ≤ 4
    · exfalso
      have hFx2 : S.F + x = 4 * j + (G.D * k + (G.N - 1) * i) := by
        have h1 := G.hpi; rw [hh2, hM1'] at h1
        have h2 := G.hqx; rw [hM1', Int.one_mul] at h2
        have h3 := C.pq; simp only [Int.sub_mul, Int.one_mul] at h1 ⊢; omega
      have hpos : 0 < G.D * k + (G.N - 1) * i := by
        have p1 := Int.mul_le_mul_of_nonneg_right hD1 (by have := C.fr.hk.2.1; omega : (0 : Int) ≤ k)
        have p2 := Int.mul_nonneg (by omega : (0 : Int) ≤ G.N - 1) (by have := C.fr.hi.2.1; omega : (0 : Int) ≤ i)
        have := C.fr.hk.2.1; omega
      exact mixedGap125 C.fr.hj cj (by omega : (βj : Int) ≤ 4)
        (S.add (S.scaleMem C.fr.hk.1 (n := G.D) (by omega)) (S.scaleMem C.fr.hi.1 (n := G.N - 1) (by omega)))
        hpos hFx2 ev
    · omega
  -- 4. w = s + (t + 1)*x - i ⇒ w + a, w + k, v + a ⇒ N = 2!
  have hwEq : w = s + (t + 1) * x - i := by
    rw [multValue j βj, hβjEq] at evEq
    simp only [w, Int.add_mul, Int.one_mul] at hriEq hrs ⊢; omega
  have hwa : w + a = 2 * j + (t + 2) * x + (G.N - 2) * i := by
    rw [hwEq]; simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hsa ⊢; omega
  have hwk : w + k = 3 * j + (t + 1) * x + (G.N - 2) * i := by
    rw [hwEq]; simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hsk ⊢; omega
  have hva : v + a = (l0 - 1) * j + k := by
    rw [multValue j βj, hβjEq] at evEq
    have h1 := G.hxk; rw [hM1', Int.one_mul] at h1
    rw [Int.sub_mul, Int.one_mul]; omega
  have hN2eq : G.N = 2 := by
    by_cases h3 : 3 ≤ G.N
    · exfalso
      have uwaJ : S.Uses (w + a) j := S.usesOfScale124 C.fr.hj (c := 2) (by omega)
        (S.add (S.scaleMem C.fr.hx.1 (n := t + 2) (by omega)) (S.scaleMem C.fr.hi.1 (n := G.N - 2) (by omega))) (by omega)
      have uwaX : S.Uses (w + a) x := S.usesOfScale124 C.fr.hx (c := t + 2) (by omega)
        (S.add (S.scaleMem C.fr.hj.1 (n := 2) (by omega)) (S.scaleMem C.fr.hi.1 (n := G.N - 2) (by omega))) (by omega)
      have uwaI : S.Uses (w + a) i := S.usesOfScale124 C.fr.hi (c := G.N - 2) (by omega)
        (S.add (S.scaleMem C.fr.hj.1 (n := 2) (by omega)) (S.scaleMem C.fr.hx.1 (n := t + 2) (by omega))) (by omega)
      have uwkJ : S.Uses (w + k) j := S.usesOfScale124 C.fr.hj (c := 3) (by omega)
        (S.add (S.scaleMem C.fr.hx.1 (n := t + 1) (by omega)) (S.scaleMem C.fr.hi.1 (n := G.N - 2) (by omega))) (by omega)
      have uwkX : S.Uses (w + k) x := S.usesOfScale124 C.fr.hx (c := t + 1) (by omega)
        (S.add (S.scaleMem C.fr.hj.1 (n := 3) (by omega)) (S.scaleMem C.fr.hi.1 (n := G.N - 2) (by omega))) (by omega)
      have uwkI : S.Uses (w + k) i := S.usesOfScale124 C.fr.hi (c := G.N - 2) (by omega)
        (S.add (S.scaleMem C.fr.hj.1 (n := 3) (by omega)) (S.scaleMem C.fr.hx.1 (n := t + 1) (by omega))) (by omega)
      have occ1 := S.occGeThree124 C.t.nd mj mx mi (Ne.symm xj) (Ne.symm ij) xi uwaJ uwaX uwaI
      have occ2 := S.occGeThree124 C.t.nd mj mx mi (Ne.symm xj) (Ne.symm ij) xi uwkJ uwkX uwkI
      have h2w := S.exGeTwoOfTwoThree124 C.t C.nc hw ma mgk ak occ1 occ2
      exact S.noTwoTwoWhenOneEmpty125 C.t C.nc C.hp hDiffRP hDiffWP hDiffWR mi G.nKi h2rs h2w
    · omega
  rw [hN2eq, Int.sub_self, Int.zero_mul, Int.add_zero] at hwa
  exact formAH2HasKTail2_125 G hh2 hM1' hB1' hN2eq hβkEq hβaEq hr hs hrs hv hw (by simp only [w]; omega)
    hDiffRP hDiffVP hDiffVR hDiffWP hDiffWR ek ev cj hβjEq evEq ht1 htLt hl5 hl1Eq hsk hwa hva h2rs

/-- **E120-A2 §3 (setup)**: `h ≥ 2` and `S.FullAt k` locks `h = 2, M = 1, B = 1, N ≥ 2`
    and delegates to `formAH2HasKTail_125`. -/
private theorem formAH2HasK_125 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (G : FormARed125 S l g p q a x i j k m) (hh2 : 2 ≤ G.h) (hKk : S.FullAt k) : False := by
  have C := G.C
  have ⟨hA1, hB1, hBN, hD1, hM1, hN1, hV1, hR1, hS2, hh0⟩ :=
    (⟨G.hA1, G.hB1, G.hBN, G.hD1, G.hM1, G.hN1, G.hV1, G.hR1, G.hS2, G.hh0⟩ :
      1 ≤ G.A ∧ 1 ≤ G.B ∧ G.B ≤ G.N ∧ 1 ≤ G.D ∧ 1 ≤ G.M ∧ 1 ≤ G.N ∧
      1 ≤ G.V ∧ 1 ≤ G.R ∧ 2 ≤ G.S' ∧ 0 ≤ G.h)
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have ⟨ma, mx, mi, mj, mgk⟩ := C.memG
  obtain ⟨_, hKaEq⟩ := formA2KaEq_125 G hh2
  obtain ⟨r, b, ek⟩ := hKk
  have hba := G.hKkSub r b ek
  subst b
  obtain ⟨hr, _, n, ck', er⟩ := (S.entryIff C.fr.hk).mp ek
  have hn : n = G.βk := Nat.succ.inj (S.criticalUnique ck' G.ck)
  subst n
  -- β_k = D + h (else U(C_k) ⊆ {a, k} ⇒ C_k = C_a ⇒ Entry r k a, contradicting hKaEq b ∈ {x, i}!)
  have hβkEq : (G.βk : Int) = G.D + G.h := by
    by_cases hlt : (G.βk : Int) < G.D + G.h
    · exfalso
      have onlyK : ∀ y, S.Atom y → S.Uses (mult k (G.βk + 1)) y → y = k ∨ y = a := fun y hy uy =>
        (G.uqiOnly y hy (S.critSubUses124 C.fr.hk (v := q + i)
          (by omega : ((G.βk + 1 : Nat) : Int) ≤ G.D + G.h)
          (S.scaleMem C.fr.ha.1 (n := G.V) (by omega)) (by rw [G.hqi]; omega) uy)).symm
      have eq := S.critTwo124 C.fr.hk C.fr.ha (Ne.symm ak) G.ck G.ca onlyK
      have eka : S.Entry r k a := by
        refine (S.entryIff C.fr.ha).mpr ⟨hr, C.fr.hk, G.βa, G.ca, ?_⟩
        have h1 := nextMult k G.βk; have h2 := nextMult a G.βa; omega
      rcases (hKaEq r k eka).1 with h1 | h1 <;> omega
    · have := G.hβkLe; omega
  let s := S.F - r
  have hs : S.P s := S.reflect C.t.asym hr
  have hDiffRP : r ≠ p ∧ r ≠ S.F - p := by
    constructor <;> intro hEq
    · rw [hEq] at ek; exact xk (C.onlyCol k C.fr.hk (.inl ⟨a, ek⟩)).symm
    · have : r = q := by have := C.pq; omega
      rw [this] at ek; exact xk (C.onlyCol k C.fr.hk (.inr ⟨a, ek⟩)).symm
  have hDiffSP : s ≠ p ∧ s ≠ S.F - p := ⟨fun h => hDiffRP.2 (by omega), fun h => hDiffRP.1 (by omega)⟩
  -- Equations for r + k, r + j, s, s + x, s + j
  rw [multValue k G.βk, hβkEq] at er
  have hrk : r + k = (G.S' - 1) * x + i + (G.h - 1) * a + (G.M - 1) * j := by
    have h1 := G.hWk; simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 er ⊢; omega
  have hrj : r + j = (G.h - 2) * a + G.S' * x + i := by
    have h1 : (r + j) + k = (r + k) + j := by omega
    have h2 := G.hxk
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hrk ⊢; omega
  have hsEq : s = (m : Int) * x + G.V * a - i := by
    have h1 : p + a = (m : Int) * x := by rw [C.hA, multValue]
    have h2 := G.hqi; have h3 := C.pq
    simp only [s]; omega
  have hsx : s + x = (G.A + G.V + 1) * a + (G.B - 1) * i := by
    have h1 : p + a = (m : Int) * x := by rw [C.hA, multValue]
    have h2 : (p + a) + x = (p + x) + a := by omega
    rw [h1, G.hpx] at h2
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h2 ⊢; omega
  -- r + k uses a ⇒ s + a cannot use k ⇒ s + a uses j ⇒ r + j cannot use a ⇒ h = 2!
  have urkA : S.Uses (r + k) a :=
    S.usesOfScale124 C.fr.ha (c := G.h - 1) (by omega)
      (S.add (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 1) (by omega)) C.fr.hi.1)
        (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by omega)
  have nsaK : ¬ S.Uses (s + a) k := fun uk => S.noBothUsesPair125 (r := r) (s := s) (by omega) urkA uk
  have usaJ : S.Uses (s + a) j := by
    obtain ⟨cx, ci, cj, ck, hcx, hci, hcj, hck, hfa⟩ :=
      factorNoA125 C (hs.1.2 a C.fr.ha.1 C.fr.ha.2.1) (S.noLoop hs.1 a)
    have hck0 : ck = 0 := by
      by_cases h0 : ck = 0; exact h0
      exfalso; exact nsaK (S.usesOfScale124 C.fr.hk (c := ck) (by omega)
        (S.add (S.add (S.scaleMem C.fr.hx.1 hcx) (S.scaleMem C.fr.hi.1 hci))
          (S.scaleMem C.fr.hj.1 hcj)) (by omega))
    have hcjGe := jGeM1_125 G hs hDiffSP.1 (by have := C.pq; omega) hcx hci hcj hck hfa (.inl hck0)
    exact S.usesOfScale124 C.fr.hj (c := cj) (by omega)
      (S.add (S.add (S.scaleMem C.fr.hx.1 hcx) (S.scaleMem C.fr.hi.1 hci))
        (S.scaleMem C.fr.hk.1 hck)) (by omega)
  have nrjA : ¬ S.Uses (r + j) a := fun ua => S.noBothUsesPair125 (r := r) (s := s) (by omega) ua usaJ
  have hhEq2 : G.h = 2 := by
    by_cases h3 : 3 ≤ G.h
    · exfalso
      exact nrjA (S.usesOfScale124 C.fr.ha (c := G.h - 2) (by omega)
        (S.add (S.scaleMem C.fr.hx.1 (n := G.S') (by omega)) C.fr.hi.1) (by rw [hrj]; omega))
    · omega
  -- Now h = 2: s + a = (M + 1)*j + x + (N - 1)*i, s + k = (2M + 1)*j + (N - 1)*i, r ≠ s!
  have hsa : s + a = (G.M + 1) * j + x + (G.N - 1) * i := by
    have hFa2' := G.hFa2; rw [hhEq2] at hFa2'
    have hxk' := G.hxk
    rw [hhEq2] at er
    simp only [s, Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_assoc] at hFa2' er ⊢; omega
  have hsk : s + k = (2 * G.M + 1) * j + (G.N - 1) * i := by
    have h1 : (s + k) + a = (s + a) + k := by omega
    have hxk' := G.hxk
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_assoc] at hsa ⊢; omega
  have hrsNe : r ≠ s := by
    intro hEq; rw [← hEq] at hsa
    have uJ : S.Uses (r + a) j :=
      S.usesOfScale124 C.fr.hj (c := G.M + 1) (by omega)
        (S.add C.fr.hx.1 (S.scaleMem C.fr.hi.1 (n := G.N - 1) (by omega))) (by omega)
    exact jk (ek.2.2 j C.fr.hj uJ)
  -- N ≥ 2 (else N = 1 ⇒ B = 1, s + k = (2M + 1)*j single j, s + x = D_a single a ⇒ r,s occupy k, j, a!)
  have hN2 : 2 ≤ G.N := by
    by_cases hN1' : G.N = 1
    · exfalso
      have hB1' : G.B = 1 := by omega
      have hskJ : s + k = (2 * G.M + 1) * j := by rw [hsk, hN1']; simp
      obtain ⟨βj, _, cj⟩ := S.critExistsNat124 C.fr.hj C.fr.hk (Ne.symm jk)
      have hCjLe : 1 + 2 * G.M ≤ (βj : Int) := by
        by_cases hgt : ((βj + 1 : Nat) : Int) ≤ 1 + 2 * G.M
        · exfalso
          have onlyJ : ∀ y, S.Atom y → S.Uses (mult j (βj + 1)) y → y = j ∨ y = k := fun y hy uy =>
            G.upiOnly y hy (S.critSubUses124 C.fr.hj hgt (S.scaleMem C.fr.hk.1 (n := G.D) (by omega))
              (by rw [G.hpi, hhEq2]) uy)
          have eq := S.critTwo124 C.fr.hj C.fr.hk jk cj G.ck onlyJ
          exact (formA2KaEq_125 G hh2).1 (fun y hy uy => (onlyJ y hy (eq ▸ uy)).symm)
        · omega
      have sglSk : S.Single (s + k) j := by
        have lt : (2 * G.M + 1).toNat < βj + 1 := by omega
        have eq : mult j (2 * G.M + 1).toNat = s + k := by
          rw [multValue, show ((2 * G.M + 1).toNat : Int) = 2 * G.M + 1 by omega, hskJ]
        rw [← eq]; exact S.shortSingle cj lt
      have ej : S.Entry s k j := ⟨hs, C.fr.hk, sglSk⟩
      -- Third colour needs an exclusive column; cannot be i (empty), x ({p,q}), k (ek), j (ej) ⇒ must be a!
      obtain ⟨r3, hr3, nr3p, nr3q, nr3r, nr3s⟩ := S.thirdColour124 (r1 := p) (r2 := r) C.t
      have ho3 := S.exclusiveOwned124 C.t C.nc hr3
      obtain ⟨y, my, ex3⟩ := (numPos C.t.nd).mp ho3
      have hy := (C.t.atoms y).mp my
      obtain ⟨u3, b3, _, e3⟩ := ex3.2.1
      have hya : y = a := by
        rcases C.fr.gen y hy with rfl | rfl | rfl | rfl | rfl
        · exact absurd ⟨u3, b3, e3⟩ G.nKi
        · rfl
        · exfalso; rcases S.exclusiveDisjoint124 C.exX ex3 with h1 | h1; exact nr3p h1; exact nr3q h1
        · exfalso; rcases ex3.2.2 s k ej with h1 | h1; exact nr3s (by omega); exact nr3r (by omega)
        · exfalso; rcases ex3.2.2 r a ek with h1 | h1; exact nr3r h1.symm; exact nr3s (by omega)
      subst y
      have hβaEq := (hKaEq u3 b3 e3).2.1
      have hsxA : s + x = mult a G.βa := by
        rw [hsx, hB1', Int.sub_self, Int.zero_mul, Int.add_zero, multValue a G.βa, hβaEq, G.hR, hhEq2]
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul]; omega
      have esx : S.Entry s x a := (S.entryIff C.fr.ha).mpr ⟨hs, C.fr.hx, G.βa, G.ca, hsxA⟩
      rcases ex3.2.2 s x esx with h1 | h1
      · exact nr3s (by omega)
      · exact nr3r (by omega)
    · omega
  -- Now r + k ({x, i, a}) and s + a ({j, x, i}) both have support ≥ 3 ⇒ 2 ≤ exclusive113 r!
  have urkX : S.Uses (r + k) x :=
    S.usesOfScale124 C.fr.hx (c := G.S' - 1) (by omega)
      (S.add (S.add C.fr.hi.1 (S.scaleMem C.fr.ha.1 (n := G.h - 1) (by omega)))
        (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by omega)
  have urkI : S.Uses (r + k) i :=
    S.usesOfAdd124 (S.add (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 1) (by omega))
      (S.scaleMem C.fr.ha.1 (n := G.h - 1) (by omega)))
      (S.scaleMem C.fr.hj.1 (n := G.M - 1) (by omega))) (by omega)
  have occRk : 3 ≤ S.occ g (r + k) := S.occGeThree124 C.t.nd mx mi ma xi (Ne.symm ax) (Ne.symm ai) urkX urkI urkA
  have usaX : S.Uses (s + a) x :=
    S.usesOfAdd124 (S.add (S.scaleMem C.fr.hj.1 (n := G.M + 1) (by omega))
      (S.scaleMem C.fr.hi.1 (n := G.N - 1) (by omega))) (by omega)
  have usaI : S.Uses (s + a) i :=
    S.usesOfScale124 C.fr.hi (c := G.N - 1) (by omega)
      (S.add (S.scaleMem C.fr.hj.1 (n := G.M + 1) (by omega)) C.fr.hx.1) (by omega)
  have occSa : 3 ≤ S.occ g (s + a) := S.occGeThree124 C.t.nd mj mx mi (Ne.symm xj) (Ne.symm ij) xi usaJ usaX usaI
  have h2rs := S.exGeTwoOfTwoThreeSameColour125 C.t C.nc hr (.inr rfl) mgk ma (Ne.symm ak) occRk occSa
  -- M = 1 (else r + k has support ≥ 4 and s + a ≥ 3 ⇒ 3 ≤ exclusive113 r!)
  have hM1' : G.M = 1 := by
    by_cases h2 : 2 ≤ G.M
    · exfalso
      have urkJ : S.Uses (r + k) j :=
        S.usesOfScale124 C.fr.hj (c := G.M - 1) (by omega)
          (S.add (S.add (S.scaleMem C.fr.hx.1 (n := G.S' - 1) (by omega)) C.fr.hi.1)
            (S.scaleMem C.fr.ha.1 (n := G.h - 1) (by omega))) (by omega)
      have occRk4 := S.occGeFour124 C.t.nd mx mi ma mj xi (Ne.symm ax) xj (Ne.symm ai) ij aj urkX urkI urkA urkJ
      have h3 := S.exGeThreeOfSameColour124 C.t C.nc hr (.inr rfl) mgk ma (Ne.symm ak) occRk4 occSa
      exact S.noThreeExclusiveWhenOneEmpty125 C.t C.nc C.hp hr hDiffRP mi G.nKi h3
    · omega
  -- B = 1 (else s + j = (A + V)*a + (B - 1)*i + k has support ≥ 3 ⇒ 3 rows ≥ 3 ⇒ 3 ≤ exclusive113 r!)
  have hsj' : s + j = (G.A + G.V) * a + (G.B - 1) * i + k := by
    have h1 : (s + j) + a = (s + x) + k := by have := G.hxk; rw [hM1', Int.one_mul] at this; omega
    rw [hsx] at h1; simp only [Int.add_mul, Int.one_mul] at h1 ⊢; omega
  have hB1' : G.B = 1 := by
    by_cases h2 : 2 ≤ G.B
    · exfalso
      have usjA : S.Uses (s + j) a :=
        S.usesOfScale124 C.fr.ha (c := G.A + G.V) (by omega)
          (S.add (S.scaleMem C.fr.hi.1 (n := G.B - 1) (by omega)) C.fr.hk.1) (by omega)
      have usjI : S.Uses (s + j) i :=
        S.usesOfScale124 C.fr.hi (c := G.B - 1) (by omega)
          (S.add (S.scaleMem C.fr.ha.1 (n := G.A + G.V) (by omega)) C.fr.hk.1) (by omega)
      have usjK : S.Uses (s + j) k :=
        S.usesOfAdd124 (S.add (S.scaleMem C.fr.ha.1 (n := G.A + G.V) (by omega))
          (S.scaleMem C.fr.hi.1 (n := G.B - 1) (by omega))) (by omega)
      have occSj := S.occGeThree124 C.t.nd ma mi mgk ai ak ik usjA usjI usjK
      have h3 := S.exGeThreeOfThreeRows125 C.t C.nc hr hrsNe mgk ma mj aj occRk occSa occSj
      exact S.noThreeExclusiveWhenOneEmpty125 C.t C.nc C.hp hr hDiffRP mi G.nKi h3
    · omega
  -- Column a is filled (else i and a empty ⇒ 2 ≤ exclusive r contradicts 3 colours!) ⇒ s + x = D_a!
  have hKaFull : S.FullAt a := by
    by_cases h : S.FullAt a; exact h
    exfalso; exact S.noTwoExclusiveWhenTwoEmpty125 C.t C.nc C.hp hr hDiffRP mi ma (Ne.symm ai) G.nKi h h2rs
  obtain ⟨t', b', ea'⟩ := hKaFull
  have hβaEq := (hKaEq t' b' ea').2.1
  have hsxA : s + x = mult a G.βa := by
    rw [hsx, hB1', Int.sub_self, Int.zero_mul, Int.add_zero, multValue a G.βa, hβaEq, G.hR, hhEq2]
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul]; omega
  have ea : S.Entry s x a := (S.entryIff C.fr.ha).mpr ⟨hs, C.fr.hx, G.βa, G.ca, hsxA⟩
  rw [hhEq2] at hrk hrj hβkEq
  rw [hM1'] at hrk hsa hsk
  rw [show (2 : Int) - 1 = 1 by omega] at hrk
  simp only [Int.sub_self, Int.zero_mul, Int.add_zero, Int.zero_add, Int.one_mul, Int.mul_one] at hrk hrj
  rw [show 1 + 1 = (2 : Int) by omega] at hsa
  rw [show 2 * 1 + 1 = (3 : Int) by omega] at hsk
  exact formAH2HasKTail_125 G hhEq2 hM1' hB1' hN2 hβkEq hβaEq hr hs (by simp only [s]; omega) hrsNe
    hDiffRP ek ea hrk hrj hsa hsk h2rs

/-- **E120-A + E120-A2 (Main theorem)**: none of the 12 Family-A forms (`S0–10, 21`) can exist
    under `LargeAS` and `NoCross`. -/
theorem noFormA125 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormAData125 S l g p q a x i j k m) : False := by
  have C := F.C
  have ⟨hA1, hB0, hC1, hD1, hL1, hM1, hN1, hO1, hT1, hU1, hV1, hW1, hR1, hS1, hY1, hZ1, hJ0⟩ :=
    (⟨F.hA1, F.hB0, F.hC1, F.hD1, F.hL1, F.hM1, F.hN1, F.hO1, F.hT1, F.hU1,
      F.hV1, F.hW1, F.hR1, F.hS1, F.hY1, F.hZ1, F.hJ0⟩ :
      1 ≤ F.A ∧ 0 ≤ F.B ∧ 1 ≤ F.C' ∧ 1 ≤ F.D ∧ 1 ≤ F.L ∧ 1 ≤ F.M ∧ 1 ≤ F.N ∧ 1 ≤ F.O ∧
      1 ≤ F.T ∧ 1 ≤ F.U ∧ 1 ≤ F.V ∧ 1 ≤ F.W ∧ 1 ≤ F.R ∧ 1 ≤ F.S' ∧ 1 ≤ F.Y ∧ 1 ≤ F.Z ∧ 0 ≤ F.J)
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have ⟨ma, mx, mi, mj, mgk⟩ := C.memG
  obtain ⟨nKi, βi, ci, hNeq, hTeq, hOeq, hLeq, hMUeq, hxk, hNiEq,
    h, hh0, hmS, hWD, hRV, hCeq, hWk⟩ := schemaA_H125 F
  obtain ⟨βk, _, ck⟩ := S.critExistsNat124 C.fr.hk C.fr.hi ik
  have hβkLe : (βk : Int) ≤ F.D + h := by
    have uI : S.Uses ((F.W + 1) * k) i :=
      S.usesOfAdd124 (S.add (S.add (S.scaleMem C.fr.hx.1 (n := F.S' - 1) (by omega))
        (S.scaleMem C.fr.ha.1 hh0)) (S.scaleMem C.fr.hj.1 (n := F.M - 1) (by omega))) (by omega)
    have ge := S.critGeOfUses124 C.fr.hk C.fr.hi ik ck (by omega) uI
    omega
  have hKkSub : ∀ r b, S.Entry r b k → b = a := by
    intro r b e
    have hVaPos : 0 < F.V * a := by
      have := Int.mul_le_mul_of_nonneg_right hV1 (by have := C.fr.ha.2.1; omega : (0 : Int) ≤ a)
      have := C.fr.ha.2.1; omega
    have uqiB := S.mixedEntry125 C.fr.hk (v := q + i) ck (by omega : (βk : Int) ≤ F.W)
      (S.scaleMem C.fr.ha.1 (n := F.V) (by omega)) hVaPos (by rw [F.hqi]; omega) e
    rcases F.uqiOnly b e.2.1 uqiB with h1 | h1
    · exact h1
    · exfalso; subst b; exact S.noLoop e.1.1 k (S.atSingle e.1.1 C.fr.hk e.2.2)
  -- Case 1: p + x has a pure a-power word ⇒ C_a = C_i ⇒ W = 1, h = 0, K_a = K_k = K_i = ∅!
  by_cases hPure : ∃ A' : Int, 1 ≤ A' ∧ p + x = A' * a
  · obtain ⟨A', hA'1, hpxA⟩ := hPure
    obtain ⟨βa, _, ca⟩ := S.critExistsNat124 C.fr.ha C.fr.hi (Ne.symm ai)
    have hAge : ((βa + 1 : Nat) : Int) ≤ A' :=
      S.critGeOfUses124 C.fr.ha C.fr.hi (Ne.symm ai) ca (by omega) (hpxA ▸ F.upxI)
    have onlyCa : ∀ z, S.Atom z → S.Uses (mult a (βa + 1)) z → z = a ∨ z = i := fun z hz uz =>
      F.upxOnly z hz (S.critSubUses124 C.fr.ha hAge S.zero (by omega) uz)
    have hCaCi := S.critTwo124 C.fr.ha C.fr.hi ai ca ci onlyCa
    have hW1' : F.W = 1 := by
      by_cases h2 : 2 ≤ F.W
      · exfalso
        have eq : mult i (βi + 1) = (F.V + 1) * a + (F.W - 1) * k := by
          rw [multValue i (βi + 1), Int.natCast_add, Int.natCast_one, ← hNeq]; exact hNiEq
        have uk : S.Uses (mult i (βi + 1)) k :=
          S.usesOfScale124 C.fr.hk (c := F.W - 1) (by omega)
            (S.scaleMem C.fr.ha.1 (n := F.V + 1) (by omega)) (by omega)
        rw [← hCaCi] at uk
        rcases onlyCa k C.fr.hk uk with h1 | h1 <;> omega
      · omega
    have hh0' : h = 0 := by omega
    have nKk : ¬ S.FullAt k := by
      have hCjPos : 0 < F.C' * j := by
        have := Int.mul_le_mul_of_nonneg_right hC1 (by have := C.fr.hj.2.1; omega : (0 : Int) ≤ j)
        have := C.fr.hj.2.1; omega
      have hVaPos : 0 < F.V * a := by
        have := Int.mul_le_mul_of_nonneg_right hV1 (by have := C.fr.ha.2.1; omega : (0 : Int) ≤ a)
        have := C.fr.ha.2.1; omega
      refine S.twoDisjointNoFull125 C.fr.hk (v1 := p + i) (v2 := q + i) ck (by omega : (βk : Int) ≤ F.D)
        (S.scaleMem C.fr.hj.1 (n := F.C') (by omega)) hCjPos (by rw [F.hpi]; omega)
        (by omega : (βk : Int) ≤ F.W) (S.scaleMem C.fr.ha.1 (n := F.V) (by omega)) hVaPos
        (by rw [F.hqi]; omega) ?_
      intro z hz u1 u2
      rcases F.upiOnly z hz u1 with h1 | h1
      · rw [h1] at u2; rcases F.uqiOnly j C.fr.hj u2 with h2 | h2 <;> omega
      · exact h1
    have nKa : ¬ S.FullAt a := by
      rintro ⟨r, b, ea⟩
      obtain ⟨hr, hb, n, ca', er⟩ := (S.entryIff C.fr.ha).mp ea
      have hn : n = βa := Nat.succ.inj (S.criticalUnique ca' ca)
      subst n
      have hbi : b = i := by
        have ub : S.Uses (mult a (βa + 1)) b := by
          unfold Uses; rw [nextMult]; exact S.via (hr.1.2 a C.fr.ha.1 C.fr.ha.2.1) (by omega)
        rcases onlyCa b hb ub with h1 | h1
        · exfalso; subst b; exact S.noLoop hr.1 a (S.atSingle hr.1 C.fr.ha ea.2.2)
        · exact h1
      subst b
      have ei : S.Entry r a i := by
        refine (S.entryIff C.fr.hi).mpr ⟨hr, C.fr.ha, βi, ci, ?_⟩
        have h1 := nextMult a βa; have h2 := nextMult i βi; omega
      exact nKi ⟨r, a, ei⟩
    obtain ⟨r2, hr2, nr2p, nr2q, _, _⟩ := S.thirdColour124 (r1 := p) (r2 := p) C.t
    obtain ⟨r3, hr3, nr3p, nr3q, nr32, nr32'⟩ := S.thirdColour124 (r1 := p) (r2 := r2) C.t
    have hsum := S.sumExclusiveThree124 (g := g) (r1 := p) (r2 := r2) (r3 := r3)
      ⟨nr2p, nr2q⟩ ⟨nr3p, nr3q⟩ ⟨nr32, nr32'⟩
    have ho1 := S.exclusiveOwned124 C.t C.nc C.hp
    have ho2 := S.exclusiveOwned124 C.t C.nc hr2
    have ho3 := S.exclusiveOwned124 C.t C.nc hr3
    have hle := S.fullAtBoundThreeEmpty124 C.t.nd C.t.len mi mgk ma ik (Ne.symm ai) (Ne.symm ak)
      nKi nKk nKa
    omega
  -- Case 2: No pure a-power word for p + x ⇒ B ≥ 1; minimize B among mixed words of p + x!
  have hB1 : 1 ≤ F.B := by
    by_cases h0 : F.B = 0
    · exfalso; exact hPure ⟨F.A, hA1, by rw [F.hpx, h0, Int.zero_mul, Int.add_zero]⟩
    · omega
  obtain ⟨Bmin, ⟨hBm1, Amin, hAm1, hpxMin⟩, hBleast⟩ :=
    minExistsNat125 (fun b => 1 ≤ b ∧ ∃ A' : Int, 1 ≤ A' ∧ p + x = A' * a + (b : Int) * i)
      ⟨F.B.toNat, by omega, F.A, hA1, by rw [F.hpx, show (F.B.toNat : Int) = F.B by omega]⟩
  have hBmLeN : (Bmin : Int) ≤ F.N := by
    by_cases hgt : F.N + 1 ≤ (Bmin : Int)
    · exfalso
      by_cases hW2 : 2 ≤ F.W
      · have uk : S.Uses (p + x) k :=
          S.usesOfScale124 C.fr.hk (c := F.W - 1) (by omega)
            (S.add (S.scaleMem C.fr.ha.1 (n := Amin + F.V + 1) (by omega))
              (S.scaleMem C.fr.hi.1 (n := (Bmin : Int) - (F.N + 1)) (by omega)))
            (by rw [hpxMin]; simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hNiEq ⊢; omega)
        rcases F.upxOnly k C.fr.hk uk with h1 | h1 <;> omega
      · have hW1' : F.W = 1 := by omega
        rw [hW1', Int.sub_self, Int.zero_mul, Int.add_zero] at hNiEq
        by_cases hEq : (Bmin : Int) = F.N + 1
        · exact hPure ⟨Amin + F.V + 1, by omega, by
            rw [hpxMin, hEq, hNiEq]; simp only [Int.add_mul, Int.one_mul]; omega⟩
        · have hlt : (Bmin - (F.N + 1).toNat) < Bmin := by omega
          exact hBleast (Bmin - (F.N + 1).toNat) hlt ⟨by omega, Amin + F.V + 1, by omega, by
            rw [hpxMin]
            have hcast : ((Bmin - (F.N + 1).toNat : Nat) : Int) = (Bmin : Int) - (F.N + 1) := by omega
            rw [hcast]; simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hNiEq ⊢; omega⟩
    · omega
  -- S' ≥ 2 (using i-word of p + j)
  have hS2 : 2 ≤ F.S' := by
    by_cases h1 : F.S' = 1
    · exfalso
      obtain ⟨Pja, Pji, Pjk, hPja, hPji, hPjk, hpj⟩ := F.hpjI hB1
      have hAm : p + a = (m : Int) * x := by rw [C.hA, multValue]
      have hZlt : F.Z < (m : Int) := by
        by_cases hz : F.Z < (m : Int); exact hz
        exfalso
        exact C.notMemF (ca := 1 + Pja + F.Y) (cx := F.Z - (m : Int)) (ci := Pji - 1)
          (cj := F.C' - 1 + F.J) (ck := F.D + Pjk - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by
            have eq1 : S.F = -(p + a - a) + (p + i - i) + (p + j - j) + (q + k - k) := by
              have := C.pq; omega
            rw [hAm, F.hpi, hpj, F.hqk] at eq1
            simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at eq1 ⊢; omega)
      have hJlt : F.J < F.M := by
        by_cases hj' : F.J < F.M; exact hj'
        exfalso
        exact C.notMemF (ca := F.A + F.Y - 1) (cx := (m : Int) - F.L - 1 + F.Z) (ci := F.B)
          (cj := F.J - F.M) (ck := 0)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by
            have eq1 : S.F = -(p + k - k) + (p + a - a) + (p + x - x) + (q + k - k) := by
              have := C.pq; omega
            rw [F.hpk, hAm, F.hpx, F.hqk] at eq1
            simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul] at eq1 ⊢; omega)
      have hYgt : F.R + 1 ≤ F.Y := by
        by_cases hy : F.R + 1 ≤ F.Y; exact hy
        exfalso
        exact C.notMemF (ca := F.R - F.Y) (cx := (m : Int) - 1 - F.Z) (ci := F.T)
          (cj := F.U + F.M - F.J - 1) (ck := 0)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by
            have eq1 : S.F = -(q + k - k) + (q + x - x) + (p + k - k) + (q + j - j) := by
              have := C.pq; omega
            rw [F.hqk, F.hqx, F.hpk, F.hqj, hLeq, h1] at eq1
            simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul] at eq1 ⊢; omega)
      have hqkAlt : q + k = (F.R + 1) * a + (F.M - 1) * j := by
        have eq1 : (q + k) + j = (q + j) + k := by omega
        rw [F.hqj, h1, Int.one_mul] at eq1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul]; omega
      have hM1j : (F.M - 1) * j = (F.Y - (F.R + 1)) * a + F.Z * x + F.J * j := by
        rw [F.hqk] at hqkAlt; simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at hqkAlt ⊢; omega
      have uqxX : S.Uses (q + x) x :=
        S.usesOfScale124 C.fr.hx hZ1
          (S.add (S.add (S.scaleMem C.fr.hi.1 (n := F.T) (by omega)) C.fr.hj.1)
            (S.add (S.scaleMem C.fr.ha.1 (n := F.Y - (F.R + 1)) (by omega))
              (S.scaleMem C.fr.hj.1 hJ0)))
          (by rw [F.hqx, ← hMUeq]; simp only [Int.sub_mul, Int.one_mul] at hM1j ⊢; omega)
      exact S.noLoop C.hq.1 x uqxX
    · omega
  -- Construct FormARed125 G and dispatch to h ≤ 1, (h ≥ 2, ¬FullAt k), or (h ≥ 2, FullAt k)!
  have hAm : p + a = (m : Int) * x := by rw [C.hA, multValue]
  have hpi' : p + i = (1 + h * F.M) * j + F.D * k := by rw [← hCeq]; exact F.hpi
  have hpk' : p + k = ((m : Int) - 1) * x + F.M * j := by rw [← hLeq]; exact F.hpk
  have hqa' : q + a = F.N * i + k := by rw [F.hqa, hOeq, Int.one_mul]
  have hqx' : q + x = F.N * i + F.M * j := by rw [F.hqx, hTeq, hMUeq]
  have hqi' : q + i = F.V * a + (F.D + h) * k := by rw [← hWD]; exact F.hqi
  have hNi' : (F.N + 1) * i = (F.V + 1) * a + (F.D + h - 1) * k := by rw [← hWD]; exact hNiEq
  have hWk' : (F.D + h + 1) * k = (F.S' - 1) * x + i + h * a + (F.M - 1) * j := by rw [← hWD]; exact hWk
  have hAa : (Amin + F.R + 1) * a = (F.M + 1) * j + (F.N - (Bmin : Int)) * i + h * x := by
    have eq1 : (p + x) + (q + j) + a = (q + x) + (p + a) + j := by omega
    rw [hpxMin, F.hqj, hqx', hAm, hmS] at eq1
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at eq1 ⊢; omega
  have hFj : S.F + j = (Amin + F.R) * a + (F.S' - 1) * x + (Bmin : Int) * i := by
    have eq1 : S.F + j + x = (p + x) + (q + j) := by have := C.pq; omega
    rw [hpxMin, F.hqj] at eq1; simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at eq1 ⊢; omega
  have hFk : S.F + k = (Amin + F.R + 1) * a + (F.S' - 2) * x + (Bmin : Int) * i + (F.M - 1) * j := by
    have eq1 : (S.F + k) + j = (S.F + j) + k := by omega
    rw [hFj] at eq1; simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at eq1 ⊢; omega
  have hFx : S.F + x = (Amin + F.V) * a + ((Bmin : Int) - 1) * i + (F.D + h) * k := by
    have eq1 : (S.F + x) + i = (p + x) + (q + i) := by have := C.pq; omega
    rw [hpxMin, hqi'] at eq1; simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at eq1 ⊢; omega
  have hFa1 : S.F + a = ((m : Int) - 1) * x + F.N * i + F.M * j := by
    have eq1 : (S.F + a) + x = (p + a) + (q + x) := by have := C.pq; omega
    rw [hAm, hqx'] at eq1; simp only [Int.sub_mul, Int.one_mul] at eq1 ⊢; omega
  have hFa2 : S.F + a = (F.N - 1) * i + (F.D + 1) * k + (1 + h * F.M) * j := by
    have eq1 : (S.F + a) + i = (p + i) + (q + a) := by have := C.pq; omega
    rw [hpi', hqa'] at eq1; simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at eq1 ⊢; omega
  obtain ⟨βa, _, ca⟩ := S.critExistsNat124 C.fr.ha C.fr.hj (Ne.symm aj)
  have hβaLe : (βa : Int) ≤ Amin + F.R := by
    have uJ : S.Uses ((Amin + F.R + 1) * a) j :=
      S.usesOfScale124 C.fr.hj (c := F.M + 1) (by omega)
        (S.add (S.scaleMem C.fr.hi.1 (n := F.N - (Bmin : Int)) (by omega))
          (S.scaleMem C.fr.hx.1 hh0)) (by rw [hAa]; omega)
    have ge := S.critGeOfUses124 C.fr.ha C.fr.hj (Ne.symm aj) ca (by omega) uJ
    omega
  let G : FormARed125 S l g p q a x i j k m :=
    ⟨C, Amin, (Bmin : Int), F.D, F.M, F.N, F.V, F.R, F.S', h, βi, βk, βa,
      hAm1, by omega, hBmLeN, hD1, hM1, hN1, hV1, hR1, hS2, hh0, hmS, hRV,
      hxk, hpxMin, hpi', hpk', hqa', hqx', hqi', F.hqj, hNi', hWk', hAa,
      hFj, hFk, hFx, hFa1, hFa2, nKi, ci, hNeq, ck, hβkLe, ca, hβaLe, hKkSub,
      F.upxOnly, F.upiOnly, F.upkOnly, F.uqaOnly, F.uqxOnly, F.uqiOnly, F.uqjOnly⟩
  by_cases hh1 : G.h ≤ 1
  · exact formAH01_125 G hh1
  · have hh2 : 2 ≤ G.h := by omega
    by_cases hKk : S.FullAt k
    · exact formAH2HasK_125 G hh2 hKk
    · exact formAH2NoK_125 G hh2 hKk

end
end P20.NS
