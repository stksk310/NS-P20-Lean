module

public import P20.SingleCell.Base125

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

/-!
# E125H Schema125: E120-H (28-form common elimination)

Covers all 28 forms of `E120/proofs/schema.md`:
- Family A (`S0–10, 21`, 12 forms): `schemaA_H125`
- Family B (`S14–20, 22`, 8 forms): `schemaB_H125`
- Family C (`S23, 25–26, 27–31`, 8 forms, renamed `(I,J,K) ↦ (i,k,j)`): `schemaC_H125`

In every case, proves `¬S.FullAt i` (empty column!) and the unified 6 equations of E120-H.
-/

/-- Common data for Family A (`S0–10, 21`). -/
structure FormAData125 (S : NS) (l g : List Int) (p q a x i j k : Int) (m : Nat) where
  C : S.SingleCell125 l g p q a x i j k m
  A : Int
  B : Int
  C' : Int
  D : Int
  L : Int
  M : Int
  N : Int
  O : Int
  T : Int
  U : Int
  V : Int
  W : Int
  R : Int
  S' : Int
  Y : Int
  Z : Int
  J : Int
  hA1 : 1 ≤ A
  hB0 : 0 ≤ B
  hC1 : 1 ≤ C'
  hD1 : 1 ≤ D
  hL1 : 1 ≤ L
  hM1 : 1 ≤ M
  hN1 : 1 ≤ N
  hO1 : 1 ≤ O
  hT1 : 1 ≤ T
  hU1 : 1 ≤ U
  hV1 : 1 ≤ V
  hW1 : 1 ≤ W
  hR1 : 1 ≤ R
  hS1 : 1 ≤ S'
  hY1 : 1 ≤ Y
  hZ1 : 1 ≤ Z
  hJ0 : 0 ≤ J
  hpx : p + x = A * a + B * i
  hpi : p + i = C' * j + D * k
  hpk : p + k = L * x + M * j
  hqa : q + a = N * i + O * k
  hqx : q + x = T * i + U * j
  hqi : q + i = V * a + W * k
  hqj : q + j = R * a + S' * x
  hqk : q + k = Y * a + Z * x + J * j
  upxI : S.Uses (p + x) i
  upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = a ∨ z = i
  upiOnly : ∀ z, S.Atom z → S.Uses (p + i) z → z = j ∨ z = k
  upkOnly : ∀ z, S.Atom z → S.Uses (p + k) z → z = x ∨ z = j
  uqaOnly : ∀ z, S.Atom z → S.Uses (q + a) z → z = i ∨ z = k
  uqxOnly : ∀ z, S.Atom z → S.Uses (q + x) z → z = i ∨ z = j
  uqiOnly : ∀ z, S.Atom z → S.Uses (q + i) z → z = a ∨ z = k
  uqjOnly : ∀ z, S.Atom z → S.Uses (q + j) z → z = a ∨ z = x
  uqkOnly : ∀ z, S.Atom z → S.Uses (q + k) z → z = a ∨ z = x ∨ z = j
  hpjI : 1 ≤ B → ∃ Pja Pji Pjk : Int, 0 ≤ Pja ∧ 1 ≤ Pji ∧ 0 ≤ Pjk ∧
    p + j = Pja * a + Pji * i + Pjk * k

/-- Shared step for Families A and C: from `M ≥ U`, `T ≥ N`, `O ≤ W`, `L < m`,
    deduce `¬FullAt i`, `N = β_i = T`, `O = 1`, `L = m - 1`, `M = U`, `x + k = a + M * j`,
    and `(N + 1) * i = (V + 1) * a + (W - 1) * k`. -/
private theorem lockAC125 {l g : List Int} {p q a x i j k L M N O T U V W : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m)
    (hL1 : 1 ≤ L) (hLlt : L < (m : Int)) (_hM1 : 1 ≤ M) (hN1 : 1 ≤ N) (hO1 : 1 ≤ O)
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hMU : U ≤ M) (hTN : N ≤ T) (hOW : O ≤ W)
    (hpk : p + k = L * x + M * j) (hqa : q + a = N * i + O * k)
    (hqx : q + x = T * i + U * j) (hqi : q + i = V * a + W * k)
    (uqaOnly : ∀ z, S.Atom z → S.Uses (q + a) z → z = i ∨ z = k)
    (uqxOnly : ∀ z, S.Atom z → S.Uses (q + x) z → z = i ∨ z = j) :
    ¬ S.FullAt i ∧
    ∃ βi : Nat, S.Critical i (βi + 1) ∧ N = (βi : Int) ∧ T = N ∧ O = 1 ∧
      L = (m : Int) - 1 ∧ M = U ∧ x + k = a + M * j ∧
      (N + 1) * i = (V + 1) * a + (W - 1) * k := by
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have hAm : p + a = (m : Int) * x := by rw [C.hA, multValue]
  have hNiEq : (N + 1) * i = (V + 1) * a + (W - O) * k := by
    have h1 : (q + i) + a = (q + a) + i := by omega
    rw [hqi, hqa] at h1
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega
  obtain ⟨βi, _, ci⟩ := S.critExistsNat124 C.fr.hi C.fr.ha ai
  have hNge : ((βi + 1 : Nat) : Int) ≤ N + 1 := by
    have uA : S.Uses ((N + 1) * i) a :=
      S.usesOfScale124 C.fr.ha (c := V + 1) (by omega)
        (S.scaleMem C.fr.hk.1 (n := W - O) (by omega)) hNiEq
    exact S.critGeOfUses124 C.fr.hi C.fr.ha ai ci (by omega) uA
  have hTle : T ≤ (βi : Int) := by
    by_cases hgt : ((βi + 1 : Nat) : Int) ≤ T
    · exfalso
      have uCiA : S.Uses (mult i (βi + 1)) a := by
        by_cases hNle : ((βi + 1 : Nat) : Int) ≤ N
        · exfalso
          obtain ⟨y, hy, yne, uy⟩ := S.critUsesOther124 C.fr.hi ci
          have u1 := S.critSubUses124 C.fr.hi hNle (S.scaleMem C.fr.hk.1 (n := O) (by omega)) hqa uy
          have u2 := S.critSubUses124 C.fr.hi hgt (S.scaleMem C.fr.hj.1 (n := U) (by omega)) hqx uy
          rcases uqaOnly y hy u1 with hyi | hyk
          · exact yne hyi
          · rw [hyk] at u2
            rcases uqxOnly k C.fr.hk u2 with h1 | h1
            · exact ik h1.symm
            · exact jk h1.symm
        · have hNeq : N = (βi : Int) := by omega
          have hCiEq : mult i (βi + 1) = (V + 1) * a + (W - O) * k := by
            rw [multValue i (βi + 1), Int.natCast_add, Int.natCast_one, ← hNeq]; exact hNiEq
          exact S.usesOfScale124 C.fr.ha (c := V + 1) (by omega)
            (S.scaleMem C.fr.hk.1 (n := W - O) (by omega)) hCiEq
      have uqxA := S.critSubUses124 C.fr.hi hgt (S.scaleMem C.fr.hj.1 (n := U) (by omega)) hqx uCiA
      rcases uqxOnly a C.fr.ha uqxA with h1 | h1
      · exact ai h1
      · exact aj h1
    · omega
  have hNeq : N = (βi : Int) := by omega
  have hTeq : T = N := by omega
  have nKi : ¬ S.FullAt i := by
    have hOkPos : 0 < O * k := by
      have := Int.mul_le_mul_of_nonneg_right hO1 (by have := C.fr.hk.2.1; omega : (0 : Int) ≤ k)
      have := C.fr.hk.2.1; omega
    have hUjPos : 0 < U * j := by
      have := Int.mul_le_mul_of_nonneg_right hU1 (by have := C.fr.hj.2.1; omega : (0 : Int) ≤ j)
      have := C.fr.hj.2.1; omega
    refine S.twoDisjointNoFull125 C.fr.hi ci (by omega : (βi : Int) ≤ N)
      (S.scaleMem C.fr.hk.1 (n := O) (by omega)) hOkPos hqa
      (by omega : (βi : Int) ≤ T) (S.scaleMem C.fr.hj.1 (n := U) (by omega)) hUjPos hqx ?_
    intro z hz u1 u2
    rcases uqaOnly z hz u1 with h1 | h1
    · exact h1
    · rw [h1] at u2
      rcases uqxOnly k C.fr.hk u2 with h2 | h2
      · exact absurd h2.symm ik
      · exact absurd h2.symm jk
  -- Subcritical x equation: (m - L - 1) * x = (O - 1) * k + (M - U) * j
  have hRel1 : O * k + x = a + U * j := by
    have h1 : (q + a) + x = (q + x) + a := by omega
    rw [hqa, hqx, hTeq] at h1; omega
  have hRel2 : ((m : Int) - L) * x + k = a + M * j := by
    have h1 : (p + a) + k = (p + k) + a := by omega
    rw [hAm, hpk] at h1; rw [Int.sub_mul]; omega
  have hShort : ((m : Int) - L - 1) * x = (O - 1) * k + (M - U) * j := by
    simp only [Int.sub_mul, Int.one_mul] at hRel2 ⊢; omega
  have hSgl : S.Single (((m : Int) - L - 1) * x) x := by
    have lt : ((m : Int) - L - 1).toNat < m + 1 := by omega
    have eq : mult x ((m : Int) - L - 1).toNat = ((m : Int) - L - 1) * x := by
      rw [multValue, show (((m : Int) - L - 1).toNat : Int) = (m : Int) - L - 1 by omega]
    rw [← eq]; exact S.shortSingle C.critX lt
  have hOeq : O = 1 := by
    by_cases h : O = 1; exact h
    exfalso
    have uk : S.Uses (((m : Int) - L - 1) * x) k :=
      S.usesOfScale124 C.fr.hk (c := O - 1) (by omega)
        (S.scaleMem C.fr.hj.1 (n := M - U) (by omega)) hShort
    exact xk (hSgl k C.fr.hk uk).symm
  have hMUeq : M = U := by
    by_cases h : M = U; exact h
    exfalso
    have uj : S.Uses (((m : Int) - L - 1) * x) j :=
      S.usesOfScale124 C.fr.hj (c := M - U) (by omega)
        (S.scaleMem C.fr.hk.1 (n := O - 1) (by omega)) (by omega)
    exact xj (hSgl j C.fr.hj uj).symm
  have hLeq : L = (m : Int) - 1 := by
    rw [hOeq, hMUeq] at hShort; simp at hShort
    by_cases h : (m : Int) - L - 1 = 0; omega
    exfalso
    have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ (m : Int) - L - 1)
      (by have := C.fr.hx.2.1; omega : (0 : Int) ≤ x)
    have := C.fr.hx.2.1; omega
  have hxk : x + k = a + M * j := by rw [hOeq, ← hMUeq, Int.one_mul] at hRel1; omega
  refine ⟨nKi, βi, ci, hNeq, hTeq, hOeq, hLeq, hMUeq, hxk, ?_⟩
  rw [hOeq] at hNiEq; exact hNiEq

/-- **E120-H (Family A: `S0–10, 21`)**: `K_i = ∅` and all 6 unified equations hold. -/
theorem schemaA_H125 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormAData125 S l g p q a x i j k m) :
    ¬ S.FullAt i ∧
    ∃ βi : Nat, S.Critical i (βi + 1) ∧ F.N = (βi : Int) ∧ F.T = F.N ∧ F.O = 1 ∧
      F.L = (m : Int) - 1 ∧ F.M = F.U ∧ x + k = a + F.M * j ∧
      (F.N + 1) * i = (F.V + 1) * a + (F.W - 1) * k ∧
    ∃ h : Int, 0 ≤ h ∧ (m : Int) = F.S' + h ∧ F.W = F.D + h ∧ F.R = F.V + h - 1 ∧
      F.C' = 1 + h * F.M ∧ (F.W + 1) * k = (F.S' - 1) * x + i + h * a + (F.M - 1) * j := by
  have C := F.C
  have ⟨hA1, hB0, hC1, hD1, hL1, hM1, hN1, hO1, hT1, hU1, hV1, hW1, hR1, hS1, hY1, hZ1, hJ0⟩ :=
    (⟨F.hA1, F.hB0, F.hC1, F.hD1, F.hL1, F.hM1, F.hN1, F.hO1, F.hT1, F.hU1,
      F.hV1, F.hW1, F.hR1, F.hS1, F.hY1, F.hZ1, F.hJ0⟩ :
      1 ≤ F.A ∧ 0 ≤ F.B ∧ 1 ≤ F.C' ∧ 1 ≤ F.D ∧ 1 ≤ F.L ∧ 1 ≤ F.M ∧ 1 ≤ F.N ∧ 1 ≤ F.O ∧
      1 ≤ F.T ∧ 1 ≤ F.U ∧ 1 ≤ F.V ∧ 1 ≤ F.W ∧ 1 ≤ F.R ∧ 1 ≤ F.S' ∧ 1 ≤ F.Y ∧ 1 ≤ F.Z ∧ 0 ≤ F.J)
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have hAm : p + a = (m : Int) * x := by rw [C.hA, multValue]
  have hLlt : F.L < (m : Int) := by
    have hMjPos : 0 < F.M * j := by
      have := Int.mul_le_mul_of_nonneg_right F.hM1 (by have := C.fr.hj.2.1; omega : (0 : Int) ≤ j)
      have := C.fr.hj.2.1; omega
    exact C.xCoeffLt C.fr.hj (by omega) (S.scaleMem C.fr.hj.1 (n := F.M) (by omega)) hMjPos
      F.hpk F.upkOnly (fun u => by rcases F.upkOnly a C.fr.ha u with h | h <;> omega)
  have hS'le : F.S' ≤ (m : Int) :=
    C.xCoeffLe C.fr.ha (by omega) (S.scaleMem C.fr.ha.1 (n := F.R) (by omega))
      (by rw [F.hqj]; omega) (fun z hz uz => (F.uqjOnly z hz uz).symm)
  -- 1. M ≥ U from -P_k + P_a + Q_x + a - j = q + a - j (¬Uses (q+a) j)
  have hMU : F.U ≤ F.M := by
    by_cases h : F.U ≤ F.M; exact h
    exfalso
    have nqaJ : ¬ S.Uses (q + a) j := fun u => by rcases F.uqaOnly j C.fr.hj u with h1 | h1 <;> omega
    exact C.notUsesLin5 nqaJ (ca := 0) (cx := (m : Int) - F.L - 1) (ci := F.T)
      (cj := F.U - F.M - 1) (ck := 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : (q + a) - j = -(p + k - k) + (p + a - a) + (q + x - x) + a - j := by omega
        rw [F.hpk, hAm, F.hqx] at h1
        simp only [Int.sub_mul, Int.one_mul, Int.zero_mul] at h1 ⊢; omega)
  -- 2. T ≥ N from -Q_x + Q_a + P_k + a - i = p + a - i (¬Uses (p+a) i)
  have hTN : F.N ≤ F.T := by
    by_cases h : F.N ≤ F.T; exact h
    exfalso
    have npaI : ¬ S.Uses (p + a) i := fun u => xi (C.cell.2.2 i C.fr.hi u).symm
    exact C.notUsesLin5 npaI (ca := 0) (cx := F.L + 1) (ci := F.N - F.T - 1)
      (cj := F.M - F.U) (ck := F.O - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : (p + a) - i = -(q + x - x) + (q + a - a) + (p + k - k) + a - i := by omega
        rw [F.hqx, F.hqa, F.hpk] at h1
        simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul] at h1 ⊢; omega)
  -- 3. O ≤ W (E95-A contradiction if O > W, without needing non-empty columns!)
  have hOW : F.O ≤ F.W := by
    by_cases hgt : F.W < F.O
    · exfalso
      -- -Q_i + Q_a + P_x + Q_k = F ⇒ V ≥ A + Y
      have hVge : F.A + F.Y ≤ F.V := by
        by_cases h : F.A + F.Y ≤ F.V; exact h
        exfalso
        exact C.notMemF (ca := F.A + F.Y - F.V - 1) (cx := F.Z - 1) (ci := 1 + F.N + F.B)
          (cj := F.J) (ck := F.O - F.W - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by
            have h1 : S.F = -(q + i - i) + (q + a - a) + (p + x - x) + (q + k - k) := by
              have := C.pq; omega
            rw [F.hqi, F.hqa, F.hpx, F.hqk] at h1
            simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
      by_cases hB0 : F.B = 0
      · -- Separated p + x = A * a ⇒ C_a = C_i ⇒ V ≥ A + 1 ≥ βa + 1 gives Uses (q+i) i!
        obtain ⟨βa, _, ca⟩ := S.critExistsNat124 C.fr.ha C.fr.hi (Ne.symm ai)
        obtain ⟨βi, _, ci⟩ := S.critExistsNat124 C.fr.hi C.fr.ha ai
        have hpxA : p + x = F.A * a := by rw [F.hpx, hB0, Int.zero_mul, Int.add_zero]
        have hAge : ((βa + 1 : Nat) : Int) ≤ F.A :=
          S.critGeOfUses124 C.fr.ha C.fr.hi (Ne.symm ai) ca (by omega) (hpxA ▸ F.upxI)
        have onlyCa : ∀ z, S.Atom z → S.Uses (mult a (βa + 1)) z → z = a ∨ z = i := fun z hz uz =>
          F.upxOnly z hz (S.critSubUses124 C.fr.ha hAge S.zero (by omega) uz)
        have hCaCi := S.critTwo124 C.fr.ha C.fr.hi ai ca ci onlyCa
        have uCaI : S.Uses (mult a (βa + 1)) i := by
          rw [hCaCi]; exact S.usesOfScale124 C.fr.hi (c := ((βi + 1 : Nat) : Int)) (by omega) S.zero
            (by rw [multValue]; omega)
        have uqiI := S.critSubUses124 C.fr.ha (by omega : ((βa + 1 : Nat) : Int) ≤ F.V)
          (S.scaleMem C.fr.hk.1 (n := F.W) (by omega)) F.hqi uCaI
        exact S.noLoop C.hq.1 i uqiI
      · -- Non-separated: B ≥ 1, so p + j has an i-word
        obtain ⟨Pja, Pji, Pjk, hPja, hPji, hPjk, hpj⟩ := F.hpjI (by omega)
        have hZlt : F.Z < (m : Int) := by
          by_cases h : F.Z < (m : Int); exact h
          exfalso
          exact C.notMemF (ca := 1 + Pja + F.Y) (cx := F.Z - (m : Int)) (ci := Pji - 1)
            (cj := F.C' - 1 + F.J) (ck := F.D + Pjk - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by
              have h1 : S.F = -(p + a - a) + (p + i - i) + (p + j - j) + (q + k - k) := by
                have := C.pq; omega
              rw [hAm, F.hpi, hpj, F.hqk] at h1
              simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
        have hMJ : F.J < F.M := by
          by_cases h : F.J < F.M; exact h
          exfalso
          exact C.notMemF (ca := F.A + F.Y - 1) (cx := (m : Int) - F.L - 1 + F.Z) (ci := F.B)
            (cj := F.J - F.M) (ck := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by
              have h1 : S.F = -(p + k - k) + (p + a - a) + (p + x - x) + (q + k - k) := by
                have := C.pq; omega
              rw [F.hpk, hAm, F.hpx, F.hqk] at h1
              simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul] at h1 ⊢; omega)
        have hVR : F.R ≤ F.V := by
          by_cases h : F.R ≤ F.V; exact h
          exfalso
          exact C.notMemF (ca := F.R - F.V - 1) (cx := F.S') (ci := F.N)
            (cj := F.C' - 1) (ck := F.O - F.W + F.D)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by
              have h1 : S.F = -(q + i - i) + (q + a - a) + (p + i - i) + (q + j - j) := by
                have := C.pq; omega
              rw [F.hqi, F.hqa, F.hpi, F.hqj] at h1
              simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
        have hRV : F.V - 1 ≤ F.R := by
          by_cases h : F.V - 1 ≤ F.R; exact h
          exfalso
          exact C.notMemF (ca := F.V - F.R - 2) (cx := (m : Int) - F.S') (ci := F.N - 1)
            (cj := 1) (ck := F.O + F.W)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by
              have h1 : S.F = -(q + j - j) + (q + a - a) + (p + a - a) + (q + i - i) := by
                have := C.pq; omega
              rw [F.hqj, F.hqa, hAm, F.hqi] at h1
              simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
        have hSZ : F.Z ≤ F.S' := by
          by_cases h : F.Z ≤ F.S'; exact h
          exfalso
          exact C.notMemF (ca := F.V - F.R + F.A + F.Y) (cx := F.Z - F.S' - 1) (ci := F.B - 1)
            (cj := 1 + F.J) (ck := F.W - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by
              have h1 : S.F = -(q + j - j) + (q + i - i) + (p + x - x) + (q + k - k) := by
                have := C.pq; omega
              rw [F.hqj, F.hqi, F.hpx, F.hqk] at h1
              simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
        exact C.notMemF (ca := F.R - F.Y) (cx := F.L + F.S' - F.Z - 1) (ci := F.T)
          (cj := F.U + F.M - F.J - 1) (ck := 0)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by
            have h1 : S.F = -(q + k - k) + (q + x - x) + (p + k - k) + (q + j - j) := by
              have := C.pq; omega
            rw [F.hqk, F.hqx, F.hpk, F.hqj] at h1
            simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul] at h1 ⊢; omega)
    · omega
  obtain ⟨nKi, βi, ci, hNeq, hTeq, hOeq, hLeq, hMUeq, hxk, hNiEq⟩ :=
    lockAC125 C F.hL1 hLlt F.hM1 F.hN1 F.hO1 F.hU1 F.hV1 hMU hTN hOW
      F.hpk F.hqa F.hqx F.hqi F.uqaOnly F.uqxOnly
  -- 4. V ≤ R + 1 from -Q_j + Q_a + P_a + Q_i = F
  have hδ : F.V ≤ F.R + 1 := by
    by_cases h : F.V ≤ F.R + 1; exact h
    exfalso
    exact C.notMemF (ca := F.V - F.R - 2) (cx := (m : Int) - F.S') (ci := F.N - 1)
      (cj := 1) (ck := F.O + F.W)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : S.F = -(q + j - j) + (q + a - a) + (p + a - a) + (q + i - i) := by
          have := C.pq; omega
        rw [F.hqj, F.hqa, hAm, F.hqi] at h1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
  have hpk' : p + k = ((m : Int) - 1) * x + F.M * j := by rw [← hLeq]; exact F.hpk
  have npiA : ¬ S.Uses (p + i) a := fun u => by rcases F.upiOnly a C.fr.ha u with h | h <;> omega
  have nqiJ : ¬ S.Uses (q + i) j := fun u => by rcases F.uqiOnly j C.fr.hj u with h | h <;> omega
  obtain ⟨h, hh0, hmS, hWD, hRV, hCeq, hWk⟩ :=
    S.commonElim125 C F.hM1 F.hC1 F.hD1 F.hV1 F.hW1 F.hR1 F.hS1 hS'le
      hxk hpk' F.hpi F.hqi F.hqj npiA nqiJ hδ
  exact ⟨nKi, βi, ci, hNeq, hTeq, hOeq, hLeq, hMUeq, hxk, hNiEq,
    h, hh0, hmS, hWD, hRV, hCeq, hWk⟩

/-! ## Family B (`S14–20, 22`, 8 forms) -/

/-- Common data for Family B (`S14–20, 22`). -/
structure FormBData125 (S : NS) (l g : List Int) (p q a x i j k : Int) (m : Nat) where
  C : S.SingleCell125 l g p q a x i j k m
  A : Int
  B : Int
  C' : Int
  D : Int
  E : Int
  H : Int
  L : Int
  M : Int
  V : Int
  W : Int
  R : Int
  S' : Int
  Y : Int
  Z : Int
  Qak_i : Int
  Qak_j : Int
  Qak_k : Int
  Qaj_i : Int
  Qaj_j : Int
  Qaj_k : Int
  Qxj_i : Int
  Qxj_j : Int
  hA1 : 1 ≤ A
  hB1 : 1 ≤ B
  hC1 : 1 ≤ C'
  hD1 : 1 ≤ D
  hE1 : 1 ≤ E
  hH1 : 1 ≤ H
  hL1 : 1 ≤ L
  hM1 : 1 ≤ M
  hV1 : 1 ≤ V
  hW1 : 1 ≤ W
  hR1 : 1 ≤ R
  hS1 : 1 ≤ S'
  hY1 : 1 ≤ Y
  hZ1 : 1 ≤ Z
  hQak_i : 0 ≤ Qak_i
  hQak_j : 0 ≤ Qak_j
  hQak_k : 1 ≤ Qak_k
  hQaj_i : 0 ≤ Qaj_i
  hQaj_j : 1 ≤ Qaj_j
  hQaj_k : 0 ≤ Qaj_k
  hQxj_i : 0 ≤ Qxj_i
  hQxj_j : 1 ≤ Qxj_j
  hpx : p + x = A * a + B * i
  hpi : p + i = C' * j + D * k
  hpj : p + j = E * i + H * k
  hpk : p + k = L * x + M * j
  hqak : q + a = Qak_i * i + Qak_j * j + Qak_k * k
  hqaj : q + a = Qaj_i * i + Qaj_j * j + Qaj_k * k
  hqxj : q + x = Qxj_i * i + Qxj_j * j
  hqi : q + i = V * a + W * k
  hqj : q + j = R * a + S' * x
  hqk : q + k = Y * a + Z * x
  upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = a ∨ z = i
  upiOnly : ∀ z, S.Atom z → S.Uses (p + i) z → z = j ∨ z = k
  upjOnly : ∀ z, S.Atom z → S.Uses (p + j) z → z = i ∨ z = k
  upkOnly : ∀ z, S.Atom z → S.Uses (p + k) z → z = x ∨ z = j
  uqxOnly : ∀ z, S.Atom z → S.Uses (q + x) z → z = i ∨ z = j
  uqiOnly : ∀ z, S.Atom z → S.Uses (q + i) z → z = a ∨ z = k
  uqjOnly : ∀ z, S.Atom z → S.Uses (q + j) z → z = a ∨ z = x
  uqkOnly : ∀ z, S.Atom z → S.Uses (q + k) z → z = a ∨ z = x
  -- Either q+a has an i-word (S14-20) or q+x separates into pure powers i+j (S22)
  hqaIOrSplit :
    (∃ Qai_i Qai_j Qai_k : Int, 1 ≤ Qai_i ∧ 0 ≤ Qai_j ∧ 0 ≤ Qai_k ∧
      q + a = Qai_i * i + Qai_j * j + Qai_k * k) ∨
    (∃ Ti Uj : Int, 1 ≤ Ti ∧ 1 ≤ Uj ∧ q + x = Ti * i ∧ q + x = Uj * j)

/-- **E120-H (Family B: `S14–20, 22`)**: `K_i = ∅`, `A = 1`, `H = 1`, `M = 1`, `B = E = β_i`,
    `Y = R + 1`, `Z = S' - 1`, `L = m - 1`, `x + k = a + j`, and all 6 unified equations hold. -/
theorem schemaB_H125 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormBData125 S l g p q a x i j k m) :
    ¬ S.FullAt i ∧
    F.A = 1 ∧ F.H = 1 ∧ F.M = 1 ∧ F.Y = F.R + 1 ∧ F.Z = F.S' - 1 ∧
    F.L = (m : Int) - 1 ∧ F.B = F.E ∧ x + k = a + j ∧ 2 ≤ F.S' ∧
    (∃ βi : Nat, S.Critical i (βi + 1) ∧ F.B = (βi : Int)) ∧
    ∃ h : Int, 0 ≤ h ∧ (m : Int) = F.S' + h ∧ F.W = F.D + h ∧ F.R = F.V + h - 1 ∧
      F.C' = 1 + h ∧ (F.W + 1) * k = (F.S' - 1) * x + i + h * a := by
  have C := F.C
  have ⟨hA1, hB1, hC1, hD1, hE1, hH1, hL1, hM1, hV1, hW1, hR1, hS1, hY1, hZ1⟩ :=
    (⟨F.hA1, F.hB1, F.hC1, F.hD1, F.hE1, F.hH1, F.hL1, F.hM1, F.hV1, F.hW1,
      F.hR1, F.hS1, F.hY1, F.hZ1⟩ :
      1 ≤ F.A ∧ 1 ≤ F.B ∧ 1 ≤ F.C' ∧ 1 ≤ F.D ∧ 1 ≤ F.E ∧ 1 ≤ F.H ∧ 1 ≤ F.L ∧ 1 ≤ F.M ∧
      1 ≤ F.V ∧ 1 ≤ F.W ∧ 1 ≤ F.R ∧ 1 ≤ F.S' ∧ 1 ≤ F.Y ∧ 1 ≤ F.Z)
  have ⟨hQak_i, hQak_j, hQak_k, hQaj_i, hQaj_j, hQaj_k, hQxj_i, hQxj_j⟩ :=
    (⟨F.hQak_i, F.hQak_j, F.hQak_k, F.hQaj_i, F.hQaj_j, F.hQaj_k, F.hQxj_i, F.hQxj_j⟩ :
      0 ≤ F.Qak_i ∧ 0 ≤ F.Qak_j ∧ 1 ≤ F.Qak_k ∧ 0 ≤ F.Qaj_i ∧ 1 ≤ F.Qaj_j ∧ 0 ≤ F.Qaj_k ∧
      0 ≤ F.Qxj_i ∧ 1 ≤ F.Qxj_j)
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have hAm : p + a = (m : Int) * x := by rw [C.hA, multValue]
  have hLlt : F.L < (m : Int) := by
    have hMjPos : 0 < F.M * j := by
      have := Int.mul_le_mul_of_nonneg_right F.hM1 (by have := C.fr.hj.2.1; omega : (0 : Int) ≤ j)
      have := C.fr.hj.2.1; omega
    exact C.xCoeffLt C.fr.hj (by omega) (S.scaleMem C.fr.hj.1 (n := F.M) (by omega)) hMjPos
      F.hpk F.upkOnly (fun u => by rcases F.upkOnly a C.fr.ha u with h | h <;> omega)
  have hS'le : F.S' ≤ (m : Int) :=
    C.xCoeffLe C.fr.ha (by omega) (S.scaleMem C.fr.ha.1 (n := F.R) (by omega))
      (by rw [F.hqj]; omega) (fun z hz uz => (F.uqjOnly z hz uz).symm)
  have hZle : F.Z ≤ (m : Int) :=
    C.xCoeffLe C.fr.ha (by omega) (S.scaleMem C.fr.ha.1 (n := F.Y) (by omega))
      (by rw [F.hqk]; omega) (fun z hz uz => (F.uqkOnly z hz uz).symm)
  -- E95-B comparisons (1)-(6): Y = R + 1, A = 1, Z = S' - 1, H = 1
  have hRY : F.Y - 1 ≤ F.R := by
    by_cases h : F.Y - 1 ≤ F.R; exact h
    exfalso
    exact C.notMemF (ca := F.Y - F.R - 2) (cx := (m : Int) - F.S' + F.Z) (ci := F.Qak_i)
      (cj := 1 + F.Qak_j) (ck := F.Qak_k - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : S.F = -(q + j - j) + (q + a - a) + (p + a - a) + (q + k - k) := by
          have := C.pq; omega
        rw [F.hqj, F.hqak, hAm, F.hqk] at h1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
  have hYR : F.R ≤ F.Y := by
    by_cases h : F.R ≤ F.Y; exact h
    exfalso
    exact C.notMemF (ca := F.R - F.Y - 1) (cx := (m : Int) - F.Z - 1 + F.S') (ci := F.Qxj_i)
      (cj := F.Qxj_j - 1) (ck := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : S.F = -(q + k - k) + (q + x - x) + (p + a - a) + (q + j - j) := by
          have := C.pq; omega
        rw [F.hqk, F.hqxj, hAm, F.hqj] at h1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
  have hZS' : F.S' - 1 ≤ F.Z := by
    by_cases h : F.S' - 1 ≤ F.Z; exact h
    exfalso
    exact C.notMemF (ca := F.A + F.R - F.Y) (cx := F.S' - F.Z - 2) (ci := F.Qxj_i + F.B)
      (cj := F.Qxj_j - 1) (ck := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : S.F = -(q + k - k) + (q + x - x) + (p + x - x) + (q + j - j) := by
          have := C.pq; omega
        rw [F.hqk, F.hqxj, F.hpx, F.hqj] at h1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
  have hS'Z : F.Z + 1 ≤ F.S' := by
    by_cases h : F.Z + 1 ≤ F.S'; exact h
    exfalso
    exact C.notMemF (ca := F.V + F.Y - F.R) (cx := F.Z - F.S') (ci := F.E - 1)
      (cj := 0) (ck := F.W + F.H - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : S.F = -(q + j - j) + (q + i - i) + (p + j - j) + (q + k - k) := by
          have := C.pq; omega
        rw [F.hqj, F.hqi, F.hpj, F.hqk] at h1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul] at h1 ⊢; omega)
  have hZeq : F.Z = F.S' - 1 := by omega
  have hH1eq : F.H = 1 := by
    by_cases h : F.H = 1; exact h
    exfalso
    have npxK : ¬ S.Uses (p + x) k := fun u => by rcases F.upxOnly k C.fr.hk u with h1 | h1 <;> omega
    exact C.notUsesLin5 npxK (ca := F.Y - F.R) (cx := 0) (ci := F.E)
      (cj := 0) (ck := F.H - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : (p + x) - k = -(q + j - j) + (q + k - k) + (p + j - j) + x - k := by omega
        rw [F.hqj, F.hqk, F.hpj, hZeq] at h1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul] at h1 ⊢; omega)
  have hYge : F.A + F.R ≤ F.Y := by
    by_cases h : F.A + F.R ≤ F.Y; exact h
    exfalso
    exact C.notMemF (ca := F.A + F.R - F.Y - 1) (cx := 0) (ci := F.Qaj_i + F.B)
      (cj := F.Qaj_j - 1) (ck := 1 + F.Qaj_k)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : S.F = -(q + k - k) + (q + a - a) + (p + x - x) + (q + j - j) := by
          have := C.pq; omega
        rw [F.hqk, F.hqaj, F.hpx, F.hqj, hZeq] at h1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul] at h1 ⊢; omega)
  have hAeq : F.A = 1 := by omega
  have hYeq : F.Y = F.R + 1 := by omega
  have hxk : x + k = a + j := by
    have h1 : (q + k) + j = (q + j) + k := by omega
    rw [F.hqk, F.hqj, hYeq, hZeq] at h1
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1; omega
  have hBE : F.B = F.E := by
    have h1 : (p + x) + j = (p + j) + x := by omega
    rw [F.hpx, F.hpj, hAeq, hH1eq, Int.one_mul, Int.one_mul] at h1
    have hBi : (F.B - F.E) * i = 0 := by rw [Int.sub_mul]; omega
    by_cases h : F.B = F.E; exact h
    exfalso
    rcases Int.mul_eq_zero.mp hBi with h0 | hi0
    · omega
    · have := C.fr.hi.2.1; omega
  have hShort : ((m : Int) - 1 - F.L) * x = (F.M - 1) * j := by
    have h1 : (p + a) + k = (p + k) + a := by omega
    rw [hAm, F.hpk] at h1
    simp only [Int.sub_mul, Int.one_mul]; omega
  have hSgl : S.Single (((m : Int) - 1 - F.L) * x) x := by
    have lt : ((m : Int) - 1 - F.L).toNat < m + 1 := by omega
    have eq : mult x ((m : Int) - 1 - F.L).toNat = ((m : Int) - 1 - F.L) * x := by
      rw [multValue, show (((m : Int) - 1 - F.L).toNat : Int) = (m : Int) - 1 - F.L by omega]
    rw [← eq]; exact S.shortSingle C.critX lt
  have hMeq : F.M = 1 := by
    by_cases h : F.M = 1; exact h
    exfalso
    have uj : S.Uses (((m : Int) - 1 - F.L) * x) j :=
      S.usesOfScale124 C.fr.hj (c := F.M - 1) (by omega) S.zero (by omega)
    exact xj (hSgl j C.fr.hj uj).symm
  have hLeq : F.L = (m : Int) - 1 := by
    rw [hMeq] at hShort; simp at hShort
    by_cases h : (m : Int) - 1 - F.L = 0; omega
    exfalso
    have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ (m : Int) - 1 - F.L)
      (by have := C.fr.hx.2.1; omega : (0 : Int) ≤ x)
    have := C.fr.hx.2.1; omega
  -- (B + 1) * i = (C' + 1) * j + (D - 1) * k ⇒ β_i = B and K_i = ∅
  have hBiEq : (F.B + 1) * i = (F.C' + 1) * j + (F.D - 1) * k := by
    have h1 : (p + i) + j = (p + j) + i := by omega
    rw [F.hpi, F.hpj, ← hBE, hH1eq, Int.one_mul] at h1
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul]; omega
  obtain ⟨βi, _, ci⟩ := S.critExistsNat124 C.fr.hi C.fr.hj (Ne.symm ij)
  have hBge : ((βi + 1 : Nat) : Int) ≤ F.B + 1 := by
    have uj : S.Uses ((F.B + 1) * i) j :=
      S.usesOfScale124 C.fr.hj (c := F.C' + 1) (by omega)
        (S.scaleMem C.fr.hk.1 (n := F.D - 1) (by omega)) hBiEq
    exact S.critGeOfUses124 C.fr.hi C.fr.hj (Ne.symm ij) ci (by omega) uj
  have hBle : F.B ≤ (βi : Int) := by
    by_cases hgt : ((βi + 1 : Nat) : Int) ≤ F.B
    · exfalso
      obtain ⟨y, hy, yne, uy⟩ := S.critUsesOther124 C.fr.hi ci
      have hpx' : p + x = F.B * i + a := by rw [F.hpx, hAeq, Int.one_mul]; omega
      have hpj' : p + j = F.B * i + k := by rw [F.hpj, ← hBE, hH1eq, Int.one_mul]
      have u1 := S.critSubUses124 C.fr.hi hgt C.fr.ha.1 hpx' uy
      have u2 := S.critSubUses124 C.fr.hi hgt C.fr.hk.1 hpj' uy
      rcases F.upxOnly y hy u1 with hya | hyi
      · rw [hya] at u2; rcases F.upjOnly a C.fr.ha u2 with h1 | h1 <;> omega
      · exact yne hyi
    · omega
  have hBeq : F.B = (βi : Int) := by omega
  have nKi : ¬ S.FullAt i := by
    have hpx' : p + x = F.B * i + a := by rw [F.hpx, hAeq, Int.one_mul]; omega
    have hpj' : p + j = F.B * i + k := by rw [F.hpj, ← hBE, hH1eq, Int.one_mul]
    refine S.twoDisjointNoFull125 C.fr.hi ci (by omega : (βi : Int) ≤ F.B)
      C.fr.ha.1 C.fr.ha.2.1 hpx' (by omega : (βi : Int) ≤ F.B) C.fr.hk.1 C.fr.hk.2.1 hpj' ?_
    intro z hz u1 u2
    rcases F.upxOnly z hz u1 with h1 | h1
    · rw [h1] at u2; rcases F.upjOnly a C.fr.ha u2 with h2 | h2 <;> omega
    · exact h1
  -- V ≤ R + 1 (Case 1: q+a has i-word; Case 2: S22 q+x separates into i+j)
  have npiA : ¬ S.Uses (p + i) a := fun u => by rcases F.upiOnly a C.fr.ha u with h | h <;> omega
  have hδ : F.V ≤ F.R + 1 := by
    rcases F.hqaIOrSplit with ⟨Qai_i, Qai_j, Qai_k, hi1, hj0, hk0, hqai⟩ | ⟨Ti, Uj, hTi, hUj, hqxi, hqxj'⟩
    · by_cases h : F.V ≤ F.R + 1; exact h
      exfalso
      exact C.notMemF (ca := F.V - F.R - 2) (cx := (m : Int) - F.S') (ci := Qai_i - 1)
        (cj := 1 + Qai_j) (ck := Qai_k + F.W)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by
          have h1 : S.F = -(q + j - j) + (q + a - a) + (p + a - a) + (q + i - i) := by
            have := C.pq; omega
          rw [F.hqj, hqai, hAm, F.hqi] at h1
          simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
    · -- S22: q+x = Ti*i = Uj*j ⇒ U(C_i) ⊆ {i, j} ⇒ D = 1 ⇒ V ≤ R + 1
      have uqxJ : S.Uses (q + x) j := S.usesOfScale124 C.fr.hj hUj S.zero (by omega)
      have hTge := S.critGeOfUses124 C.fr.hi C.fr.hj (Ne.symm ij) ci (by omega) (hqxi ▸ uqxJ)
      have onlyCi : ∀ z, S.Atom z → S.Uses (mult i (βi + 1)) z → z = i ∨ z = j := fun z hz uz =>
        F.uqxOnly z hz (S.critSubUses124 C.fr.hi hTge S.zero (by omega) uz)
      have hD1eq : F.D = 1 := by
        by_cases h : F.D = 1; exact h
        exfalso
        have uk : S.Uses (mult i (βi + 1)) k := by
          have eq : mult i (βi + 1) = (F.B + 1) * i := by
            rw [multValue i (βi + 1), Int.natCast_add, Int.natCast_one, ← hBeq]
          rw [eq]
          exact S.usesOfScale124 C.fr.hk (c := F.D - 1) (by omega)
            (S.scaleMem C.fr.hj.1 (n := F.C' + 1) (by omega)) (by omega)
        rcases onlyCi k C.fr.hk uk with h1 | h1 <;> omega
      by_cases h : F.V ≤ F.R + 1; exact h
      exfalso
      have hpk' : p + k = ((m : Int) - 1) * x + 1 * j := by rw [F.hpk, hLeq, hMeq]
      have hDiff : (F.R + 1 - F.V) * a + (F.C' - 1) * j = ((m : Int) - F.S') * x + (F.W - 1) * k := by
        have h1 : (p + a) + (q + i) + j = (p + i) + (q + j) + a := by omega
        rw [hAm, F.hqi, F.hpi, F.hqj, hD1eq] at h1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega
      have hCj : (F.C' - 1) * j = (F.V - F.R - 1) * a + ((m : Int) - F.S') * x + (F.W - 1) * k := by
        simp only [Int.sub_mul, Int.add_mul] at hDiff ⊢; omega
      have uA : S.Uses (p + i) a :=
        S.usesOfScale124 C.fr.ha (c := F.V - F.R - 1) (by omega)
          (S.add (S.add (S.scaleMem C.fr.hx.1 (n := (m : Int) - F.S') (by omega))
            (S.scaleMem C.fr.hk.1 (n := F.W - 1) (by omega)))
            (S.add C.fr.hj.1 C.fr.hk.1)) (by
              rw [F.hpi, hD1eq, Int.one_mul]
              simp only [Int.sub_mul, Int.one_mul] at hCj ⊢; omega)
      exact npiA uA
  have hpk' : p + k = ((m : Int) - 1) * x + 1 * j := by rw [F.hpk, hLeq, hMeq]
  have hxk' : x + k = a + 1 * j := by rw [Int.one_mul]; exact hxk
  have nqiJ : ¬ S.Uses (q + i) j := fun u => by rcases F.uqiOnly j C.fr.hj u with h | h <;> omega
  obtain ⟨h, hh0, hmS, hWD, hRV, hCeq, hWk⟩ :=
    S.commonElim125 C (M := 1) (by omega) F.hC1 F.hD1 F.hV1 F.hW1 F.hR1 F.hS1 hS'le
      hxk' hpk' F.hpi F.hqi F.hqj npiA nqiJ hδ
  rw [Int.mul_one] at hCeq
  simp only [Int.sub_self, Int.zero_mul, Int.add_zero] at hWk
  exact ⟨nKi, hAeq, hH1eq, hMeq, hYeq, hZeq, hLeq, hBE, hxk, by omega,
    ⟨βi, ci, hBeq⟩, h, hh0, hmS, hWD, hRV, hCeq, hWk⟩

/-! ## Family C (`S23, 25–26, 27–31`, 8 forms, renamed `(I, J, K) ↦ (i, k, j)`) -/

/-- Common data for Family C (`S23, 25–26, 27–31`, after renaming `(I, J, K)` to `(i, k, j)`). -/
structure FormCData125 (S : NS) (l g : List Int) (p q a x i j k : Int) (m : Nat) where
  C : S.SingleCell125 l g p q a x i j k m
  A : Int
  B : Int
  C' : Int
  D : Int
  L : Int
  M : Int
  N : Int
  O : Int
  T : Int
  U : Int
  V : Int
  W : Int
  R : Int
  S' : Int
  Y : Int
  Z : Int
  hA1 : 1 ≤ A
  hB1 : 1 ≤ B
  hC1 : 1 ≤ C'
  hD1 : 1 ≤ D
  hL1 : 1 ≤ L
  hM1 : 1 ≤ M
  hN1 : 1 ≤ N
  hO1 : 1 ≤ O
  hT1 : 1 ≤ T
  hU1 : 1 ≤ U
  hV1 : 1 ≤ V
  hW1 : 1 ≤ W
  hR1 : 1 ≤ R
  hS1 : 1 ≤ S'
  hY1 : 1 ≤ Y
  hZ1 : 1 ≤ Z
  upxK : S.Uses (p + x) k
  hpi : p + i = C' * j + D * k
  hpj : p + j = A * a + B * i
  hpk : p + k = L * x + M * j
  hqa : q + a = N * i + O * k
  hqx : q + x = T * i + U * j
  hqi : q + i = V * a + W * k
  hqj : q + j = R * a + S' * x
  hqk : q + k = Y * a + Z * j
  upiOnly : ∀ z, S.Atom z → S.Uses (p + i) z → z = j ∨ z = k
  upkOnly : ∀ z, S.Atom z → S.Uses (p + k) z → z = x ∨ z = j
  uqaOnly : ∀ z, S.Atom z → S.Uses (q + a) z → z = i ∨ z = k
  uqxOnly : ∀ z, S.Atom z → S.Uses (q + x) z → z = i ∨ z = j
  nqiJ : ¬ S.Uses (q + i) j
  uqjOnly : ∀ z, S.Atom z → S.Uses (q + j) z → z = a ∨ z = x
  nqkX : ¬ S.Uses (q + k) x

/-- **E120-H (Family C: `S23, 25–26, 27–31`)**: `K_i = ∅`, `S' = 1`, `2 ≤ M`, `O = 1`,
    `L = m - 1`, `M = U`, `x + k = a + M * j`, and all 6 unified equations hold. -/
theorem schemaC_H125 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormCData125 S l g p q a x i j k m) :
    ¬ S.FullAt i ∧ F.S' = 1 ∧ 2 ≤ F.M ∧ F.O = 1 ∧ F.L = (m : Int) - 1 ∧ F.M = F.U ∧
    x + k = a + F.M * j ∧
    (∃ βi : Nat, S.Critical i (βi + 1) ∧ F.N = (βi : Int) ∧ F.T = F.N) ∧
    ∃ h : Int, 0 ≤ h ∧ (m : Int) = 1 + h ∧ F.W = F.D + h ∧ F.R = F.V + h - 1 ∧
      F.C' = 1 + h * F.M ∧ (F.W + 1) * k = i + h * a + (F.M - 1) * j := by
  have C := F.C
  have ⟨hA1, hB1, hC1, hD1, hL1, hM1, hN1, hO1, hT1, hU1, hV1, hW1, hR1, hS1, hY1, hZ1⟩ :=
    (⟨F.hA1, F.hB1, F.hC1, F.hD1, F.hL1, F.hM1, F.hN1, F.hO1, F.hT1, F.hU1,
      F.hV1, F.hW1, F.hR1, F.hS1, F.hY1, F.hZ1⟩ :
      1 ≤ F.A ∧ 1 ≤ F.B ∧ 1 ≤ F.C' ∧ 1 ≤ F.D ∧ 1 ≤ F.L ∧ 1 ≤ F.M ∧ 1 ≤ F.N ∧ 1 ≤ F.O ∧
      1 ≤ F.T ∧ 1 ≤ F.U ∧ 1 ≤ F.V ∧ 1 ≤ F.W ∧ 1 ≤ F.R ∧ 1 ≤ F.S' ∧ 1 ≤ F.Y ∧ 1 ≤ F.Z)
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have hAm : p + a = (m : Int) * x := by rw [C.hA, multValue]
  have hLlt : F.L < (m : Int) := by
    have hMjPos : 0 < F.M * j := by
      have := Int.mul_le_mul_of_nonneg_right F.hM1 (by have := C.fr.hj.2.1; omega : (0 : Int) ≤ j)
      have := C.fr.hj.2.1; omega
    exact C.xCoeffLt C.fr.hj (by omega) (S.scaleMem C.fr.hj.1 (n := F.M) (by omega)) hMjPos
      F.hpk F.upkOnly (fun u => by rcases F.upkOnly a C.fr.ha u with h | h <;> omega)
  have hS'le : F.S' ≤ (m : Int) :=
    C.xCoeffLe C.fr.ha (by omega) (S.scaleMem C.fr.ha.1 (n := F.R) (by omega))
      (by rw [F.hqj]; omega) (fun z hz uz => (F.uqjOnly z hz uz).symm)
  -- 1. M > Z from -P_k + P_a + P_x + Q_k = F (using Uses (p+x) k)
  have hMZ : F.Z < F.M := by
    by_cases h : F.Z < F.M; exact h
    exfalso
    have hm : S.mem (((F.Y - 1) * a + ((m : Int) - F.L - 1) * x + (F.Z - F.M) * j) + (k + (p + x - k))) :=
      S.add (S.add (S.add (S.scaleMem C.fr.ha.1 (n := F.Y - 1) (by omega))
        (S.scaleMem C.fr.hx.1 (n := (m : Int) - F.L - 1) (by omega)))
        (S.scaleMem C.fr.hj.1 (n := F.Z - F.M) (by omega))) (S.add C.fr.hk.1 F.upxK)
    exact S.gap (S.via hm (by
      have h1 : S.F = -(p + k - k) + (p + a - a) + (p + x - x) + (q + k - k) := by
        have := C.pq; omega
      rw [F.hpk, hAm, F.hqk] at h1
      simp only [Int.sub_mul, Int.one_mul] at h1 ⊢; omega))
  -- 2. M ≥ U from -P_k + P_a + P_j + Q_x = F
  have hMU : F.U ≤ F.M := by
    by_cases h : F.U ≤ F.M; exact h
    exfalso
    exact C.notMemF (ca := F.A - 1) (cx := (m : Int) - F.L - 1) (ci := F.B + F.T)
      (cj := F.U - F.M - 1) (ck := 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : S.F = -(p + k - k) + (p + a - a) + (p + j - j) + (q + x - x) := by
          have := C.pq; omega
        rw [F.hpk, hAm, F.hpj, F.hqx] at h1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
  -- 3. T ≥ N from -Q_x + Q_a + P_k + a - i = p + a - i
  have hTN : F.N ≤ F.T := by
    by_cases h : F.N ≤ F.T; exact h
    exfalso
    have npaI : ¬ S.Uses (p + a) i := fun u => xi (C.cell.2.2 i C.fr.hi u).symm
    exact C.notUsesLin5 npaI (ca := 0) (cx := F.L + 1) (ci := F.N - F.T - 1)
      (cj := F.M - F.U) (ck := F.O - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : (p + a) - i = -(q + x - x) + (q + a - a) + (p + k - k) + a - i := by omega
        rw [F.hqx, F.hqa, F.hpk] at h1
        simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul] at h1 ⊢; omega)
  -- 4. O ≤ W (contradiction if O > W from -Q_i + Q_a + P_j + Q_k = F and -Q_k + Q_a + P_k + Q_i = F)
  have hOW : F.O ≤ F.W := by
    by_cases hgt : F.W < F.O
    · exfalso
      have hVge : F.A + F.Y ≤ F.V := by
        by_cases h : F.A + F.Y ≤ F.V; exact h
        exfalso
        exact C.notMemF (ca := F.A + F.Y - F.V - 1) (cx := 0) (ci := 1 + F.N + F.B)
          (cj := F.Z - 1) (ck := F.O - F.W - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by
            have h1 : S.F = -(q + i - i) + (q + a - a) + (p + j - j) + (q + k - k) := by
              have := C.pq; omega
            rw [F.hqi, F.hqa, F.hpj, F.hqk] at h1
            simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul] at h1 ⊢; omega)
      exact C.notMemF (ca := F.V - F.Y - 1) (cx := F.L) (ci := F.N - 1)
        (cj := F.M - F.Z) (ck := F.O + F.W)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by
          have h1 : S.F = -(q + k - k) + (q + a - a) + (p + k - k) + (q + i - i) := by
            have := C.pq; omega
          rw [F.hqk, F.hqa, F.hpk, F.hqi] at h1
          simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
    · omega
  obtain ⟨nKi, βi, ci, hNeq, hTeq, hOeq, hLeq, hMUeq, hxk, _⟩ :=
    lockAC125 C F.hL1 hLlt F.hM1 F.hN1 F.hO1 F.hU1 F.hV1 hMU hTN hOW
      F.hpk F.hqa F.hqx F.hqi F.uqaOnly F.uqxOnly
  -- 5. V ≤ R + 1 from -Q_j + Q_a + P_a + Q_i = F
  have hδ : F.V ≤ F.R + 1 := by
    by_cases h : F.V ≤ F.R + 1; exact h
    exfalso
    exact C.notMemF (ca := F.V - F.R - 2) (cx := (m : Int) - F.S') (ci := F.N - 1)
      (cj := 1) (ck := F.O + F.W)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have h1 : S.F = -(q + j - j) + (q + a - a) + (p + a - a) + (q + i - i) := by
          have := C.pq; omega
        rw [F.hqj, F.hqa, hAm, F.hqi] at h1
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢; omega)
  have hpk' : p + k = ((m : Int) - 1) * x + F.M * j := by rw [← hLeq]; exact F.hpk
  have npiA : ¬ S.Uses (p + i) a := fun u => by rcases F.upiOnly a C.fr.ha u with h | h <;> omega
  obtain ⟨h, hh0, hmS, hWD, hRV, hCeq, hWk⟩ :=
    S.commonElim125 C F.hM1 F.hC1 F.hD1 F.hV1 F.hW1 F.hR1 F.hS1 hS'le
      hxk hpk' F.hpi F.hqi F.hqj npiA F.nqiJ hδ
  -- 6. S' = 1 since q + k = (R + 1) * a + (S' - 1) * x + (M - 1) * j and ¬Uses (q + k) x
  have hS1eq : F.S' = 1 := by
    by_cases h1 : F.S' = 1; exact h1
    exfalso
    have hqkAlt : q + k = (F.R + 1) * a + (F.S' - 1) * x + (F.M - 1) * j := by
      have eq1 : (q + k) + j = (q + j) + k := by omega
      rw [F.hqj] at eq1
      simp only [Int.add_mul, Int.sub_mul, Int.one_mul]; omega
    exact F.nqkX (S.usesOfScale124 C.fr.hx (c := F.S' - 1) (by omega)
      (S.add (S.scaleMem C.fr.ha.1 (n := F.R + 1) (by omega))
        (S.scaleMem C.fr.hj.1 (n := F.M - 1) (by omega))) (by omega))
  rw [hS1eq] at hmS hWk
  simp only [Int.sub_self, Int.zero_mul, Int.zero_add] at hWk
  exact ⟨nKi, hS1eq, by omega, hOeq, hLeq, hMUeq, hxk, ⟨βi, ci, hNeq, hTeq⟩,
    h, hh0, hmS, hWD, hRV, hCeq, hWk⟩

end
end P20.NS
