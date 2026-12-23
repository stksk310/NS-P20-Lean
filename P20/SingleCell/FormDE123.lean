module

public import P20.SingleCell.Schema125

@[expose] public section

/-!
# E123A FormDE123: E95-D (S11, S12, S13) and E95-E (S32)

Lean version of `E95/proofs/four.md`.  For the residual selections `S11–13` (Family D) and
`S32` (Family E) of E88 global, the single-cell colour forces column `i` to be empty.
Only the standard axioms are used.
-/
namespace P20.NS
noncomputable section
open Classical
variable {S : NS}
set_option maxHeartbeats 1000000

theorem posMul123 {y c : Int} (hy : S.Atom y) (h : 1 ≤ c) : 0 < c * y := by
  have := Int.mul_le_mul_of_nonneg_right h (by have := hy.2.1; omega : (0 : Int) ≤ y)
  have := hy.2.1; omega

/-- `β y` (with `C_y = (β+1) y`) does not use any other atom. -/
theorem critNotUses123 {y z : Int} {β : Nat} (hy : S.Atom y) (hz : S.Atom z) (ne : z ≠ y)
    (c : S.Critical y (β + 1)) : ¬ S.mem ((β : Int) * y - z) := fun h => by
  have := S.critGeOfUses124 hy hz ne c (by omega) h
  omega

/-- Data of E95-D (`S11, S12, S13`). -/
structure FormDData123 (S : NS) (l g : List Int) (p q a x i j k : Int) (m : Nat) where
  C : S.SingleCell125 l g p q a x i j k m
  A : Int
  B : Int
  C' : Int
  D : Int
  L : Int
  M : Int
  N : Int
  E : Int
  H : Int
  O : Int
  Pk : Int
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
  hE1 : 1 ≤ E
  hH1 : 1 ≤ H
  hO0 : 0 ≤ O
  hP1 : 1 ≤ Pk
  hT0 : 0 ≤ T
  hU1 : 1 ≤ U
  hV1 : 1 ≤ V
  hW1 : 1 ≤ W
  hR1 : 1 ≤ R
  hS1 : 1 ≤ S'
  hY1 : 1 ≤ Y
  hZ1 : 1 ≤ Z
  hpx : p + x = A * a + B * i
  hpi : p + i = C' * j + D * k
  hpj : p + j = L * a + M * x + N * k
  hpk : p + k = E * i + H * j
  hqa : q + a = O * i + Pk * k
  hqx : q + x = T * i + U * k
  hqi : q + i = V * a + W * j
  hqj : q + j = R * a + S' * x
  hqk : q + k = Y * a + Z * x
  upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = a ∨ z = i
  upkOnly : ∀ z, S.Atom z → S.Uses (p + k) z → z = i ∨ z = j
  uqaOnly : ∀ z, S.Atom z → S.Uses (q + a) z → z = i ∨ z = k
  uqjOnly : ∀ z, S.Atom z → S.Uses (q + j) z → z = a ∨ z = x

/-- **E95-D**: the forms `S11–13` force column `i` to be empty. -/
theorem noFormD123 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormDData123 S l g p q a x i j k m) : ¬ S.FullAt i := by
  intro full
  have C := F.C
  have fr := C.fr
  have ⟨hA1, hB1, hC1, hD1, hL1, hM1, hN1, hE1, hH1, hO0, hP1, hT0, hU1, hV1, hW1, hR1, hS1,
    hY1, hZ1⟩ := (⟨F.hA1, F.hB1, F.hC1, F.hD1, F.hL1, F.hM1, F.hN1, F.hE1, F.hH1, F.hO0, F.hP1,
      F.hT0, F.hU1, F.hV1, F.hW1, F.hR1, F.hS1, F.hY1, F.hZ1⟩ :
      1 ≤ F.A ∧ 1 ≤ F.B ∧ 1 ≤ F.C' ∧ 1 ≤ F.D ∧ 1 ≤ F.L ∧ 1 ≤ F.M ∧ 1 ≤ F.N ∧ 1 ≤ F.E ∧
      1 ≤ F.H ∧ 0 ≤ F.O ∧ 1 ≤ F.Pk ∧ 0 ≤ F.T ∧ 1 ≤ F.U ∧ 1 ≤ F.V ∧ 1 ≤ F.W ∧ 1 ≤ F.R ∧
      1 ≤ F.S' ∧ 1 ≤ F.Y ∧ 1 ≤ F.Z)
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have hpx := F.hpx; have hpi := F.hpi; have hpj := F.hpj; have hpk := F.hpk
  have hqa := F.hqa; have hqx := F.hqx; have hqi := F.hqi; have hqj := F.hqj; have hqk := F.hqk
  have pq := C.pq
  have hAm : p + a = (m : Int) * x := by rw [C.hA, multValue]
  obtain ⟨βi, _, ci⟩ := S.critExistsNat124 fr.hi fr.ha ai
  have nDk := critNotUses123 fr.hi fr.hk (Ne.symm ik) ci
  -- S' ≤ m
  have hSm : F.S' ≤ (m : Int) :=
    C.xCoeffLe (y := a) fr.ha (by omega) (S.scaleMem fr.ha.1 (n := F.R) (by omega))
      (by rw [hqj]; omega) (fun z hz u => (F.uqjOnly z hz u).symm)
  -- (1) R ≥ Y - 1
  have f1 : F.Y - 1 ≤ F.R := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.Y - F.R - 2) (cx := F.Z + (m : Int) - F.S') (ci := F.O) (cj := 1)
      (ck := F.Pk - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  -- (2) Z > S'
  have f2 : F.S' < F.Z := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.V + F.R - F.Y) (cx := F.S' - F.Z) (ci := F.E - 1)
      (cj := F.W + F.H - 1) (ck := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul]) <;> omega)
  -- (3) R ≥ A + Y
  have f3 : F.A + F.Y ≤ F.R := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.A + F.Y - F.R - 1) (cx := F.Z - F.S' - 1) (ci := F.O + F.B)
      (cj := 1) (ck := F.Pk - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  -- (4) B ≥ E
  have f4 : F.E ≤ F.B := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.R - F.A) (cx := 1 + F.S') (ci := F.E - F.B - 1)
      (cj := F.C' + F.H - 1) (ck := F.D - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  -- (5) E < β_i (E95-MX, else column i is empty)
  have f5 : F.E < (βi : Int) := by
    refine Classical.byContradiction fun h => ?_
    refine S.twoDisjointNoFull125 fr.hi ci (v1 := p + x) (v2 := p + k) (c1 := F.B) (c2 := F.E)
      (u1 := F.A * a) (u2 := F.H * j) (by omega) (S.scaleMem fr.ha.1 (by omega))
      (posMul123 fr.ha hA1) (by omega) (by omega) (S.scaleMem fr.hj.1 (by omega))
      (posMul123 fr.hj hH1) (by omega) ?_ full
    intro z hz u1 u2
    rcases F.upxOnly z hz u1 with h1 | h1
    · subst z; rcases F.upkOnly a hz u2 with h2 | h2 <;> omega
    · exact h1
  -- (6) H > C'
  have f6 : F.C' < F.H := by
    refine Classical.byContradiction fun h => ?_
    exact nDk (by
      have e : (βi : Int) * i - k = 0 * a + 0 * x + ((βi : Int) - F.E - 1) * i + (F.C' - F.H) * j
          + F.D * k := by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul]) <;> omega
      rw [e]; exact C.memLin5 (by omega) (by omega) (by omega) (by omega) (by omega))
  -- (7) D ≥ P  (j is not usable by q + a)
  have f7 : F.Pk ≤ F.D := by
    refine Classical.byContradiction fun h => ?_
    have nu : ¬ S.Uses (q + a) j := fun u => by rcases F.uqaOnly j fr.hj u with h | h <;> omega
    exact C.notUsesLin5 nu (ca := 0) (cx := 0) (ci := 1 + F.E + F.O) (cj := F.H - F.C' - 1)
      (ck := F.Pk - F.D - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul]) <;> omega)
  -- (8) O ≥ T
  have f8 : F.T ≤ F.O := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := 1 + F.R) (cx := F.S' - 1) (ci := F.T - F.O - 1) (cj := F.C' - 1)
      (ck := F.U + F.D - F.Pk) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  -- (9) U > P
  have f9 : F.Pk < F.U := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.A + F.V - 1) (cx := 0) (ci := F.O + F.B - F.T - 1) (cj := F.W)
      (ck := F.Pk - F.U) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul]) <;> omega)
  -- (10) O > T
  have f10 : F.T < F.O := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.Y) (cx := (m : Int) - 1 + F.Z) (ci := F.T - F.O) (cj := 0)
      (ck := F.U - F.Pk - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul]) <;> omega)
  -- (11) U ≥ P + D
  have f11 : F.Pk + F.D ≤ F.U := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.Y - 1) (cx := 1 + F.Z) (ci := F.O - F.T - 1) (cj := F.C')
      (ck := F.Pk + F.D - F.U - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  -- final: -P_i + P_j + P_k + Q_x is a representation of F
  exact C.notMemF (ca := F.L) (cx := F.M - 1) (ci := F.E + F.T + 1) (cj := F.H - F.C' - 1)
    (ck := F.N + F.U - F.D - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)

/-- Every element of `S` is a non-negative word in the five atoms of a frame. -/
theorem word5_123 {a x i j k v : Int} (fr : S.Frame a x i j k) (hv : S.mem v) :
    ∃ ca cx ci cj ck : Int, 0 ≤ ca ∧ 0 ≤ cx ∧ 0 ≤ ci ∧ 0 ≤ cj ∧ 0 ≤ ck ∧
      v = ca * a + cx * x + ci * i + cj * j + ck * k := by
  obtain ⟨w, hw, e⟩ := S.factor hv
  have key : ∀ w : List Int, (∀ y ∈ w, S.Atom y) → ∃ ca cx ci cj ck : Int, 0 ≤ ca ∧ 0 ≤ cx ∧
      0 ≤ ci ∧ 0 ≤ cj ∧ 0 ≤ ck ∧ w.sum = ca * a + cx * x + ci * i + cj * j + ck * k := by
    intro w
    induction w with
    | nil => intro _; exact ⟨0, 0, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, by simp⟩
    | cons y w ih =>
      intro h
      obtain ⟨ca, cx, ci, cj, ck, h1, h2, h3, h4, h5, e⟩ := ih (fun z hz => h z (by simp [hz]))
      rw [List.sum_cons, e]
      rcases fr.gen y (h y (by simp)) with rfl|rfl|rfl|rfl|rfl
      · exact ⟨ca, cx, ci + 1, cj, ck, h1, h2, by omega, h4, h5, by simp only [Int.add_mul, Int.one_mul]; omega⟩
      · exact ⟨ca + 1, cx, ci, cj, ck, by omega, h2, h3, h4, h5, by simp only [Int.add_mul, Int.one_mul]; omega⟩
      · exact ⟨ca, cx + 1, ci, cj, ck, h1, by omega, h3, h4, h5, by simp only [Int.add_mul, Int.one_mul]; omega⟩
      · exact ⟨ca, cx, ci, cj + 1, ck, h1, h2, h3, by omega, h5, by simp only [Int.add_mul, Int.one_mul]; omega⟩
      · exact ⟨ca, cx, ci, cj, ck + 1, h1, h2, h3, h4, by omega, by simp only [Int.add_mul, Int.one_mul]; omega⟩
  obtain ⟨ca, cx, ci, cj, ck, h1, h2, h3, h4, h5, e'⟩ := key w hw
  exact ⟨ca, cx, ci, cj, ck, h1, h2, h3, h4, h5, by omega⟩

/-- Data of E95-E (`S32`). -/
structure FormEData123 (S : NS) (l g : List Int) (p q a x i j k : Int) (m : Nat) where
  C : S.SingleCell125 l g p q a x i j k m
  A : Int
  B : Int
  C' : Int
  D : Int
  L : Int
  M : Int
  E : Int
  H : Int
  R : Int
  N : Int
  O : Int
  T : Int
  U : Int
  V : Int
  W : Int
  Y : Int
  Z : Int
  Pa : Int
  S' : Int
  hA1 : 1 ≤ A
  hB1 : 1 ≤ B
  hC1 : 1 ≤ C'
  hD1 : 1 ≤ D
  hL1 : 1 ≤ L
  hM1 : 1 ≤ M
  hE1 : 1 ≤ E
  hH1 : 1 ≤ H
  hR1 : 1 ≤ R
  hN1 : 1 ≤ N
  hO1 : 1 ≤ O
  hT1 : 1 ≤ T
  hU1 : 1 ≤ U
  hV1 : 1 ≤ V
  hW1 : 1 ≤ W
  hY1 : 1 ≤ Y
  hZ1 : 1 ≤ Z
  hP1 : 1 ≤ Pa
  hS1 : 1 ≤ S'
  hpx : p + x = A * i + B * j
  hpi : p + i = C' * j + D * k
  hpj : p + j = L * x + M * k
  hpk : p + k = E * a + H * i
  hqa : q + a = R * x + N * i + O * j
  hqx : q + x = T * i + U * k
  hqi : q + i = V * a + W * j
  hqj : q + j = Y * a + Z * k
  hqk : q + k = Pa * a + S' * x
  upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = i ∨ z = j
  upjOnly : ∀ z, S.Atom z → S.Uses (p + j) z → z = x ∨ z = k

/-- **E95-E**: the form `S32` forces column `i` to be empty. -/
theorem noFormE123 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormEData123 S l g p q a x i j k m) : ¬ S.FullAt i := by
  intro full
  have C := F.C
  have fr := C.fr
  have ⟨hA1, hB1, hC1, hD1, hL1, hM1, hE1, hH1, hR1, hN1, hO1, hT1, hU1, hV1, hW1, hY1, hZ1,
    hP1, hS1⟩ := (⟨F.hA1, F.hB1, F.hC1, F.hD1, F.hL1, F.hM1, F.hE1, F.hH1, F.hR1, F.hN1, F.hO1,
      F.hT1, F.hU1, F.hV1, F.hW1, F.hY1, F.hZ1, F.hP1, F.hS1⟩ :
      1 ≤ F.A ∧ 1 ≤ F.B ∧ 1 ≤ F.C' ∧ 1 ≤ F.D ∧ 1 ≤ F.L ∧ 1 ≤ F.M ∧ 1 ≤ F.E ∧ 1 ≤ F.H ∧
      1 ≤ F.R ∧ 1 ≤ F.N ∧ 1 ≤ F.O ∧ 1 ≤ F.T ∧ 1 ≤ F.U ∧ 1 ≤ F.V ∧ 1 ≤ F.W ∧ 1 ≤ F.Y ∧
      1 ≤ F.Z ∧ 1 ≤ F.Pa ∧ 1 ≤ F.S')
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have hpx := F.hpx; have hpi := F.hpi; have hpj := F.hpj; have hpk := F.hpk
  have hqa := F.hqa; have hqx := F.hqx; have hqi := F.hqi; have hqj := F.hqj; have hqk := F.hqk
  have pq := C.pq
  have hAm : p + a = (m : Int) * x := by rw [C.hA, multValue]
  obtain ⟨βi, _, ci⟩ := S.critExistsNat124 fr.hi fr.ha ai
  have nDk := critNotUses123 fr.hi fr.hk (Ne.symm ik) ci
  have nDx := critNotUses123 fr.hi fr.hx xi ci
  -- L < m (p + j avoids a)
  have hLm : F.L < (m : Int) :=
    C.xCoeffLt (y := k) fr.hk (by omega) (S.scaleMem fr.hk.1 (n := F.M) (by omega))
      (posMul123 fr.hk hM1) (by rw [hpj]) F.upjOnly
      (fun u => by rcases F.upjOnly a fr.ha u with h | h <;> omega)
  -- R < m (else q = p + (element of S))
  have hRm : F.R < (m : Int) := by
    refine Classical.byContradiction fun h => ?_
    have pos : 0 < (F.R - (m : Int)) * x + F.N * i + F.O * j := by
      have := S.scaleMem fr.hx.1 (n := F.R - (m : Int)) (by omega)
      have h1 := posMul123 fr.hi hN1; have h2 := posMul123 fr.hj hO1
      have : 0 ≤ (F.R - (m : Int)) * x :=
        Int.mul_nonneg (by omega) (by have := fr.hx.2.1; omega)
      omega
    have mem := C.hp.1.2 _ (S.add (S.add (S.scaleMem fr.hx.1 (n := F.R - (m : Int)) (by omega))
      (S.scaleMem fr.hi.1 (n := F.N) (by omega))) (S.scaleMem fr.hj.1 (n := F.O) (by omega))) pos
    exact C.hq.1.1 (by
      have e : q = p + ((F.R - (m : Int)) * x + F.N * i + F.O * j) := by
        (try simp only [Int.sub_mul]) <;> omega
      rw [e]; exact mem)
  have e1 : F.Z < F.M := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.Y - 1) (cx := (m : Int) - F.L - 1) (ci := F.A) (cj := F.B)
      (ck := F.Z - F.M) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  have e2 : F.V < F.Y := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.V - F.Y) (cx := F.L - 1) (ci := F.T - 1) (cj := F.W)
      (ck := F.U + F.M - F.Z) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  have e3 : F.O + F.B ≤ F.W := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.Y - F.V - 1) (cx := F.R - 1) (ci := 1 + F.N + F.A)
      (cj := F.O + F.B - F.W - 1) (ck := F.Z) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  have e4 : F.H ≤ F.A := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.E + F.V) (cx := 1 + F.L) (ci := F.H - F.A - 1) (cj := F.W - F.B - 1)
      (ck := F.M - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  have e5 : F.T ≤ F.N := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.V) (cx := (m : Int) - F.R - 1) (ci := F.T - F.N - 1) (cj := F.W - F.O)
      (ck := F.U) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  have e6 : F.Z < F.U := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.Y - 2) (cx := 1 + F.R + (m : Int)) (ci := F.N - F.T) (cj := F.O - 1)
      (ck := F.Z - F.U) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  have e7 : F.E ≤ F.Y := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.E - F.Y - 1) (cx := F.R - 1) (ci := F.N + F.H + F.T) (cj := 1 + F.O)
      (ck := F.U - F.Z - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  have e8 : F.B = 1 := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.Y - F.E) (cx := F.L - 1) (ci := F.A - F.H) (cj := F.B - 2)
      (ck := 1 + F.M + F.Z) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  have e9 : (βi : Int) ≤ F.A := by
    refine Classical.byContradiction fun h => ?_
    exact nDx (by
      have e : (βi : Int) * i - x = 0 * a + 0 * x + ((βi : Int) - F.A - 1) * i + (F.C' - F.B) * j
          + F.D * k := by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul]) <;> omega
      rw [e]; exact C.memLin5 (by omega) (by omega) (by omega) (by omega) (by omega))
  -- K_i = {j}: the entry of column i has input j
  obtain ⟨r, b, er⟩ := full
  have ub : S.Uses (p + x) b := S.mixedEntry125 fr.hi ci e9 (S.scaleMem fr.hj.1 (n := F.B) (by omega))
    (posMul123 fr.hj hB1) (by rw [hpx]) er
  have hbj : b = j := by
    rcases F.upxOnly b er.2.1 ub with h | h
    · exfalso; subst b; exact S.noLoop er.1.1 i (S.atSingle er.1.1 fr.hi er.2.2)
    · exact h
  subst b
  obtain ⟨hr, _, n, cn, ern⟩ := (S.entryIff fr.hi).mp er
  have hn : n = βi := Nat.succ.inj (S.criticalUnique cn ci)
  subst n
  have hrj : r + j = (βi : Int) * i := by rw [ern, multValue]
  -- the unknown word of r + a (no a, since r ∉ S)
  obtain ⟨c0, X, I, J, K, h0, hX, hI, hJ, hK, hra⟩ :=
    word5_123 fr (hr.1.2 a fr.ha.1 fr.ha.2.1)
  have hc0 : c0 = 0 := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemPF hr.1 (ca := c0 - 1) (cx := X) (ci := I) (cj := J) (ck := K)
      (by omega) hX hI hJ hK (by (try simp only [Int.sub_mul, Int.one_mul]) <;> omega)
  subst c0
  simp only [Int.zero_mul, Int.zero_add] at hra
  have r1 : X ≤ (m : Int) := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemPF hr.1 (ca := 0) (cx := X - (m : Int) - 1) (ci := F.A + I) (cj := F.B + J)
      (ck := K) (by omega) (by omega) (by omega) (by omega) hK
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.zero_mul]) <;> omega)
  have r2 : I < (βi : Int) := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.Y - 2) (cx := X + (m : Int)) (ci := I - (βi : Int)) (cj := J)
      (ck := K + F.Z) (by omega) (by omega) (by omega) hJ (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)
  have r3 : J < F.W := by
    refine Classical.byContradiction fun h => ?_
    exact nDk (by
      have e : (βi : Int) * i - k = (F.Y - F.V - 1) * a + X * x + (1 + I) * i + (J - F.W) * j
          + (F.Z + K - 1) * k := by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega
      rw [e]; exact C.memLin5 (by omega) hX (by omega) (by omega) (by omega))
  have r4 : 1 ≤ K := by
    refine Classical.byContradiction fun h => ?_
    exact C.notMemF (ca := F.V) (cx := (m : Int) - X) (ci := (βi : Int) - I - 1)
      (cj := F.W - J - 1) (ck := -K) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul]) <;> omega)
  exact C.notMemF (ca := F.Pa - 1) (cx := X + F.S' - 1) (ci := I + F.A - (βi : Int))
    (cj := 1 + J + F.B) (ck := K - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul]) <;> omega)

end
end P20.NS
