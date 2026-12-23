module

public import P20.SingleCell.FormDE123

@[expose] public section

/-!
# E127Q Q1_127: data of S24 and §1 (common comparisons, five equalities)

Lean version of `E98/proofs/pair.md` (E98-Q, the residual selection `S24` of E88 global).
Only the standard axioms are used.
-/
namespace P20.NS
noncomputable section
open Classical
variable {S : NS}
set_option maxHeartbeats 4000000

/-- the five atoms are distinct (kept in a structure so that `omega` does not case-split on them). -/
structure Dist5 (a x i j k : Int) : Prop where
  ax : a ≠ x
  ai : a ≠ i
  aj : a ≠ j
  ak : a ≠ k
  xi : x ≠ i
  xj : x ≠ j
  xk : x ≠ k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

theorem Dist5.of {a x i j k : Int}
    (h : (a ≠ x ∧ a ≠ i ∧ a ≠ j ∧ a ≠ k) ∧ (x ≠ i ∧ x ≠ j ∧ x ≠ k) ∧ (i ≠ j ∧ i ≠ k) ∧ j ≠ k) :
    Dist5 a x i j k :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.1.1, h.2.1.2.1, h.2.1.2.2, h.2.2.1.1, h.2.2.1.2, h.2.2.2⟩

/-- If `c * y = d1 * x1 + d2 * x2` (all non-negative) and `v = c * y + w` (`w ∈ S`) uses neither
    `x1` nor `x2`, then all three coefficients vanish. -/
theorem zero3_127 {y x1 x2 c d1 d2 v w : Int} (hy : S.Atom y) (hx1 : S.Atom x1) (hx2 : S.Atom x2)
    (hc : 0 ≤ c) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (e : c * y = d1 * x1 + d2 * x2)
    (hv : v = c * y + w) (hw : S.mem w) (n1 : ¬ S.Uses v x1) (n2 : ¬ S.Uses v x2) :
    c = 0 ∧ d1 = 0 ∧ d2 = 0 := by
  have h1 : d1 = 0 := by
    refine Classical.byContradiction fun h => n1 ?_
    exact S.usesOfScale124 hx1 (c := d1) (by omega)
      (S.add (S.scaleMem hx2.1 (n := d2) hd2) hw) (by omega)
  have h2 : d2 = 0 := by
    refine Classical.byContradiction fun h => n2 ?_
    exact S.usesOfScale124 hx2 (c := d2) (by omega)
      (S.add (S.scaleMem hx1.1 (n := d1) hd1) hw) (by omega)
  subst h1 h2
  refine ⟨?_, rfl, rfl⟩
  refine Classical.byContradiction fun h => ?_
  have := posMul123 hy (c := c) (by omega)
  simp only [Int.zero_mul, Int.add_zero] at e
  omega

/-- a positive multiple `v = c * y` of a positive `y` has `c ≥ 1`. -/
theorem posCoef127 {c y v : Int} (hy : 0 < y) (hv : 0 < v) (e : v = c * y) : 1 ≤ c := by
  refine Classical.byContradiction fun h => ?_
  have : c * y ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  omega

/-- `D_y = β y` uses no atom other than `y`. -/
theorem critNU127 {y z r b : Int} {β : Nat} (hy : S.Atom y) (hz : S.Atom z) (ne : z ≠ y)
    (c : S.Critical y (β + 1)) (e : r + b = (β : Int) * y) : ¬ S.Uses (r + b) z := fun h =>
  critNotUses123 hy hz ne c (by unfold Uses at h; rwa [e] at h)

/-- Data of E98-Q (`S24`). -/
structure FormQData127 (S : NS) (l g0 : List Int) (p q a x i j k : Int) (m : Nat) where
  C : S.SingleCell125 l g0 p q a x i j k m
  A : Int
  B : Int
  L : Int
  M : Int
  E : Int
  D : Int
  H : Int
  N : Int
  R : Int
  Sk : Int
  T : Int
  U : Int
  V : Int
  W : Int
  Y : Int
  Z : Int
  Ca : Int
  g : Int
  K : Int
  hA1 : 1 ≤ A
  hB1 : 1 ≤ B
  hL1 : 1 ≤ L
  hM1 : 1 ≤ M
  hE1 : 1 ≤ E
  hD1 : 1 ≤ D
  hH1 : 1 ≤ H
  hN1 : 1 ≤ N
  hR1 : 1 ≤ R
  hS1 : 1 ≤ Sk
  hT1 : 1 ≤ T
  hU1 : 1 ≤ U
  hV1 : 1 ≤ V
  hW1 : 1 ≤ W
  hY1 : 1 ≤ Y
  hZ1 : 1 ≤ Z
  hC1 : 1 ≤ Ca
  hg1 : 1 ≤ g
  hK1 : 1 ≤ K
  hpx : p + x = A * a + B * i
  hpi : p + i = L * x + M * j
  hpj : p + j = E * a + D * k
  hpk : p + k = H * i + N * j
  hqa : q + a = R * i + Sk * k
  hqx : q + x = T * j + U * k
  hqi : q + i = V * a + W * j
  hqj : q + j = Y * a + Z * x
  hqk : q + k = Ca * a + g * x + K * i
  upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = a ∨ z = i
  upiOnly : ∀ z, S.Atom z → S.Uses (p + i) z → z = x ∨ z = j
  upjOnly : ∀ z, S.Atom z → S.Uses (p + j) z → z = a ∨ z = k
  upkOnly : ∀ z, S.Atom z → S.Uses (p + k) z → z = i ∨ z = j
  uqaOnly : ∀ z, S.Atom z → S.Uses (q + a) z → z = i ∨ z = k
  uqxOnly : ∀ z, S.Atom z → S.Uses (q + x) z → z = j ∨ z = k
  uqiOnly : ∀ z, S.Atom z → S.Uses (q + i) z → z = a ∨ z = j
  uqjOnly : ∀ z, S.Atom z → S.Uses (q + j) z → z = a ∨ z = x
  uqkOnly : ∀ z, S.Atom z → S.Uses (q + k) z → z = a ∨ z = x ∨ z = i

/-- §1 of E98-Q: the thirteen common comparisons and the five equalities. -/
theorem q1_127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) :
    F.Y = F.Ca ∧ F.V = F.Ca + 1 ∧ F.Z = F.L + F.g ∧ F.M = F.W + 1 ∧ F.N = F.W + 2 ∧
    F.H = F.K - 1 ∧ (m : Int) = F.L + F.L + F.g ∧ F.T ≤ F.W ∧ 2 ≤ F.K ∧
    F.B ≤ F.K ∧ F.Sk < F.U ∧ F.K < F.R ∧ F.L < (m : Int) ∧
    (F.D - 1) * k + (F.K - F.B) * i = (F.A - F.E) * a + (F.L - 1) * x ∧
    (F.T = F.W → F.R = F.K + 1) := by
  obtain ⟨C, A, B, L, M, E, D, H, N, R, Sk, T, U, V, W, Y, Z, Ca, g, K,
    hA1, hB1, hL1, hM1, hE1, hD1, hH1, hN1, hR1, hS1, hT1, hU1, hV1, hW1, hY1, hZ1, hC1, hg1, hK1,
    hpx, hpi, hpj, hpk, hqa, hqx, hqi, hqj, hqk,
    upxOnly, upiOnly, upjOnly, upkOnly, uqaOnly, uqxOnly, uqiOnly, uqjOnly, uqkOnly⟩ := F
  dsimp only
  have fr := C.fr
  have pq := C.pq
  have D5 : Dist5 a x i j k := Dist5.of C.neAtoms
  obtain ⟨mI, hmI⟩ : ∃ mI : Int, mI = (m : Int) := ⟨_, rfl⟩
  have hAm : p + a = mI * x := by rw [C.hA, multValue, hmI]
  have hLm : L < mI := by
    have := C.xCoeffLt (v := p + i) (c := L) (u := M * j) (y := j) fr.hj (by omega)
      (S.scaleMem fr.hj.1 (n := M) (by omega)) (posMul123 fr.hj hM1) hpi upiOnly
      (fun u => by rcases upiOnly a fr.ha u with h | h; exact D5.ax h; exact D5.aj h)
    omega
  have s1 : L + Z ≤ mI := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := A + Y + 1) (cx := L + Z - mI - 1) (ci := B - 1) (cj := M - 1) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s2 : W < M := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := A + V - 1) (cx := - L + mI - 1) (ci := B) (cj := - M + W) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s3 : Y < V := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := - V + Y) (cx := L + Z - 1) (ci := 0) (cj := M + T - W - 1) (ck := U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s4 : Ca ≤ Y := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + k) (u := x) (fun hu => by rcases upkOnly _ fr.hx hu with h0 | h1 <;> first | exact D5.xi ‹_› | exact D5.xj ‹_›) (ca := Ca - Y - 1) (cx := - Z + g + mI - 1) (ci := K) (cj := 1) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s5 : g < Z := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := q + k) (u := j) (fun hu => by rcases uqkOnly _ fr.hj hu with h0 | h1 | h2 <;> first | exact (Ne.symm D5.aj) ‹_› | exact (Ne.symm D5.xj) ‹_› | exact (Ne.symm D5.ij) ‹_›) (ca := Ca + V - Y) (cx := - Z + g) (ci := K - 1) (cj := W) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s6 : B ≤ K := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := A - Ca + V + Y) (cx := Z - g - 1) (ci := B - K - 1) (cj := W - 1) (ck := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s7 : T < M := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := A - 1) (cx := - L + mI - 2) (ci := B + 1) (cj := - M + T) (ck := U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s8 : Sk < U := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Y - 1) (cx := L + Z + 1) (ci := R - 1) (cj := M - T - 1) (ck := Sk - U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s9 : K < R := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Ca) (cx := g + mI - 1) (ci := K - R) (cj := T) (ck := - Sk + U - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s10 : V ≤ Ca + 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := - Ca + V - 2) (cx := - g + mI) (ci := - K + R - 1) (cj := W) (ck := Sk + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s11 : H < K := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + j) (u := x) (fun hu => by rcases upjOnly _ fr.hx hu with h0 | h1 <;> first | exact (Ne.symm D5.ax) ‹_› | exact D5.xk ‹_›) (ca := - Ca + Y) (cx := Z - g - 1) (ci := H - K) (cj := N) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s12 : M < N := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF C.hq.1 (ca := Ca) (cx := L + g) (ci := - H + K - 1) (cj := M - N) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s13 : L + g ≤ Z := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Ca - Y) (cx := L - Z + g - 1) (ci := K - 1) (cj := M + T + 1) (ck := U - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have hY : Y = Ca := by omega
  have hV : V = Ca + 1 := by omega
  subst hY hV
  simp only [Int.add_mul, Int.one_mul] at hqi
  -- (m - L - Z) x = (M - W - 1) j inside p + k
  have z1 := zero3_127 (v := p + k) (w := H * i + (N - (M - W - 1)) * j) fr.hj fr.hx fr.hx
    (c := M - W - 1) (d1 := mI - L - Z) (d2 := 0) (by omega) (by omega) (by omega)
    (by simp only [Int.sub_mul, Int.one_mul, Int.zero_mul]; omega)
    (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul]; omega)
    (S.add (S.scaleMem fr.hi.1 (by omega)) (S.scaleMem fr.hj.1 (by omega)))
    (fun hu => by rcases upkOnly _ fr.hx hu with h0 | h1 <;> first | exact D5.xi ‹_› | exact D5.xj ‹_›)
    (fun hu => by rcases upkOnly _ fr.hx hu with h0 | h1 <;> first | exact D5.xi ‹_› | exact D5.xj ‹_›)
  -- (K - H - 1) i = (Z - g - L) x + (N - M - 1) j inside q + a
  have z2 := zero3_127 (v := q + a) (w := (R - (K - H - 1)) * i + Sk * k) fr.hi fr.hx fr.hj
    (c := K - H - 1) (d1 := Z - g - L) (d2 := N - M - 1) (by omega) (by omega) (by omega)
    (by simp only [Int.sub_mul, Int.one_mul]; omega)
    (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul]; omega)
    (S.add (S.scaleMem fr.hi.1 (by omega)) (S.scaleMem fr.hk.1 (by omega)))
    (fun hu => by rcases uqaOnly _ fr.hx hu with h0 | h1 <;> first | exact D5.xi ‹_› | exact D5.xk ‹_›)
    (fun hu => by rcases uqaOnly _ fr.hj hu with h0 | h1 <;> first | exact (Ne.symm D5.ij) ‹_› | exact D5.jk ‹_›)
  have hZ : Z = L + g := by omega
  have hM : M = W + 1 := by omega
  have hN : N = W + 2 := by omega
  have hH : H = K - 1 := by omega
  subst hZ hM hN hH
  have hm : mI = L + L + g := by omega
  subst hm
  simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hAm hpi hpk hqj
  have hTW : T ≤ W := by omega
  have hK2 : 2 ≤ K := by omega
  have star : (D - 1) * k + (K - B) * i = (A - E) * a + (L - 1) * x := by
    simp only [Int.sub_mul, Int.one_mul]; omega
  -- T = W ⇒ R = K + 1: (R − K − 1) i = (g − 1) x + (U − Sk − 1) k, inside q + a and then q + x
  have tw : T = W → R = K + 1 := by
    intro hT
    subst hT
    have rel : (R - K - 1) * i = (g - 1) * x + (U - Sk - 1) * k := by
      simp only [Int.sub_mul, Int.add_mul, Int.one_mul]; omega
    have hg : g = 1 := by
      refine Classical.byContradiction fun h => ?_
      have u : S.Uses (q + a) x := S.usesOfScale124 fr.hx (c := g - 1) (by omega)
        (S.add (S.scaleMem fr.hk.1 (n := U - Sk - 1) (by omega))
          (S.add (S.scaleMem fr.hi.1 (n := K + 1) (by omega)) (S.scaleMem fr.hk.1 (n := Sk) (by omega))))
        (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at rel ⊢; omega)
      rcases uqaOnly _ fr.hx u with h | h
      · exact D5.xi h
      · exact D5.xk h
    subst hg
    have z := zero3_127 (v := q + x) (w := T * j + (Sk + 1) * k) fr.hk fr.hi fr.hx
      (c := U - Sk - 1) (d1 := R - K - 1) (d2 := 0) (by omega) (by omega) (by omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.zero_mul] at rel ⊢; omega)
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul]; omega)
      (S.add (S.scaleMem fr.hj.1 (by omega)) (S.scaleMem fr.hk.1 (by omega)))
      (fun hu => by rcases uqxOnly _ fr.hi hu with h0 | h1 <;> first | exact D5.ij ‹_› | exact D5.ik ‹_›)
      (fun hu => by rcases uqxOnly _ fr.hx hu with h0 | h1 <;> first | exact D5.xj ‹_› | exact D5.xk ‹_›)
    omega
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, hTW, hK2, by omega, by omega, by omega, by omega, star, tw⟩

end
end P20.NS
