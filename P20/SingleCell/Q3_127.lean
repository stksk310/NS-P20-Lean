module

public import P20.SingleCell.Q1_127

@[expose] public section

/-!
# E127Q Q3_127: §3 of E98-Q (A ≤ E, reflect column a)

Lean version of `E98/proofs/pair.md` (E98-Q, the residual selection `S24` of E88 global).
Only the standard axioms are used.
-/
namespace P20.NS
noncomputable section
open Classical
variable {S : NS}
set_option maxHeartbeats 4000000
/-- §3 (A ≤ E), input x of column a. -/
theorem q3x127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) (hAE : F.A ≤ F.E) {r : Int} {β : Nat}
    (er : S.Entry r x a) (hr : S.P r) (ca' : S.Critical a (β + 1)) (erb : r + x = (β : Int) * a) :
    False := by
  have Q := q1_127 F
  obtain ⟨C, A, B, L, M, E, D, H, N, R, Sk, T, U, V, W, Y, Z, Ca, g, K,
    hA1, hB1, hL1, hM1, hE1, hD1, hH1, hN1, hR1, hS1, hT1, hU1, hV1, hW1, hY1, hZ1, hC1, hg1, hK1,
    hpx, hpi, hpj, hpk, hqa, hqx, hqi, hqj, hqk,
    upxOnly, upiOnly, upjOnly, upkOnly, uqaOnly, uqxOnly, uqiOnly, uqjOnly, uqkOnly⟩ := F
  dsimp only at Q hAE
  obtain ⟨hY, hV, hZ, hM, hN, hH, hm, hTW, hK2, hBK, hSU, hKR, hLm, star, tw⟩ := Q
  subst Y V Z M N H
  have fr := C.fr
  have pq := C.pq
  have hAm : p + a = (L + L + g) * x := by rw [C.hA, multValue, hm]
  have D5 : Dist5 a x i j k := Dist5.of C.neAtoms
  simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hpi hpk hqi hqj hAm
  have s48 : K ≤ B := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := - A + Ca + E) (cx := L + g + 1) (ci := - B + K - 1) (cj := W) (ck := D - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have hB : B = K := by omega
  subst B
  have hL : L = 1 := by
    refine Classical.byContradiction fun hc => ?_
    have u := S.usesOfScale124 fr.hx (c := L - 1) (by omega)
      (C.memLin5 (ca := A) (cx := 0) (ci := 0) (cj := 0) (ck := 1) (by omega) (by omega) (by omega) (by omega) (by omega))
      (v := p + j) (by simp only [Int.sub_mul, Int.one_mul] at star ⊢; omega)
    rcases upjOnly _ fr.hx u with h | h
    · exact D5.ax.symm h
    · exact D5.xk h
  subst L
  have st2 : (D - 1) * k + (E - A) * a = 0 := by simp only [Int.sub_mul, Int.one_mul] at star ⊢; omega
  have hD : D = 1 := by
    refine Classical.byContradiction fun hc => ?_
    have := posMul123 fr.hk (c := D - 1) (by omega)
    have : 0 ≤ (E - A) * a := Int.mul_nonneg (by omega) (by have := fr.ha.2.1; omega)
    omega
  subst D
  have hE : E = A := by
    refine Classical.byContradiction fun hc => ?_
    have := posMul123 fr.ha (c := E - A) (by omega)
    simp only [Int.sub_self, Int.zero_mul, Int.zero_add] at st2
    omega
  subst E
  simp only [Int.one_mul] at hpj hpi hAm
  have erb0 := erb
  obtain ⟨bt, hbt⟩ : ∃ bt : Int, bt = (β : Int) := ⟨_, rfl⟩
  rw [← hbt] at erb
  have hs := S.reflect C.t.asym hr
  obtain ⟨s, hsd⟩ : ∃ s, s = S.F - r := ⟨_, rfl⟩
  rw [← hsd] at hs
  have rs : r + s = S.F := by omega
  have hb1 : 1 ≤ bt := posCoef127 fr.ha.2.1 (by have := S.pfPositive hr.1; have := fr.hx.2.1; omega) erb
  have hbA : A < bt := by
    refine Classical.byContradiction fun hc => ?_
    have u1 := S.mixedEntry125 fr.ha ca' (c := A) (u := K * i) (v := p + x) (by omega)
      (S.scaleMem fr.hi.1 (by omega)) (posMul123 fr.hi (by omega)) (by omega) er
    have u2 := S.mixedEntry125 fr.ha ca' (c := A) (u := k) (v := p + j) (by omega)
      fr.hk.1 fr.hk.2.1 (by omega) er
    rcases upxOnly _ fr.hx u1 with h1 | h1 <;> rcases upjOnly _ fr.hx u2 with h2 | h2 <;>
      first | exact (Ne.symm D5.ax) h1 | exact D5.xi h1 | exact (Ne.symm D5.ax) h2 | exact D5.xk h2 | (subst h1; exact D5.ik h2)
  have hbV : Ca + 1 < bt := by
    refine Classical.byContradiction fun hc => ?_
    have u := S.mixedEntry125 fr.ha ca' (c := Ca + 1) (u := W * j) (v := q + i) (by omega)
      (S.scaleMem fr.hj.1 (by omega)) (posMul123 fr.hj (by omega)) (by simp only [Int.add_mul, Int.one_mul]; omega) er
    rcases uqiOnly _ fr.hx u with h | h
    · exact (Ne.symm D5.ax) h
    · exact D5.xj h
  obtain ⟨ca0, v, n, t, w, hca00, hv0, hn0, ht0, hw0, hwsa⟩ := word5_123 fr (hs.1.2 a fr.ha.1 fr.ha.2.1)
  have zsa : ca0 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := ca0 - 1) (cx := v) (ci := n) (cj := t) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zsa
  have zsax : v = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact S.noBothUsesPair125 rs (S.usesOfScale124 fr.ha (c := bt) hb1 S.zero (by omega))
      (S.usesOfScale124 fr.hx (c := v) (by omega) (C.memLin5 (ca := 0) (cx := 0) (ci := n) (cj := t) (ck := w) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
  subst zsax
  obtain ⟨ja, jx, ji, jj, jk0, hja0, hjx0, hji0, hjj0, hjk00, hwrj⟩ := word5_123 fr (hr.1.2 j fr.hj.1 fr.hj.2.1)
  have s49 : A + Ca + 1 < bt := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := A + Ca - bt + ja + 1) (cx := jx) (ci := K + ji - 1) (cj := W + jj - 1) (ck := jk0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s50 : n < K := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF C.hq.1 (ca := - A + bt - 1) (cx := 0) (ci := - K + n) (cj := t) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s51 : t ≤ W := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := bt - 2) (cx := g) (ci := n + 1) (cj := - W + t - 1) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s52 : w = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := q + x) (u := a) (fun hu => by rcases uqxOnly _ fr.ha hu with h0 | h1 <;> first | exact D5.aj ‹_› | exact D5.ak ‹_›) (ca := - A + bt - 2) (cx := 0) (ci := n) (cj := t + 1) (ck := w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  -- (s53)
  exact C.notUsesLin5 (v := r + x) (u := i) (S.critNU127 fr.ha fr.hi (Ne.symm D5.ai) ca' erb0) (ca := 0) (cx := 2) (ci := R - n - 2) (cj := W - t + 1) (ck := Sk - w)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)


/-- §3 (A ≤ E), input i of column a. -/
theorem q3i127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) (hAE : F.A ≤ F.E) {r : Int} {β : Nat}
    (er : S.Entry r i a) (hr : S.P r) (ca' : S.Critical a (β + 1)) (erb : r + i = (β : Int) * a) :
    False := by
  have Q := q1_127 F
  obtain ⟨C, A, B, L, M, E, D, H, N, R, Sk, T, U, V, W, Y, Z, Ca, g, K,
    hA1, hB1, hL1, hM1, hE1, hD1, hH1, hN1, hR1, hS1, hT1, hU1, hV1, hW1, hY1, hZ1, hC1, hg1, hK1,
    hpx, hpi, hpj, hpk, hqa, hqx, hqi, hqj, hqk,
    upxOnly, upiOnly, upjOnly, upkOnly, uqaOnly, uqxOnly, uqiOnly, uqjOnly, uqkOnly⟩ := F
  dsimp only at Q hAE
  obtain ⟨hY, hV, hZ, hM, hN, hH, hm, hTW, hK2, hBK, hSU, hKR, hLm, star, tw⟩ := Q
  subst Y V Z M N H
  have fr := C.fr
  have pq := C.pq
  have hAm : p + a = (L + L + g) * x := by rw [C.hA, multValue, hm]
  have D5 : Dist5 a x i j k := Dist5.of C.neAtoms
  simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hpi hpk hqi hqj hAm
  have s48 : K ≤ B := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := - A + Ca + E) (cx := L + g + 1) (ci := - B + K - 1) (cj := W) (ck := D - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have hB : B = K := by omega
  subst B
  have hL : L = 1 := by
    refine Classical.byContradiction fun hc => ?_
    have u := S.usesOfScale124 fr.hx (c := L - 1) (by omega)
      (C.memLin5 (ca := A) (cx := 0) (ci := 0) (cj := 0) (ck := 1) (by omega) (by omega) (by omega) (by omega) (by omega))
      (v := p + j) (by simp only [Int.sub_mul, Int.one_mul] at star ⊢; omega)
    rcases upjOnly _ fr.hx u with h | h
    · exact D5.ax.symm h
    · exact D5.xk h
  subst L
  have st2 : (D - 1) * k + (E - A) * a = 0 := by simp only [Int.sub_mul, Int.one_mul] at star ⊢; omega
  have hD : D = 1 := by
    refine Classical.byContradiction fun hc => ?_
    have := posMul123 fr.hk (c := D - 1) (by omega)
    have : 0 ≤ (E - A) * a := Int.mul_nonneg (by omega) (by have := fr.ha.2.1; omega)
    omega
  subst D
  have hE : E = A := by
    refine Classical.byContradiction fun hc => ?_
    have := posMul123 fr.ha (c := E - A) (by omega)
    simp only [Int.sub_self, Int.zero_mul, Int.zero_add] at st2
    omega
  subst E
  simp only [Int.one_mul] at hpj hpi hAm
  have erb0 := erb
  obtain ⟨bt, hbt⟩ : ∃ bt : Int, bt = (β : Int) := ⟨_, rfl⟩
  rw [← hbt] at erb
  have hs := S.reflect C.t.asym hr
  obtain ⟨s, hsd⟩ : ∃ s, s = S.F - r := ⟨_, rfl⟩
  rw [← hsd] at hs
  have rs : r + s = S.F := by omega
  have hb1 : 1 ≤ bt := posCoef127 fr.ha.2.1 (by have := S.pfPositive hr.1; have := fr.hi.2.1; omega) erb
  have hbA : A < bt := by
    refine Classical.byContradiction fun hc => ?_
    have u1 := S.mixedEntry125 fr.ha ca' (c := A) (u := K * i) (v := p + x) (by omega)
      (S.scaleMem fr.hi.1 (by omega)) (posMul123 fr.hi (by omega)) (by omega) er
    have u2 := S.mixedEntry125 fr.ha ca' (c := A) (u := k) (v := p + j) (by omega)
      fr.hk.1 fr.hk.2.1 (by omega) er
    rcases upxOnly _ fr.hi u1 with h1 | h1 <;> rcases upjOnly _ fr.hi u2 with h2 | h2 <;>
      first | exact (Ne.symm D5.ai) h1 | exact (Ne.symm D5.ii) h1 | exact (Ne.symm D5.ai) h2 | exact D5.ik h2 | (subst h1; exact D5.ik h2)
  have hbV : Ca + 1 < bt := by
    refine Classical.byContradiction fun hc => ?_
    have u := S.mixedEntry125 fr.ha ca' (c := Ca + 1) (u := W * j) (v := q + i) (by omega)
      (S.scaleMem fr.hj.1 (by omega)) (posMul123 fr.hj (by omega)) (by simp only [Int.add_mul, Int.one_mul]; omega) er
    rcases uqiOnly _ fr.hi u with h | h
    · exact (Ne.symm D5.ai) h
    · exact D5.ij h
  obtain ⟨ca0, v, n, t, w, hca00, hv0, hn0, ht0, hw0, hwsa⟩ := word5_123 fr (hs.1.2 a fr.ha.1 fr.ha.2.1)
  have zsa : ca0 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := ca0 - 1) (cx := v) (ci := n) (cj := t) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zsa
  have zsai : n = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact S.noBothUsesPair125 rs (S.usesOfScale124 fr.ha (c := bt) hb1 S.zero (by omega))
      (S.usesOfScale124 fr.hi (c := n) (by omega) (C.memLin5 (ca := 0) (cx := v) (ci := 0) (cj := t) (ck := w) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
  subst zsai
  have s54 : v < g + 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + i) (u := a) (fun hu => by rcases upiOnly _ fr.ha hu with h0 | h1 <;> first | exact D5.ax ‹_› | exact D5.aj ‹_›) (ca := - Ca + bt - 2) (cx := - g + v - 1) (ci := 0) (cj := t + 1) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s55 : w ≤ 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := q + i) (u := k) (fun hu => by rcases uqiOnly _ fr.hk hu with h0 | h1 <;> first | exact (Ne.symm D5.ak) ‹_› | exact (Ne.symm D5.jk) ‹_›) (ca := - A + bt - 1) (cx := v) (ci := 0) (cj := t + 1) (ck := w - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s56 : t ≤ W := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + x) (u := j) (fun hu => by rcases upxOnly _ fr.hj hu with h0 | h1 <;> first | exact (Ne.symm D5.aj) ‹_› | exact (Ne.symm D5.ij) ‹_›) (ca := - Ca + bt - 2) (cx := v + 1) (ci := 0) (cj := - W + t - 1) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s57 : 0 < v := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := r + i) (u := j) (S.critNU127 fr.ha fr.hj (Ne.symm D5.aj) ca' erb0) (ca := 1) (cx := - v) (ci := 0) (cj := T + W - t) (ck := U - w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s58 : 0 < w := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := r + i) (u := x) (S.critNU127 fr.ha fr.hx (Ne.symm D5.ax) ca' erb0) (ca := Ca + 1) (cx := g - v + 1) (ci := 0) (cj := W - t) (ck := - w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  -- s + a = v x + t j + w k with v, w ≥ 1 uses i, since k + x = K i + j
  exact S.noBothUsesPair125 rs (S.usesOfScale124 fr.ha (c := bt) hb1 S.zero (by omega))
    (S.usesOfScale124 fr.hi (c := K) (by omega)
      (C.memLin5 (ca := 0) (cx := v - 1) (ci := 0) (cj := t + 1) (ck := w - 1) (by omega) (by omega) (by omega) (by omega) (by omega))
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at *; omega))


/-- §3 (A ≤ E), input j of column a. -/
theorem q3j127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) (hAE : F.A ≤ F.E) {r : Int} {β : Nat}
    (er : S.Entry r j a) (hr : S.P r) (ca' : S.Critical a (β + 1)) (erb : r + j = (β : Int) * a) :
    False := by
  have Q := q1_127 F
  obtain ⟨C, A, B, L, M, E, D, H, N, R, Sk, T, U, V, W, Y, Z, Ca, g, K,
    hA1, hB1, hL1, hM1, hE1, hD1, hH1, hN1, hR1, hS1, hT1, hU1, hV1, hW1, hY1, hZ1, hC1, hg1, hK1,
    hpx, hpi, hpj, hpk, hqa, hqx, hqi, hqj, hqk,
    upxOnly, upiOnly, upjOnly, upkOnly, uqaOnly, uqxOnly, uqiOnly, uqjOnly, uqkOnly⟩ := F
  dsimp only at Q hAE
  obtain ⟨hY, hV, hZ, hM, hN, hH, hm, hTW, hK2, hBK, hSU, hKR, hLm, star, tw⟩ := Q
  subst Y V Z M N H
  have fr := C.fr
  have pq := C.pq
  have hAm : p + a = (L + L + g) * x := by rw [C.hA, multValue, hm]
  have D5 : Dist5 a x i j k := Dist5.of C.neAtoms
  simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hpi hpk hqi hqj hAm
  have s48 : K ≤ B := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := - A + Ca + E) (cx := L + g + 1) (ci := - B + K - 1) (cj := W) (ck := D - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have hB : B = K := by omega
  subst B
  have hL : L = 1 := by
    refine Classical.byContradiction fun hc => ?_
    have u := S.usesOfScale124 fr.hx (c := L - 1) (by omega)
      (C.memLin5 (ca := A) (cx := 0) (ci := 0) (cj := 0) (ck := 1) (by omega) (by omega) (by omega) (by omega) (by omega))
      (v := p + j) (by simp only [Int.sub_mul, Int.one_mul] at star ⊢; omega)
    rcases upjOnly _ fr.hx u with h | h
    · exact D5.ax.symm h
    · exact D5.xk h
  subst L
  have st2 : (D - 1) * k + (E - A) * a = 0 := by simp only [Int.sub_mul, Int.one_mul] at star ⊢; omega
  have hD : D = 1 := by
    refine Classical.byContradiction fun hc => ?_
    have := posMul123 fr.hk (c := D - 1) (by omega)
    have : 0 ≤ (E - A) * a := Int.mul_nonneg (by omega) (by have := fr.ha.2.1; omega)
    omega
  subst D
  have hE : E = A := by
    refine Classical.byContradiction fun hc => ?_
    have := posMul123 fr.ha (c := E - A) (by omega)
    simp only [Int.sub_self, Int.zero_mul, Int.zero_add] at st2
    omega
  subst E
  simp only [Int.one_mul] at hpj hpi hAm
  have erb0 := erb
  obtain ⟨bt, hbt⟩ : ∃ bt : Int, bt = (β : Int) := ⟨_, rfl⟩
  rw [← hbt] at erb
  have hs := S.reflect C.t.asym hr
  obtain ⟨s, hsd⟩ : ∃ s, s = S.F - r := ⟨_, rfl⟩
  rw [← hsd] at hs
  have rs : r + s = S.F := by omega
  have hb1 : 1 ≤ bt := posCoef127 fr.ha.2.1 (by have := S.pfPositive hr.1; have := fr.hj.2.1; omega) erb
  have hbA : A < bt := by
    refine Classical.byContradiction fun hc => ?_
    have u1 := S.mixedEntry125 fr.ha ca' (c := A) (u := K * i) (v := p + x) (by omega)
      (S.scaleMem fr.hi.1 (by omega)) (posMul123 fr.hi (by omega)) (by omega) er
    have u2 := S.mixedEntry125 fr.ha ca' (c := A) (u := k) (v := p + j) (by omega)
      fr.hk.1 fr.hk.2.1 (by omega) er
    rcases upxOnly _ fr.hj u1 with h1 | h1 <;> rcases upjOnly _ fr.hj u2 with h2 | h2 <;>
      first | exact (Ne.symm D5.aj) h1 | exact (Ne.symm D5.ij) h1 | exact (Ne.symm D5.aj) h2 | exact D5.jk h2 | (subst h1; exact D5.ik h2)
  obtain ⟨ca0, v, n, t, w, hca00, hv0, hn0, ht0, hw0, hwsa⟩ := word5_123 fr (hs.1.2 a fr.ha.1 fr.ha.2.1)
  have zsa : ca0 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := ca0 - 1) (cx := v) (ci := n) (cj := t) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zsa
  have zsaj : t = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact S.noBothUsesPair125 rs (S.usesOfScale124 fr.ha (c := bt) hb1 S.zero (by omega))
      (S.usesOfScale124 fr.hj (c := t) (by omega) (C.memLin5 (ca := 0) (cx := v) (ci := n) (cj := 0) (ck := w) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
  subst zsaj
  obtain ⟨u, y, l, h, ck0, hu0, hy0, hl0, hh0, hck00, hwsk⟩ := word5_123 fr (hs.1.2 k fr.hk.1 fr.hk.2.1)
  have zsk : ck0 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := u) (cx := y) (ci := l) (cj := h) (ck := ck0 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zsk
  have s59 : A + Ca < bt := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := A + Ca - bt) (cx := g) (ci := K) (cj := 0) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s60 : v ≤ g + 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + k) (u := x) (fun hu => by rcases upkOnly _ fr.hx hu with h0 | h1 <;> first | exact D5.xi ‹_› | exact D5.xj ‹_›) (ca := - Ca + bt - 1) (cx := - g + v - 2) (ci := n) (cj := 0) (ck := w + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s61 : w = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := q + x) (u := a) (fun hu => by rcases uqxOnly _ fr.ha hu with h0 | h1 <;> first | exact D5.aj ‹_› | exact D5.ak ‹_›) (ca := - A + bt - 2) (cx := v + 1) (ci := n) (cj := 0) (ck := w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s62 : n ≤ K := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := q + j) (u := i) (fun hu => by rcases uqjOnly _ fr.hi hu with h0 | h1 <;> first | exact (Ne.symm D5.ai) ‹_› | exact (Ne.symm D5.xi) ‹_›) (ca := - A + bt - 1) (cx := v + 1) (ci := - K + n - 1) (cj := 0) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s63 : y < g + 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + k) (u := a) (fun hu => by rcases upkOnly _ fr.ha hu with h0 | h1 <;> first | exact D5.ai ‹_› | exact D5.aj ‹_›) (ca := - Ca + bt + u - 1) (cx := - g + y - 1) (ci := l) (cj := h) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s64 : h ≤ W := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + k) (u := a) (fun hu => by rcases upkOnly _ fr.ha hu with h0 | h1 <;> first | exact D5.ai ‹_› | exact D5.aj ‹_›) (ca := - Ca + bt + u - 2) (cx := y) (ci := l + 1) (cj := - W + h - 1) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s65 : l < n := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := u) (cx := g - v + y + 1) (ci := l - n) (cj := T + h) (ck := U - w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s66 : u = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := u - 1) (cx := g - v + y + 2) (ci := R + l - n) (cj := h) (ck := Sk - w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  -- (s67)
  exact C.notMemF (ca := Ca - u - 1) (cx := g + v - y + 2) (ci := - l + n - 1) (cj := W - h) (ck := w + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)


/-- §3 (A ≤ E), input k of column a. -/
theorem q3k127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) (hAE : F.A ≤ F.E) {r : Int} {β : Nat}
    (er : S.Entry r k a) (hr : S.P r) (ca' : S.Critical a (β + 1)) (erb : r + k = (β : Int) * a) :
    False := by
  have Q := q1_127 F
  obtain ⟨C, A, B, L, M, E, D, H, N, R, Sk, T, U, V, W, Y, Z, Ca, g, K,
    hA1, hB1, hL1, hM1, hE1, hD1, hH1, hN1, hR1, hS1, hT1, hU1, hV1, hW1, hY1, hZ1, hC1, hg1, hK1,
    hpx, hpi, hpj, hpk, hqa, hqx, hqi, hqj, hqk,
    upxOnly, upiOnly, upjOnly, upkOnly, uqaOnly, uqxOnly, uqiOnly, uqjOnly, uqkOnly⟩ := F
  dsimp only at Q hAE
  obtain ⟨hY, hV, hZ, hM, hN, hH, hm, hTW, hK2, hBK, hSU, hKR, hLm, star, tw⟩ := Q
  subst Y V Z M N H
  have fr := C.fr
  have pq := C.pq
  have hAm : p + a = (L + L + g) * x := by rw [C.hA, multValue, hm]
  have D5 : Dist5 a x i j k := Dist5.of C.neAtoms
  simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hpi hpk hqi hqj hAm
  have s48 : K ≤ B := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := - A + Ca + E) (cx := L + g + 1) (ci := - B + K - 1) (cj := W) (ck := D - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have hB : B = K := by omega
  subst B
  have hL : L = 1 := by
    refine Classical.byContradiction fun hc => ?_
    have u := S.usesOfScale124 fr.hx (c := L - 1) (by omega)
      (C.memLin5 (ca := A) (cx := 0) (ci := 0) (cj := 0) (ck := 1) (by omega) (by omega) (by omega) (by omega) (by omega))
      (v := p + j) (by simp only [Int.sub_mul, Int.one_mul] at star ⊢; omega)
    rcases upjOnly _ fr.hx u with h | h
    · exact D5.ax.symm h
    · exact D5.xk h
  subst L
  have st2 : (D - 1) * k + (E - A) * a = 0 := by simp only [Int.sub_mul, Int.one_mul] at star ⊢; omega
  have hD : D = 1 := by
    refine Classical.byContradiction fun hc => ?_
    have := posMul123 fr.hk (c := D - 1) (by omega)
    have : 0 ≤ (E - A) * a := Int.mul_nonneg (by omega) (by have := fr.ha.2.1; omega)
    omega
  subst D
  have hE : E = A := by
    refine Classical.byContradiction fun hc => ?_
    have := posMul123 fr.ha (c := E - A) (by omega)
    simp only [Int.sub_self, Int.zero_mul, Int.zero_add] at st2
    omega
  subst E
  simp only [Int.one_mul] at hpj hpi hAm
  have erb0 := erb
  obtain ⟨bt, hbt⟩ : ∃ bt : Int, bt = (β : Int) := ⟨_, rfl⟩
  rw [← hbt] at erb
  have hs := S.reflect C.t.asym hr
  obtain ⟨s, hsd⟩ : ∃ s, s = S.F - r := ⟨_, rfl⟩
  rw [← hsd] at hs
  have rs : r + s = S.F := by omega
  have hb1 : 1 ≤ bt := posCoef127 fr.ha.2.1 (by have := S.pfPositive hr.1; have := fr.hk.2.1; omega) erb
  have hbA : A < bt := by
    refine Classical.byContradiction fun hc => ?_
    have u1 := S.mixedEntry125 fr.ha ca' (c := A) (u := K * i) (v := p + x) (by omega)
      (S.scaleMem fr.hi.1 (by omega)) (posMul123 fr.hi (by omega)) (by omega) er
    have u2 := S.mixedEntry125 fr.ha ca' (c := A) (u := k) (v := p + j) (by omega)
      fr.hk.1 fr.hk.2.1 (by omega) er
    rcases upxOnly _ fr.hk u1 with h1 | h1 <;> rcases upjOnly _ fr.hk u2 with h2 | h2 <;>
      first | exact (Ne.symm D5.ak) h1 | exact (Ne.symm D5.ik) h1 | exact (Ne.symm D5.ak) h2 | exact (Ne.symm D5.kk) h2 | (subst h1; exact D5.ik h2)
  have hbV : Ca + 1 < bt := by
    refine Classical.byContradiction fun hc => ?_
    have u := S.mixedEntry125 fr.ha ca' (c := Ca + 1) (u := W * j) (v := q + i) (by omega)
      (S.scaleMem fr.hj.1 (by omega)) (posMul123 fr.hj (by omega)) (by simp only [Int.add_mul, Int.one_mul]; omega) er
    rcases uqiOnly _ fr.hk u with h | h
    · exact (Ne.symm D5.ak) h
    · exact (Ne.symm D5.jk) h
  obtain ⟨ia, ix, ii, ij, ik, hia0, hix0, hii0, hij0, hik0, hwri⟩ := word5_123 fr (hr.1.2 i fr.hi.1 fr.hi.2.1)
  have zri : ii = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hr.1 (ca := ia) (cx := ix) (ci := ii - 1) (cj := ij) (ck := ik)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zri
  have zix : ix = 0 := by
    refine Classical.byContradiction fun hc => ?_
    apply S.critNU127 fr.ha fr.hj (Ne.symm D5.aj) ca' erb0
    unfold Uses
    exact S.via (C.memLin5 (ca := ia) (cx := ix - 1) (ci := K - 1) (cj := ij) (ck := ik)
      (by omega) (by omega) (by omega) (by omega) (by omega)) (by simp only [Int.sub_mul, Int.one_mul] at *; omega)
  subst zix
  have hia : ia < bt := by
    refine Classical.byContradiction fun hc => ?_
    have mm := C.memLin5 (ca := ia - bt) (cx := 0) (ci := 0) (cj := ij) (ck := ik) (by omega) (by omega) (by omega) (by omega) (by omega)
    have ekm : (ia - bt) * a + 0 * x + 0 * i + ij * j + ik * k = i - k := by
      simp only [Int.sub_mul] at *; omega
    rw [ekm] at mm
    rcases fr.hi.2.2 k (i - k) fr.hk.1 mm (by omega) with h | h
    · have := fr.hk.2.1; omega
    · exact D5.ik (by omega)
  obtain ⟨u, v, n, cj0, w, hu0, hv0, hn0, hcj00, hw0, hwsj⟩ := word5_123 fr (hs.1.2 j fr.hj.1 fr.hj.2.1)
  have zsj : cj0 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := u) (cx := v) (ci := n) (cj := cj0 - 1) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zsj
  have s68 : w ≤ 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF C.hq.1 (ca := - A + bt + u) (cx := v) (ci := n) (cj := 0) (ck := w - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s69 : v < g + 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := - Ca + bt + u - 1) (cx := - g + v - 1) (ci := R + n) (cj := 0) (ck := Sk + w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  by_cases hn : n = 0
  · subst hn
    have s70 : A + Ca < u := by
      refine Classical.byContradiction fun hc => ?_
      exact C.notUsesLin5 (v := r + k) (u := i) (S.critNU127 fr.ha fr.hi (Ne.symm D5.ai) ca' erb0) (ca := A + Ca - u) (cx := g - v) (ci := K - 1) (cj := 0) (ck := - w + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
    obtain ⟨ra0, X, n2, T2, L2, hra00, hX0, hn20, hT20, hL20, hwra⟩ := word5_123 fr (hr.1.2 a fr.ha.1 fr.ha.2.1)
    have zra : ra0 = 0 := by
      refine Classical.byContradiction fun hc => ?_
      exact C.notMemPF hr.1 (ca := ra0 - 1) (cx := X) (ci := n2) (cj := T2) (ck := L2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
    subst zra
    have zraj : T2 = 0 := by
      refine Classical.byContradiction fun hc => ?_
      exact S.noBothUsesPair125 rs (S.usesOfScale124 fr.hj (c := T2) (by omega) (C.memLin5 (ca := 0) (cx := X) (ci := n2) (cj := 0) (ck := L2) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
        (S.usesOfScale124 fr.ha (c := u) (by omega) (C.memLin5 (ca := 0) (cx := v) (ci := 0) (cj := 0) (ck := w) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
    subst zraj
    have hX : X ≤ g + 2 := by
      refine Classical.byContradiction fun hc => ?_
      have mm := C.memLin5 (ca := 0) (cx := X - (g + 2)) (ci := n2) (cj := 0) (ck := L2) (by omega) (by omega) (by omega) (by omega) (by omega)
      have pos : 0 < 0 * a + (X - (g + 2)) * x + n2 * i + 0 * j + L2 * k := by
        have := posMul123 fr.hx (c := X - (g + 2)) (by omega)
        have := Int.mul_nonneg (show (0 : Int) ≤ n2 by omega) (show (0 : Int) ≤ i by have := fr.hi.2.1; omega)
        have := Int.mul_nonneg (show (0 : Int) ≤ L2 by omega) (show (0 : Int) ≤ k by have := fr.hk.2.1; omega)
        omega
      have mp := C.hp.1.2 _ mm pos
      exact hr.1.1 (by
        have e : r = p + (0 * a + (X - (g + 2)) * x + n2 * i + 0 * j + L2 * k) := by
          simp only [Int.sub_mul, Int.add_mul] at *; omega
        rw [e]; exact mp)
    have s71 : n2 ≤ K := by
      refine Classical.byContradiction fun hc => ?_
      exact C.notMemF (ca := - A + u - 1) (cx := X + v + 2) (ci := - K + n2 - 1) (cj := W) (ck := L2 + w)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
    have s72 : L2 = 0 := by
      refine Classical.byContradiction fun hc => ?_
      exact C.notMemF (ca := - A + u - 2) (cx := X + g + v + 2) (ci := n2) (cj := 0) (ck := L2 + w - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
    -- (s73)
    exact C.notMemF (ca := bt - 1) (cx := - X + g + 2) (ci := R - n2) (cj := 0) (ck := - L2 + Sk - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have zrij : ij = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact S.noBothUsesPair125 rs (S.usesOfScale124 fr.hj (c := ij) (by omega) (C.memLin5 (ca := ia) (cx := 0) (ci := 0) (cj := 0) (ck := ik) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
      (S.usesOfScale124 fr.hi (c := n) (by omega) (C.memLin5 (ca := u) (cx := v) (ci := 0) (cj := 0) (ck := w) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
  subst zrij
  have s74 : U ≤ ik := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := bt - ia) (cx := 0) (ci := 0) (cj := T + W + 1) (ck := U - ik - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s75 : v = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := ia + u) (cx := v - 1) (ci := K + n - 1) (cj := 0) (ck := ik + w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s76 : u + ia < A := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF C.hq.1 (ca := - A + ia + u) (cx := v) (ci := n - 1) (cj := 0) (ck := ik + w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s77 : R ≤ n := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := r + k) (u := i) (S.critNU127 fr.ha fr.hi (Ne.symm D5.ai) ca' erb0) (ca := A - u - 1) (cx := - v) (ci := R - n - 1) (cj := 0) (ck := Sk - w + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s78 : w = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := - A + bt + u) (cx := v + 2) (ci := - K + n - 1) (cj := W) (ck := w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s79 : K + K < n := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := r + k) (u := j) (S.critNU127 fr.ha fr.hj (Ne.symm D5.aj) ca' erb0) (ca := A + Ca - u) (cx := g - v - 1) (ci := K + K - n) (cj := 0) (ck := - w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s80 : n ≤ R + 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + j) (u := i) (fun hu => by rcases upjOnly _ fr.hi hu with h0 | h1 <;> first | exact (Ne.symm D5.ai) ‹_› | exact D5.ik ‹_›) (ca := ia + u + 1) (cx := v) (ci := - R + n - 2) (cj := 0) (ck := - Sk + ik + w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s81 : W ≤ T := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Ca + ia + u + 1) (cx := v + 1) (ci := n - 2) (cj := - T + W - 1) (ck := - U + ik + w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have := tw (by omega)
  omega


/-- **§3 of E98-Q**: if `A ≤ E`, column `a` is empty. -/
theorem q3_127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) (hAE : F.A ≤ F.E) : ¬ S.FullAt a := by
  rintro ⟨r, b, er⟩
  have fr := F.C.fr
  obtain ⟨hr, hb, β, ca', erb⟩ := (S.entryIff fr.ha).mp er
  rw [multValue] at erb
  rcases fr.gen b hb with h | h | h | h | h <;> subst h
  · exact q3i127 F hAE er hr ca' erb
  · exact S.noLoop er.1.1 _ (S.atSingle er.1.1 fr.ha er.2.2)
  · exact q3x127 F hAE er hr ca' erb
  · exact q3j127 F hAE er hr ca' erb
  · exact q3k127 F hAE er hr ca' erb

end
end P20.NS
