module

public import P20.SingleCell.Q1_127

@[expose] public section

/-!
# E127Q Q2_127: §2 of E98-Q (A > E, reflect column j)

Lean version of `E98/proofs/pair.md` (E98-Q, the residual selection `S24` of E88 global).
Only the standard axioms are used.
-/
namespace P20.NS
noncomputable section
open Classical
variable {S : NS}
set_option maxHeartbeats 4000000
/-- §2 (A > E), input x of column j. -/
theorem q2x127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) (hAE : F.E < F.A) {r : Int} {β : Nat}
    (er : S.Entry r x j) (hr : S.P r) (cj : S.Critical j (β + 1)) (erb : r + x = (β : Int) * j) :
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
  have s14 : U < D := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := A - E - 1) (cx := L + L + g - 2) (ci := B) (cj := T + 1) (ck := - D + U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s15 : W ≤ T := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + i) (u := a) (fun hu => by rcases upiOnly _ fr.ha hu with h0 | h1 <;> first | exact D5.ax ‹_› | exact D5.aj ‹_›) (ca := Ca + E) (cx := 1) (ci := 0) (cj := - T + W - 1) (ck := D - U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have hT : T = W := by omega
  subst T
  have hR : R = K + 1 := tw rfl
  subst R
  simp only [Int.add_mul, Int.one_mul] at hqa
  have erb0 := erb
  obtain ⟨bt, hbt⟩ : ∃ bt : Int, bt = (β : Int) := ⟨_, rfl⟩
  rw [← hbt] at erb
  have hs := S.reflect C.t.asym hr
  obtain ⟨s, hsd⟩ : ∃ s, s = S.F - r := ⟨_, rfl⟩
  rw [← hsd] at hs
  have rs : r + s = S.F := by omega
  have hb1 : 1 ≤ bt := posCoef127 fr.hj.2.1 (by have := S.pfPositive hr.1; have := fr.hx.2.1; omega) erb
  have hbN : W + 2 < bt := by
    refine Classical.byContradiction fun hc => ?_
    have u := S.mixedEntry125 fr.hj cj (c := W + 2) (u := (K - 1) * i) (v := p + k) (by omega)
      (S.scaleMem fr.hi.1 (by omega)) (posMul123 fr.hi (by omega))
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at *; omega) er
    rcases upkOnly _ fr.hx u with h | h
    · exact D5.xi h
    · exact D5.xj h
  obtain ⟨u, v, n, cj0, w, hu0, hv0, hn0, hcj00, hw0, hwsj⟩ := word5_123 fr (hs.1.2 j fr.hj.1 fr.hj.2.1)
  have zsj : cj0 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := u) (cx := v) (ci := n) (cj := cj0 - 1) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zsj
  have zsjx : v = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact S.noBothUsesPair125 rs (S.usesOfScale124 fr.hj (c := bt) hb1 S.zero (by omega))
      (S.usesOfScale124 fr.hx (c := v) (by omega) (C.memLin5 (ca := u) (cx := 0) (ci := n) (cj := 0) (ck := w) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
  subst zsjx
  obtain ⟨ya, yx, yi, yj, yk, hya0, hyx0, hyi0, hyj0, hyk0, hwsx⟩ := word5_123 fr (hs.1.2 x fr.hx.1 fr.hx.2.1)
  have s16 : n < K := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := u) (cx := L - 1) (ci := - K + n) (cj := bt - 2) (ck := w + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s17 : w < U := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + a) (u := j) (fun hu => (Ne.symm D5.xj) (C.cell.2.2 _ fr.hj hu)) (ca := u + 1) (cx := 0) (ci := n) (cj := - W + bt - 2) (ck := - U + w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s18 : E + Ca < u := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Ca + E - u + ya) (cx := g + yx - 1) (ci := K - n + yi) (cj := yj) (ck := D - w + yk - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  -- (s19)
  exact C.notMemF (ca := u - 1) (cx := L + g - 1) (ci := n + 1) (cj := - W + bt - 2) (ck := w)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)


/-- §2 (A > E), input k of column j. -/
theorem q2k127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) (hAE : F.E < F.A) {r : Int} {β : Nat}
    (er : S.Entry r k j) (hr : S.P r) (cj : S.Critical j (β + 1)) (erb : r + k = (β : Int) * j) :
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
  have s14 : U < D := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := A - E - 1) (cx := L + L + g - 2) (ci := B) (cj := T + 1) (ck := - D + U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s15 : W ≤ T := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + i) (u := a) (fun hu => by rcases upiOnly _ fr.ha hu with h0 | h1 <;> first | exact D5.ax ‹_› | exact D5.aj ‹_›) (ca := Ca + E) (cx := 1) (ci := 0) (cj := - T + W - 1) (ck := D - U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have hT : T = W := by omega
  subst T
  have hR : R = K + 1 := tw rfl
  subst R
  simp only [Int.add_mul, Int.one_mul] at hqa
  have erb0 := erb
  obtain ⟨bt, hbt⟩ : ∃ bt : Int, bt = (β : Int) := ⟨_, rfl⟩
  rw [← hbt] at erb
  have hs := S.reflect C.t.asym hr
  obtain ⟨s, hsd⟩ : ∃ s, s = S.F - r := ⟨_, rfl⟩
  rw [← hsd] at hs
  have rs : r + s = S.F := by omega
  have hb1 : 1 ≤ bt := posCoef127 fr.hj.2.1 (by have := S.pfPositive hr.1; have := fr.hk.2.1; omega) erb
  have hbN : W + 2 < bt := by
    refine Classical.byContradiction fun hc => ?_
    have u := S.mixedEntry125 fr.hj cj (c := W + 2) (u := (K - 1) * i) (v := p + k) (by omega)
      (S.scaleMem fr.hi.1 (by omega)) (posMul123 fr.hi (by omega))
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at *; omega) er
    rcases upkOnly _ fr.hk u with h | h
    · exact (Ne.symm D5.ik) h
    · exact (Ne.symm D5.jk) h
  obtain ⟨u, v, n, cj0, w, hu0, hv0, hn0, hcj00, hw0, hwsj⟩ := word5_123 fr (hs.1.2 j fr.hj.1 fr.hj.2.1)
  have zsj : cj0 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := u) (cx := v) (ci := n) (cj := cj0 - 1) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zsj
  have zsjk : w = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact S.noBothUsesPair125 rs (S.usesOfScale124 fr.hj (c := bt) hb1 S.zero (by omega))
      (S.usesOfScale124 fr.hk (c := w) (by omega) (C.memLin5 (ca := u) (cx := v) (ci := n) (cj := 0) (ck := 0) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
  subst zsjk
  obtain ⟨ya, yx, yi, yj, yk, hya0, hyx0, hyi0, hyj0, hyk0, hwsx⟩ := word5_123 fr (hs.1.2 x fr.hx.1 fr.hx.2.1)
  have s20 : v < L := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := E + u) (cx := - L + v) (ci := n + 1) (cj := - W + bt - 3) (ck := D - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s21 : n ≤ K - 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := u) (cx := L + v) (ci := - K + n) (cj := bt - 2) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s22 : u ≤ Ca + 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := - Ca + u - 2) (cx := v) (ci := K + n + 2) (cj := - W + bt - 1) (ck := Sk - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s23 : g ≤ v := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Ca + E - u + ya) (cx := g - v + yx - 1) (ci := K - n + yi) (cj := yj) (ck := D + yk - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s24 : u < Ca + 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + k) (u := x) (fun hu => by rcases upkOnly _ fr.hx hu with h0 | h1 <;> first | exact D5.xi ‹_› | exact D5.xj ‹_›) (ca := - Ca + u - 1) (cx := v - 1) (ci := n + 1) (cj := - W + bt - 1) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  -- (s25)
  exact C.notUsesLin5 (v := r + k) (u := x) (S.critNU127 fr.hj fr.hx D5.xj cj erb0) (ca := Ca - u) (cx := L + g - v - 1) (ci := K - n - 1) (cj := W + 2) (ck := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)


/-- §2 (A > E), input i of column j. -/
theorem q2i127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) (hAE : F.E < F.A) {r : Int} {β : Nat}
    (er : S.Entry r i j) (hr : S.P r) (cj : S.Critical j (β + 1)) (erb : r + i = (β : Int) * j) :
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
  have s14 : U < D := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := A - E - 1) (cx := L + L + g - 2) (ci := B) (cj := T + 1) (ck := - D + U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s15 : W ≤ T := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + i) (u := a) (fun hu => by rcases upiOnly _ fr.ha hu with h0 | h1 <;> first | exact D5.ax ‹_› | exact D5.aj ‹_›) (ca := Ca + E) (cx := 1) (ci := 0) (cj := - T + W - 1) (ck := D - U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have hT : T = W := by omega
  subst T
  have hR : R = K + 1 := tw rfl
  subst R
  simp only [Int.add_mul, Int.one_mul] at hqa
  have erb0 := erb
  obtain ⟨bt, hbt⟩ : ∃ bt : Int, bt = (β : Int) := ⟨_, rfl⟩
  rw [← hbt] at erb
  have hs := S.reflect C.t.asym hr
  obtain ⟨s, hsd⟩ : ∃ s, s = S.F - r := ⟨_, rfl⟩
  rw [← hsd] at hs
  have rs : r + s = S.F := by omega
  have hb1 : 1 ≤ bt := posCoef127 fr.hj.2.1 (by have := S.pfPositive hr.1; have := fr.hi.2.1; omega) erb
  have hbM : W + W + 1 < bt := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := 0) (cx := L - 1) (ci := 0) (cj := W + W - bt + 1) (ck := U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  obtain ⟨u, v, n, cj0, w, hu0, hv0, hn0, hcj00, hw0, hwsj⟩ := word5_123 fr (hs.1.2 j fr.hj.1 fr.hj.2.1)
  have zsj : cj0 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := u) (cx := v) (ci := n) (cj := cj0 - 1) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zsj
  have zsji : n = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact S.noBothUsesPair125 rs (S.usesOfScale124 fr.hj (c := bt) hb1 S.zero (by omega))
      (S.usesOfScale124 fr.hi (c := n) (by omega) (C.memLin5 (ca := u) (cx := v) (ci := 0) (cj := 0) (ck := w) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
  subst zsji
  obtain ⟨ca0, X, n2, T2, L2, hca00, hX0, hn20, hT20, hL20, hwsa⟩ := word5_123 fr (hs.1.2 a fr.ha.1 fr.ha.2.1)
  have zsa : ca0 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := ca0 - 1) (cx := X) (ci := n2) (cj := T2) (ck := L2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zsa
  have s26 : u = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := u - 1) (cx := L + g + v) (ci := 0) (cj := - W + bt - 2) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s27 : v < L := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF C.hq.1 (ca := u) (cx := - L + v) (ci := 0) (cj := - W + bt - 2) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s28 : w ≤ U := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + i) (u := k) (fun hu => by rcases upiOnly _ fr.hk hu with h0 | h1 <;> first | exact (Ne.symm D5.xk) ‹_› | exact (Ne.symm D5.jk) ‹_›) (ca := u) (cx := v + 1) (ci := 0) (cj := - W + bt - 1) (ck := - U + w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s29 : X + g < v := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Ca + E - u - 1) (cx := X + g - v) (ci := K + n2) (cj := T2) (ck := D + L2 - w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s30 : L2 < w := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := q + i) (u := x) (fun hu => by rcases uqiOnly _ fr.hx hu with h0 | h1 <;> first | exact (Ne.symm D5.ax) ‹_› | exact D5.xj ‹_›) (ca := Ca - u - 1) (cx := L + X + g - v - 1) (ci := n2 + 1) (cj := T2) (ck := L2 - w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s31 : T2 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Ca + E - u - 1) (cx := L + X + g - v) (ci := n2) (cj := T2 - 1) (ck := D + L2 - w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s32 : K - 1 < n2 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF C.hp.1 (ca := u + 1) (cx := - X + v) (ci := K - n2 - 1) (cj := - T2 + W + 1) (ck := - L2 + w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  -- (s33)
  exact C.notMemF (ca := E - 1) (cx := X) (ci := - K + n2) (cj := T2 - W + bt - 3) (ck := D + L2 + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)


/-- §2 (A > E), input a of column j. -/
theorem q2a127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) (hAE : F.E < F.A) {r : Int} {β : Nat}
    (er : S.Entry r a j) (hr : S.P r) (cj : S.Critical j (β + 1)) (erb : r + a = (β : Int) * j) :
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
  have s14 : U < D := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := A - E - 1) (cx := L + L + g - 2) (ci := B) (cj := T + 1) (ck := - D + U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s15 : W ≤ T := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + i) (u := a) (fun hu => by rcases upiOnly _ fr.ha hu with h0 | h1 <;> first | exact D5.ax ‹_› | exact D5.aj ‹_›) (ca := Ca + E) (cx := 1) (ci := 0) (cj := - T + W - 1) (ck := D - U)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have hT : T = W := by omega
  subst T
  have hR : R = K + 1 := tw rfl
  subst R
  simp only [Int.add_mul, Int.one_mul] at hqa
  have erb0 := erb
  obtain ⟨bt, hbt⟩ : ∃ bt : Int, bt = (β : Int) := ⟨_, rfl⟩
  rw [← hbt] at erb
  have hs := S.reflect C.t.asym hr
  obtain ⟨s, hsd⟩ : ∃ s, s = S.F - r := ⟨_, rfl⟩
  rw [← hsd] at hs
  have rs : r + s = S.F := by omega
  have hb1 : 1 ≤ bt := posCoef127 fr.hj.2.1 (by have := S.pfPositive hr.1; have := fr.ha.2.1; omega) erb
  have hbN : W + 2 < bt := by
    refine Classical.byContradiction fun hc => ?_
    have u := S.mixedEntry125 fr.hj cj (c := W + 2) (u := (K - 1) * i) (v := p + k) (by omega)
      (S.scaleMem fr.hi.1 (by omega)) (posMul123 fr.hi (by omega))
      (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at *; omega) er
    rcases upkOnly _ fr.ha u with h | h
    · exact D5.ai h
    · exact D5.aj h
  obtain ⟨u, v, ci0, t, w, hu0, hv0, hci00, ht0, hw0, hwsi⟩ := word5_123 fr (hs.1.2 i fr.hi.1 fr.hi.2.1)
  have zsi : ci0 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := u) (cx := v) (ci := ci0 - 1) (cj := t) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zsi
  obtain ⟨y, z, n, h, ck0, hy0, hz0, hn0, hh0, hck00, hwsk⟩ := word5_123 fr (hs.1.2 k fr.hk.1 fr.hk.2.1)
  have zsk : ck0 = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hs.1 (ca := y) (cx := z) (ci := n) (cj := h) (ck := ck0 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zsk
  obtain ⟨ka, kx, ki, kj, kk, hka0, hkx0, hki0, hkj0, hkk0, hwrk⟩ := word5_123 fr (hr.1.2 k fr.hk.1 fr.hk.2.1)
  have zrk : kk = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemPF hr.1 (ca := ka) (cx := kx) (ci := ki) (cj := kj) (ck := kk - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  subst zrk
  have s34 : v ≤ L := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := q + a) (u := x) (fun hu => by rcases uqaOnly _ fr.hx hu with h0 | h1 <;> first | exact D5.xi ‹_› | exact D5.xk ‹_›) (ca := u) (cx := - L + v - 1) (ci := 0) (cj := - W + bt + t - 1) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s35 : u ≤ Ca + 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + x) (u := j) (fun hu => by rcases upxOnly _ fr.hj hu with h0 | h1 <;> first | exact (Ne.symm D5.aj) ‹_› | exact (Ne.symm D5.ij) ‹_›) (ca := - Ca + u - 2) (cx := v + 1) (ci := 0) (cj := - W + bt + t - 1) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s36 : w ≤ U := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Ca + u - 1) (cx := g + v + 1) (ci := K - 1) (cj := - W + bt + t) (ck := - U + w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s37 : y ≤ Ca + 2 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := p + k) (u := a) (fun hu => by rcases upkOnly _ fr.ha hu with h0 | h1 <;> first | exact D5.ai ‹_› | exact D5.aj ‹_›) (ca := - Ca + y - 3) (cx := z) (ci := n + 1) (cj := - W + bt + h) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s38 : n < K - 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notUsesLin5 (v := q + a) (u := j) (fun hu => by rcases uqaOnly _ fr.hj hu with h0 | h1 <;> first | exact (Ne.symm D5.ij) ‹_› | exact D5.jk ‹_›) (ca := y) (cx := z) (ci := - K + n + 1) (cj := - W + bt + h - 3) (ck := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s39 : z < L := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := E + y - 1) (cx := - L + z) (ci := n + 1) (cj := - W + bt + h - 2) (ck := D - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s40 : h ≤ t + 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Ca + E - u + y) (cx := L + g - v + z) (ci := n + 1) (cj := h - t - 2) (ck := D - w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s41 : u + Ca < y := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Ca + u - y) (cx := L + g + v - z) (ci := K - n - 2) (cj := W - h + t + 1) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s42 : z + kx < 1 := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := - Ca + ka + y - 1) (cx := kx + z - 1) (ci := ki + n + 1) (cj := h + kj) (ck := U - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s43 : t < h := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := A + Ca + u - y) (cx := g + v - z - 1) (ci := B + K - n - 1) (cj := - h + t) (ck := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s44 : 0 < v := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := E - u + y - 1) (cx := - v + z) (ci := K + n + 2) (cj := h - t - 1) (ck := D + Sk - w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have s45 : U ≤ w := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := - u + y - 1) (cx := L + L + g - v + z - 1) (ci := n + 1) (cj := W + h - t) (ck := U - w - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  have hkx : kx = 0 := by omega
  subst hkx
  -- r + k avoids i, since s + i uses k
  have hki : ki = 0 := by
    refine Classical.byContradiction fun hc => ?_
    exact S.noBothUsesPair125 rs (S.usesOfScale124 fr.hi (c := ki) (by omega) (C.memLin5 (ca := ka) (cx := 0) (ci := 0) (cj := kj) (ck := 0) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
      (S.usesOfScale124 fr.hk (c := w) (by omega) (C.memLin5 (ca := u) (cx := v) (ci := 0) (cj := t) (ck := 0) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega))
  subst hki
  -- the j-coefficient of r + k is below β (else k - a ∈ S)
  have hkj : kj < bt := by
    refine Classical.byContradiction fun hc => ?_
    have mm := C.memLin5 (ca := ka) (cx := 0) (ci := 0) (cj := kj - bt) (ck := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    have ekm : ka * a + 0 * x + 0 * i + (kj - bt) * j + 0 * k = k - a := by
      simp only [Int.sub_mul] at *; omega
    rw [ekm] at mm
    rcases fr.hk.2.2 a (k - a) fr.ha.1 mm (by omega) with h | h
    · have := fr.ha.2.1; omega
    · exact D5.ak (by omega)
  have s46 : E + Ca ≤ ka := by
    refine Classical.byContradiction fun hc => ?_
    exact C.notMemF (ca := Ca + E - ka - 1) (cx := g) (ci := K) (cj := bt - kj - 1) (ck := D)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)
  -- (s47)
  exact C.notMemF (ca := - Ca + ka + u - 1) (cx := v - 1) (ci := 0) (cj := kj + t) (ck := U + w - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by (try simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.zero_mul, Int.mul_add, Int.mul_sub, Int.mul_one]) <;> omega)

/-- **§2 of E98-Q**: if `A > E`, column `j` is empty. -/
theorem q2_127 {l g0 : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormQData127 S l g0 p q a x i j k m) (hAE : F.E < F.A) : ¬ S.FullAt j := by
  rintro ⟨r, b, er⟩
  have fr := F.C.fr
  have D5 : Dist5 a x i j k := Dist5.of F.C.neAtoms
  obtain ⟨hr, hb, β, cj, erb⟩ := (S.entryIff fr.hj).mp er
  rw [multValue] at erb
  rcases fr.gen b hb with h | h | h | h | h <;> subst h
  · exact q2i127 F hAE er hr cj erb
  · exact q2a127 F hAE er hr cj erb
  · exact q2x127 F hAE er hr cj erb
  · exact S.noLoop er.1.1 _ (S.atSingle er.1.1 fr.hj er.2.2)
  · exact q2k127 F hAE er hr cj erb

end
end P20.NS
