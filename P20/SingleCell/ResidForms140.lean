module

public import P20.SingleCell.Resid123
public import P20.SingleCell.FormDE123
public import P20.SingleCell.Final127Q

@[expose] public section

/-!
# E140R ResidForms140: the 33 residual selections of E88, one lemma per family

Same 33 statements `resS0 … resS32` as `E123A/proofs/ResidForms123.lean`.  A selection enters its
family through a Boolean condition on its table and words (`okA … okQ`), checked by `decide`.
Rows are numbered `0..4` for `p + (a,x,i,j,k)` and `5..9` for `q + (a,x,i,j,k)`; letters `a,x,i,j,k`
are `0..4`.
-/
namespace P20.Chk.R140
open P20 P20.NS P20.Chk
variable {S : NS} {l g : List Int} {p q a x i j k : Int} {m : Nat}
variable {T : Tab} {sel : List (List (List Nat))}

/-! ## Reading words and supports -/

/-- Row `r` has a word in the letters `c,d`; a letter marked `true` must occur. -/
def wd2 (sel : List (List (List Nat))) (r c d : Nat) (lc ld : Bool) : Bool :=
  (sel.getD r []).contains [c, d] || (!ld && (sel.getD r []).contains [c]) ||
    (!lc && (sel.getD r []).contains [d])

/-- Row `r` has a word in the letters `c,d,e`; a letter marked `true` must occur. -/
def wd3 (sel : List (List (List Nat))) (r c d e : Nat) (lc ld le : Bool) : Bool :=
  (sel.getD r []).contains [c, d, e] || (!le && wd2 sel r c d lc ld) ||
    (!ld && wd2 sel r c e lc le) || (!lc && wd2 sel r d e ld le)

/-- Row `r` of the table uses only `c` and `d`. -/
def onl (T : Tab) (r c d : Nat) : Bool :=
  decide (r < 10) && (List.range 5).all fun n => !(bget (T.getD r []) n) || n == c || n == d

/-- Row `r` of the table uses only `c`, `d` and `e`. -/
def onl3 (T : Tab) (r c d e : Nat) : Bool :=
  decide (r < 10) && (List.range 5).all fun n => !(bget (T.getD r []) n) || n == c || n == d || n == e

/-- Whether row `r` of the table uses `c`. -/
def has (T : Tab) (r c : Nat) (b : Bool) : Bool :=
  decide (r < 10) && decide (c < 5) && bget (T.getD r []) c == b

/-- The words of the selection `sel` are realised. -/
def Words (a x i j k p q : Int) (sel : List (List (List Nat))) : Prop :=
  ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i j k) p q r sw cs

theorem getW2 (hr : Words a x i j k p q sel) {r c d : Nat} {lc ld : Bool}
    (h : wd2 sel r c d lc ld = true) : ∃ A B : Int, cond lc 1 0 ≤ A ∧ cond ld 1 0 ≤ B ∧
      rv p q a x i j k r = A * atomF a x i j k c + B * atomF a x i j k d := by
  simp only [wd2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  have le1 : ∀ (l : Bool) (A : Int), 1 ≤ A → cond l 1 0 ≤ A := by
    intro l A h; cases l <;> simp <;> omega
  rcases h with (h | ⟨rfl, h⟩) | ⟨rfl, h⟩
  · obtain ⟨A, B, hA, hB, e⟩ := rowWord2 (hr r _ h)
    exact ⟨A, B, le1 _ _ hA, le1 _ _ hB, e⟩
  · obtain ⟨A, hA, e⟩ := rowWord1 (hr r _ h)
    exact ⟨A, 0, le1 _ _ hA, Int.le_refl _, by rw [Int.zero_mul, Int.add_zero]; exact e⟩
  · obtain ⟨B, hB, e⟩ := rowWord1 (hr r _ h)
    exact ⟨0, B, Int.le_refl _, le1 _ _ hB, by rw [Int.zero_mul, Int.zero_add]; exact e⟩

theorem getW3 (hr : Words a x i j k p q sel) {r c d e : Nat} {lc ld le : Bool}
    (h : wd3 sel r c d e lc ld le = true) :
    ∃ A B D : Int, cond lc 1 0 ≤ A ∧ cond ld 1 0 ≤ B ∧ cond le 1 0 ≤ D ∧
      rv p q a x i j k r =
        A * atomF a x i j k c + B * atomF a x i j k d + D * atomF a x i j k e := by
  simp only [wd3, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  have le1 : ∀ (l : Bool) (A : Int), 1 ≤ A → cond l 1 0 ≤ A := by
    intro l A h; cases l <;> simp <;> omega
  rcases h with ((h | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩
  · obtain ⟨A, B, D, hA, hB, hD, e⟩ := rowWord3 (hr r _ h)
    exact ⟨A, B, D, le1 _ _ hA, le1 _ _ hB, le1 _ _ hD, e⟩
  · obtain ⟨A, B, hA, hB, e⟩ := getW2 hr h
    exact ⟨A, B, 0, hA, hB, Int.le_refl _, by rw [Int.zero_mul, Int.add_zero]; exact e⟩
  · obtain ⟨A, B, hA, hB, e⟩ := getW2 hr h
    exact ⟨A, 0, B, hA, Int.le_refl _, hB, by rw [Int.zero_mul, Int.add_zero]; exact e⟩
  · obtain ⟨A, B, hA, hB, e⟩ := getW2 hr h
    exact ⟨0, A, B, Int.le_refl _, hA, hB, by rw [Int.zero_mul, Int.zero_add]; exact e⟩

/-- `getW2` with the two letters exchanged. -/
theorem getV2 (hr : Words a x i j k p q sel) {r c d : Nat} {lc ld : Bool}
    (h : wd2 sel r c d lc ld = true) : ∃ B A : Int, cond ld 1 0 ≤ B ∧ cond lc 1 0 ≤ A ∧
      rv p q a x i j k r = B * atomF a x i j k d + A * atomF a x i j k c := by
  obtain ⟨A, B, hA, hB, e⟩ := getW2 hr h
  exact ⟨B, A, hB, hA, e.trans (Int.add_comm _ _)⟩

theorem getOnl3 (fr : S.Frame a x i j k) (tg : tabOf S a x i j k p q = T) {r c d e : Nat}
    (h : onl3 T r c d e = true) : ∀ z, S.Atom z → S.Uses (rv p q a x i j k r) z →
      z = atomF a x i j k c ∨ z = atomF a x i j k d ∨ z = atomF a x i j k e := by
  intro z hz u
  simp only [onl3, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨n, hn, hb, rfl⟩ := onlyOf fr _ (T.getD r []) (by rw [← tg, tabOf_get S p q r h.1]) z hz u
  rcases h.2 n hn with ((h | rfl) | rfl) | rfl
  · rw [h] at hb; cases hb
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem getOnl (fr : S.Frame a x i j k) (tg : tabOf S a x i j k p q = T) {r c d : Nat}
    (h : onl T r c d = true) : ∀ z, S.Atom z → S.Uses (rv p q a x i j k r) z →
      z = atomF a x i j k c ∨ z = atomF a x i j k d := by
  intro z hz u
  have h3 : onl3 T r c d d = true := by simpa [onl, onl3, or_assoc] using h
  exact (getOnl3 fr tg h3 z hz u).imp_right (fun h => h.elim id id)

theorem getHas (tg : tabOf S a x i j k p q = T) {r c : Nat} {b : Bool}
    (h : has T r c b = true) : S.Uses (rv p q a x i j k r) (atomF a x i j k c) ↔ b = true := by
  simp only [has, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [← h.2, ← tg, tabOf_get S p q r h.1.1]
  exact (bget_U5 S _ c h.1.2).symm

/-! ## Family A (S0–S10, S21) -/

def okA (T : Tab) (sel : List (List (List Nat))) : Bool :=
  ((sel.getD 1 []).contains [0] || wd2 sel 1 0 2 true false && wd3 sel 3 0 2 4 false true false) &&
  wd2 sel 2 3 4 true true && wd2 sel 4 1 3 true true && wd2 sel 5 2 4 true true &&
  wd2 sel 6 2 3 true true && wd2 sel 7 0 4 true true && wd2 sel 8 0 1 true true &&
  wd3 sel 9 0 1 3 true true false && has T 1 2 true && onl T 1 0 2 && onl T 2 3 4 && onl T 4 1 3 &&
  onl T 5 2 4 && onl T 6 2 3 && onl T 7 0 4 && onl T 8 0 1 &&
  onl3 T 9 0 1 3

theorem resA (C : S.SingleCell125 l g p q a x i j k m) (tg : tabOf S a x i j k p q = T)
    (hr : Words a x i j k p q sel) (ok : okA T sel = true) : False := by
  simp only [okA, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w4⟩, w5⟩, w6⟩, w7⟩, w8⟩, w9⟩, u⟩, o1⟩, o2⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩ := ok
  have h1 : ∃ A B : Int, 1 ≤ A ∧ 0 ≤ B ∧ p + x = A * a + B * i ∧ (1 ≤ B → ∃ Pja Pji Pjk : Int,
      0 ≤ Pja ∧ 1 ≤ Pji ∧ 0 ≤ Pjk ∧ p + j = Pja * a + Pji * i + Pjk * k) := by
    rcases Bool.or_eq_true _ _ |>.mp w1 with h | h
    · obtain ⟨A, hA, e⟩ := rowWord1 (hr 1 _ (List.contains_iff_mem.mp h))
      exact ⟨A, 0, hA, Int.le_refl _, by rw [Int.zero_mul, Int.add_zero]; exact e,
        fun h => absurd h (by omega)⟩
    · obtain ⟨h, h'⟩ := Bool.and_eq_true _ _ |>.mp h
      obtain ⟨A, B, hA, hB, e⟩ := getW2 hr h
      exact ⟨A, B, hA, hB, e, fun _ => getW3 hr h'⟩
  obtain ⟨A, B, hA, hB, e1, pj⟩ := h1
  obtain ⟨C', D, hC, hD, e2⟩ := getW2 hr w2
  obtain ⟨L, M, hL, hM, e4⟩ := getW2 hr w4
  obtain ⟨N, O, hN, hO, e5⟩ := getW2 hr w5
  obtain ⟨T', U, hT, hU, e6⟩ := getW2 hr w6
  obtain ⟨V, W, hV, hW, e7⟩ := getW2 hr w7
  obtain ⟨R, S', hR, hS, e8⟩ := getW2 hr w8
  obtain ⟨Y, Z, J, hY, hZ, hJ, e9⟩ := getW3 hr w9
  exact noFormA125 {
    C := C, A := A, B := B, C' := C', D := D, L := L, M := M, N := N, O := O, T := T', U := U
    V := V, W := W, R := R, S' := S', Y := Y, Z := Z, J := J
    hA1 := hA, hB0 := hB, hC1 := hC, hD1 := hD, hL1 := hL, hM1 := hM, hN1 := hN, hO1 := hO
    hT1 := hT, hU1 := hU, hV1 := hV, hW1 := hW, hR1 := hR, hS1 := hS, hY1 := hY, hZ1 := hZ, hJ0 := hJ
    hpx := e1, hpi := e2, hpk := e4, hqa := e5, hqx := e6, hqi := e7, hqj := e8, hqk := e9
    upxI := (getHas tg u).mpr rfl
    upxOnly := getOnl C.fr tg o1, upiOnly := getOnl C.fr tg o2, upkOnly := getOnl C.fr tg o4
    uqaOnly := getOnl C.fr tg o5, uqxOnly := getOnl C.fr tg o6, uqiOnly := getOnl C.fr tg o7
    uqjOnly := getOnl C.fr tg o8
    uqkOnly := getOnl3 C.fr tg o9
    hpjI := pj }

/-! ## Family B (S14–S20, S22) -/

def okB (T : Tab) (sel : List (List (List Nat))) : Bool :=
  wd2 sel 1 0 2 true true && wd2 sel 2 3 4 true true && wd2 sel 3 2 4 true true &&
  wd2 sel 4 1 3 true true && wd3 sel 5 2 3 4 false false true && wd3 sel 5 2 3 4 false true false &&
  wd2 sel 6 2 3 false true && wd2 sel 7 0 4 true true && wd2 sel 8 0 1 true true &&
  wd2 sel 9 0 1 true true &&
  (wd3 sel 5 2 3 4 true false false || (sel.getD 6 []).contains [2] && (sel.getD 6 []).contains [3]) &&
  onl T 1 0 2 && onl T 2 3 4 && onl T 3 2 4 && onl T 4 1 3 && onl T 6 2 3 && onl T 7 0 4 &&
  onl T 8 0 1 && onl T 9 0 1

theorem resB (C : S.SingleCell125 l g p q a x i j k m) (tg : tabOf S a x i j k p q = T)
    (hr : Words a x i j k p q sel) (ok : okB T sel = true) :
    Nonempty (FormBData125 S l g p q a x i j k m) := by
  simp only [okB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w5'⟩, w6⟩, w7⟩, w8⟩, w9⟩, sp⟩, o1⟩, o2⟩, o3⟩, o4⟩, o6⟩, o7⟩, o8⟩, o9⟩ := ok
  obtain ⟨A, B, hA, hB, e1⟩ := getW2 hr w1
  obtain ⟨C', D, hC, hD, e2⟩ := getW2 hr w2
  obtain ⟨E, H, hE, hH, e3⟩ := getW2 hr w3
  obtain ⟨L, M, hL, hM, e4⟩ := getW2 hr w4
  obtain ⟨Ki, Kj, Kk, hKi, hKj, hKk, e5⟩ := getW3 hr w5
  obtain ⟨Ji, Jj, Jk, hJi, hJj, hJk, e5'⟩ := getW3 hr w5'
  obtain ⟨Xi, Xj, hXi, hXj, e6⟩ := getW2 hr w6
  obtain ⟨V, W, hV, hW, e7⟩ := getW2 hr w7
  obtain ⟨R, S', hR, hS, e8⟩ := getW2 hr w8
  obtain ⟨Y, Z, hY, hZ, e9⟩ := getW2 hr w9
  exact ⟨{
    C := C, A := A, B := B, C' := C', D := D, E := E, H := H, L := L, M := M, V := V, W := W
    R := R, S' := S', Y := Y, Z := Z
    Qak_i := Ki, Qak_j := Kj, Qak_k := Kk, Qaj_i := Ji, Qaj_j := Jj, Qaj_k := Jk
    Qxj_i := Xi, Qxj_j := Xj
    hA1 := hA, hB1 := hB, hC1 := hC, hD1 := hD, hE1 := hE, hH1 := hH, hL1 := hL, hM1 := hM
    hV1 := hV, hW1 := hW, hR1 := hR, hS1 := hS, hY1 := hY, hZ1 := hZ
    hQak_i := hKi, hQak_j := hKj, hQak_k := hKk, hQaj_i := hJi, hQaj_j := hJj, hQaj_k := hJk
    hQxj_i := hXi, hQxj_j := hXj
    hpx := e1, hpi := e2, hpj := e3, hpk := e4, hqak := e5, hqaj := e5', hqxj := e6, hqi := e7
    hqj := e8, hqk := e9
    upxOnly := getOnl C.fr tg o1, upiOnly := getOnl C.fr tg o2, upjOnly := getOnl C.fr tg o3
    upkOnly := getOnl C.fr tg o4, uqxOnly := getOnl C.fr tg o6, uqiOnly := getOnl C.fr tg o7
    uqjOnly := getOnl C.fr tg o8, uqkOnly := getOnl C.fr tg o9
    hqaIOrSplit := by
      rcases Bool.or_eq_true _ _ |>.mp sp with h | h
      · exact .inl (getW3 hr h)
      · obtain ⟨h, h'⟩ := Bool.and_eq_true _ _ |>.mp h
        obtain ⟨T, hT, e⟩ := rowWord1 (hr 6 _ (List.contains_iff_mem.mp h))
        obtain ⟨U, hU, e'⟩ := rowWord1 (hr 6 _ (List.contains_iff_mem.mp h'))
        exact .inr ⟨T, U, hT, hU, e, e'⟩ }⟩

/-! ## Family C, in the order `a x k j i` (S23, S25, S26) and `a x i k j` (S27–S31) -/

def okC1 (T : Tab) (sel : List (List (List Nat))) : Bool :=
  wd2 sel 4 2 3 true true && wd2 sel 3 0 4 true true && wd2 sel 2 1 3 true true && wd2 sel 5 2 4 true true &&
  wd2 sel 6 3 4 true true && wd2 sel 9 0 2 true true && wd2 sel 8 0 1 true true && wd2 sel 7 0 3 true true &&
  has T 1 2 true && has T 9 3 false && has T 7 1 false && onl T 4 3 2 &&
  onl T 2 1 3 && onl T 5 4 2 && onl T 6 4 3 && onl T 8 0 1

theorem resC1 (C : S.SingleCell125 l g p q a x i j k m) (tg : tabOf S a x i j k p q = T)
    (hr : Words a x i j k p q sel) (ok : okC1 T sel = true) :
    Nonempty (FormCData125 S l g p q a x k j i m) := by
  simp only [okC1, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩, u⟩, n⟩, n'⟩, o0⟩, o1⟩, o2⟩, o3⟩, o4⟩ := ok
  obtain ⟨C', D, hC', hD, e0⟩ := getV2 hr w0
  obtain ⟨A, B, hA, hB, e1⟩ := getW2 hr w1
  obtain ⟨L, M, hL, hM, e2⟩ := getW2 hr w2
  obtain ⟨N, O, hN, hO, e3⟩ := getV2 hr w3
  obtain ⟨T', U, hT', hU, e4⟩ := getV2 hr w4
  obtain ⟨V, W, hV, hW, e5⟩ := getW2 hr w5
  obtain ⟨R, S', hR, hS', e6⟩ := getW2 hr w6
  obtain ⟨Y, Z, hY, hZ, e7⟩ := getW2 hr w7
  exact ⟨{
    C := { C with fr := S.swapIJ (S.swapJK (S.swapIJ C.fr)) }
    A := A, B := B, C' := C', D := D, L := L, M := M, N := N, O := O, T := T', U := U, V := V
    W := W, R := R, S' := S', Y := Y, Z := Z
    hA1 := hA, hB1 := hB, hC1 := hC', hD1 := hD, hL1 := hL, hM1 := hM, hN1 := hN, hO1 := hO
    hT1 := hT', hU1 := hU, hV1 := hV, hW1 := hW, hR1 := hR, hS1 := hS', hY1 := hY, hZ1 := hZ
    hpi := e0, hpj := e1, hpk := e2, hqa := e3, hqx := e4, hqi := e5, hqj := e6, hqk := e7
    upxK := (getHas tg u).mpr rfl
    nqiJ := fun h => Bool.noConfusion ((getHas tg n).mp h)
    nqkX := fun h => Bool.noConfusion ((getHas tg n').mp h)
    upiOnly := getOnl C.fr tg o0, upkOnly := getOnl C.fr tg o1, uqaOnly := getOnl C.fr tg o2
    uqxOnly := getOnl C.fr tg o3, uqjOnly := getOnl C.fr tg o4 }⟩

def okC2 (T : Tab) (sel : List (List (List Nat))) : Bool :=
  wd2 sel 2 3 4 true true && wd2 sel 4 0 2 true true && wd2 sel 3 1 4 true true && wd2 sel 5 2 3 true true &&
  wd2 sel 6 2 4 true true && wd2 sel 7 0 3 true true && wd2 sel 9 0 1 true true && wd2 sel 8 0 4 true true &&
  has T 1 3 true && has T 7 4 false && has T 8 1 false && onl T 2 4 3 &&
  onl T 3 1 4 && onl T 5 2 3 && onl T 6 2 4 && onl T 9 0 1

theorem resC2 (C : S.SingleCell125 l g p q a x i j k m) (tg : tabOf S a x i j k p q = T)
    (hr : Words a x i j k p q sel) (ok : okC2 T sel = true) :
    Nonempty (FormCData125 S l g p q a x i k j m) := by
  simp only [okC2, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩, u⟩, n⟩, n'⟩, o0⟩, o1⟩, o2⟩, o3⟩, o4⟩ := ok
  obtain ⟨C', D, hC', hD, e0⟩ := getV2 hr w0
  obtain ⟨A, B, hA, hB, e1⟩ := getW2 hr w1
  obtain ⟨L, M, hL, hM, e2⟩ := getW2 hr w2
  obtain ⟨N, O, hN, hO, e3⟩ := getW2 hr w3
  obtain ⟨T', U, hT', hU, e4⟩ := getW2 hr w4
  obtain ⟨V, W, hV, hW, e5⟩ := getW2 hr w5
  obtain ⟨R, S', hR, hS', e6⟩ := getW2 hr w6
  obtain ⟨Y, Z, hY, hZ, e7⟩ := getW2 hr w7
  exact ⟨{
    C := { C with fr := S.swapJK C.fr }
    A := A, B := B, C' := C', D := D, L := L, M := M, N := N, O := O, T := T', U := U, V := V
    W := W, R := R, S' := S', Y := Y, Z := Z
    hA1 := hA, hB1 := hB, hC1 := hC', hD1 := hD, hL1 := hL, hM1 := hM, hN1 := hN, hO1 := hO
    hT1 := hT', hU1 := hU, hV1 := hV, hW1 := hW, hR1 := hR, hS1 := hS', hY1 := hY, hZ1 := hZ
    hpi := e0, hpj := e1, hpk := e2, hqa := e3, hqx := e4, hqi := e5, hqj := e6, hqk := e7
    upxK := (getHas tg u).mpr rfl
    nqiJ := fun h => Bool.noConfusion ((getHas tg n).mp h)
    nqkX := fun h => Bool.noConfusion ((getHas tg n').mp h)
    upiOnly := getOnl C.fr tg o0, upkOnly := getOnl C.fr tg o1, uqaOnly := getOnl C.fr tg o2
    uqxOnly := getOnl C.fr tg o3, uqjOnly := getOnl C.fr tg o4 }⟩

/-! ## Family D (S11–S13) -/

def okD (T : Tab) (sel : List (List (List Nat))) : Bool :=
  wd2 sel 1 0 2 true true && wd2 sel 2 3 4 true true && wd3 sel 3 0 1 4 true true true &&
  wd2 sel 4 2 3 true true && wd2 sel 5 2 4 false true && wd2 sel 6 2 4 false true &&
  wd2 sel 7 0 3 true true && wd2 sel 8 0 1 true true && wd2 sel 9 0 1 true true &&
  onl T 1 0 2 && onl T 4 2 3 && onl T 5 2 4 && onl T 8 0 1

theorem resD (C : S.SingleCell125 l g p q a x i j k m) (tg : tabOf S a x i j k p q = T)
    (hr : Words a x i j k p q sel) (ok : okD T sel = true) : ¬ S.FullAt i := by
  simp only [okD, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩, w8⟩, w9⟩, o1⟩, o4⟩, o5⟩, o8⟩ := ok
  obtain ⟨A, B, hA, hB, e1⟩ := getW2 hr w1
  obtain ⟨C', D, hC, hD, e2⟩ := getW2 hr w2
  obtain ⟨L, M, N, hL, hM, hN, e3⟩ := getW3 hr w3
  obtain ⟨E, H, hE, hH, e4⟩ := getW2 hr w4
  obtain ⟨O, P, hO, hP, e5⟩ := getW2 hr w5
  obtain ⟨T', U, hT, hU, e6⟩ := getW2 hr w6
  obtain ⟨V, W, hV, hW, e7⟩ := getW2 hr w7
  obtain ⟨R, S', hR, hS, e8⟩ := getW2 hr w8
  obtain ⟨Y, Z, hY, hZ, e9⟩ := getW2 hr w9
  exact noFormD123 {
    C := C, A := A, B := B, C' := C', D := D, L := L, M := M, N := N, E := E, H := H, O := O
    Pk := P, T := T', U := U, V := V, W := W, R := R, S' := S', Y := Y, Z := Z
    hA1 := hA, hB1 := hB, hC1 := hC, hD1 := hD, hL1 := hL, hM1 := hM, hN1 := hN, hE1 := hE
    hH1 := hH, hO0 := hO, hP1 := hP, hT0 := hT, hU1 := hU, hV1 := hV, hW1 := hW, hR1 := hR
    hS1 := hS, hY1 := hY, hZ1 := hZ
    hpx := e1, hpi := e2, hpj := e3, hpk := e4, hqa := e5, hqx := e6, hqi := e7, hqj := e8, hqk := e9
    upxOnly := getOnl C.fr tg o1, upkOnly := getOnl C.fr tg o4, uqaOnly := getOnl C.fr tg o5
    uqjOnly := getOnl C.fr tg o8 }

end P20.Chk.R140

/-! ## The 33 selections (names, order and statements of E123A) -/

namespace P20.Chk
open P20 P20.NS R140
variable {S : NS} {l g : List Int} {p q a x i j k : Int} {m : Nat}

theorem resS0 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 9 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[0, 2]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1, 3]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS1 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 9 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[0], [2]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1, 3]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS2 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 9 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0], [2]], [[3, 4]], [[0, 2]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1, 3]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS3 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 10 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[0, 2, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS4 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 10 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[0, 2], [0, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS5 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 10 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[0, 2], [2, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS6 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 10 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[0, 4], [2, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS7 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 10 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[2, 4], [0]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS8 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 10 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[0, 4], [2]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS9 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 10 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0], [2]], [[3, 4]], [[0, 2, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS10 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 21 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0], [2]], [[3, 4]], [[0, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS11 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 25 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[0, 1, 4]], [[2, 3]], [[2, 4]], [[2, 4]], [[0, 3]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : ¬ S.FullAt i :=
  resD C tg hr (by decide)

theorem resS12 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 25 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[0, 1, 4]], [[2, 3]], [[2, 4]], [[2], [4]], [[0, 3]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : ¬ S.FullAt i :=
  resD C tg hr (by decide)

theorem resS13 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 25 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[0, 1, 4]], [[2, 3]], [[2], [4]], [[2, 4]], [[0, 3]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : ¬ S.FullAt i :=
  resD C tg hr (by decide)

theorem resS14 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 27 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 3, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormBData125 S l g p q a x i j k m) :=
  resB C tg hr (by decide)

theorem resS15 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 27 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 3, 4]], [[2], [3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormBData125 S l g p q a x i j k m) :=
  resB C tg hr (by decide)

theorem resS16 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 27 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 3], [2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormBData125 S l g p q a x i j k m) :=
  resB C tg hr (by decide)

theorem resS17 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 27 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 3], [3, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormBData125 S l g p q a x i j k m) :=
  resB C tg hr (by decide)

theorem resS18 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 27 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 4], [3, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormBData125 S l g p q a x i j k m) :=
  resB C tg hr (by decide)

theorem resS19 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 27 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[3, 4], [2]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormBData125 S l g p q a x i j k m) :=
  resB C tg hr (by decide)

theorem resS20 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 27 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 4], [3]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormBData125 S l g p q a x i j k m) :=
  resB C tg hr (by decide)

theorem resS21 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 28 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[2, 4]], [[2, 3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : False :=
  resA C tg hr (by decide)

theorem resS22 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 29 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[3, 4]], [[2, 4]], [[1, 3]], [[3, 4]], [[2], [3]], [[0, 4]], [[0, 1]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormBData125 S l g p q a x i j k m) :=
  resB C tg hr (by decide)

theorem resS23 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 30 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[1, 3]], [[0, 4]], [[2, 3]], [[2, 4]], [[3, 4]], [[0, 3]], [[0, 1]], [[0, 2]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormCData125 S l g p q a x k j i m) :=
  resC1 C tg hr (by decide)

theorem resS24 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 32 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[1, 3]], [[0, 4]], [[2, 3]], [[2, 4]], [[3, 4]], [[0, 3]], [[0, 1]], [[0, 1, 2]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : S.FullAt a → S.FullAt j → False := by
  have w : Words a x i j k p q _ := hr
  obtain ⟨c1_0, c1_1, h1_0, h1_1, e1⟩ := getW2 w (r := 1) (c := 0) (d := 2) (lc := true) (ld := true) (by decide)
  obtain ⟨c2_0, c2_1, h2_0, h2_1, e2⟩ := getW2 w (r := 2) (c := 1) (d := 3) (lc := true) (ld := true) (by decide)
  obtain ⟨c3_0, c3_1, h3_0, h3_1, e3⟩ := getW2 w (r := 3) (c := 0) (d := 4) (lc := true) (ld := true) (by decide)
  obtain ⟨c4_0, c4_1, h4_0, h4_1, e4⟩ := getW2 w (r := 4) (c := 2) (d := 3) (lc := true) (ld := true) (by decide)
  obtain ⟨c5_0, c5_1, h5_0, h5_1, e5⟩ := getW2 w (r := 5) (c := 2) (d := 4) (lc := true) (ld := true) (by decide)
  obtain ⟨c6_0, c6_1, h6_0, h6_1, e6⟩ := getW2 w (r := 6) (c := 3) (d := 4) (lc := true) (ld := true) (by decide)
  obtain ⟨c7_0, c7_1, h7_0, h7_1, e7⟩ := getW2 w (r := 7) (c := 0) (d := 3) (lc := true) (ld := true) (by decide)
  obtain ⟨c8_0, c8_1, h8_0, h8_1, e8⟩ := getW2 w (r := 8) (c := 0) (d := 1) (lc := true) (ld := true) (by decide)
  obtain ⟨c9_0, c9_1, c9_2, h9_0, h9_1, h9_2, e9⟩ := getW3 w (r := 9) (c := 0) (d := 1) (e := 2) (lc := true) (ld := true) (le := true) (by decide)
  exact noFormQ127 {
    C := C, A := c1_0, hA1 := h1_0, B := c1_1, hB1 := h1_1, L := c2_0, hL1 := h2_0, M := c2_1
    hM1 := h2_1, E := c3_0, hE1 := h3_0, D := c3_1, hD1 := h3_1, H := c4_0, hH1 := h4_0
    N := c4_1, hN1 := h4_1, R := c5_0, hR1 := h5_0, Sk := c5_1, hS1 := h5_1, T := c6_0
    hT1 := h6_0, U := c6_1, hU1 := h6_1, V := c7_0, hV1 := h7_0, W := c7_1, hW1 := h7_1
    Y := c8_0, hY1 := h8_0, Z := c8_1, hZ1 := h8_1, Ca := c9_0, hC1 := h9_0, g := c9_1
    hg1 := h9_1, K := c9_2, hK1 := h9_2
    hpx := e1, hpi := e2, hpj := e3, hpk := e4, hqa := e5, hqx := e6, hqi := e7, hqj := e8
    hqk := e9
    upxOnly := getOnl C.fr tg (r := 1) (c := 0) (d := 2) (by decide)
    upiOnly := getOnl C.fr tg (r := 2) (c := 1) (d := 3) (by decide)
    upjOnly := getOnl C.fr tg (r := 3) (c := 0) (d := 4) (by decide)
    upkOnly := getOnl C.fr tg (r := 4) (c := 2) (d := 3) (by decide)
    uqaOnly := getOnl C.fr tg (r := 5) (c := 2) (d := 4) (by decide)
    uqxOnly := getOnl C.fr tg (r := 6) (c := 3) (d := 4) (by decide)
    uqiOnly := getOnl C.fr tg (r := 7) (c := 0) (d := 3) (by decide)
    uqjOnly := getOnl C.fr tg (r := 8) (c := 0) (d := 1) (by decide)
    uqkOnly := getOnl3 C.fr tg (r := 9) (c := 0) (d := 1) (e := 2) (by decide) }

theorem resS25 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 32 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[1, 3]], [[0, 4]], [[2, 3]], [[2, 4]], [[3, 4]], [[0, 3]], [[0, 1]], [[0, 1], [0, 2]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormCData125 S l g p q a x k j i m) :=
  resC1 C tg hr (by decide)

theorem resS26 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 32 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2]], [[1, 3]], [[0, 4]], [[2, 3]], [[2, 4]], [[3, 4]], [[0, 3]], [[0, 1]], [[0, 2], [1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormCData125 S l g p q a x k j i m) :=
  resC1 C tg hr (by decide)

theorem resS27 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 40 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2, 3]], [[3, 4]], [[1, 4]], [[0, 2]], [[2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormCData125 S l g p q a x i k j m) :=
  resC2 C tg hr (by decide)

theorem resS28 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 40 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 2], [0, 3]], [[3, 4]], [[1, 4]], [[0, 2]], [[2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormCData125 S l g p q a x i k j m) :=
  resC2 C tg hr (by decide)

theorem resS29 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 40 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 3], [2, 3]], [[3, 4]], [[1, 4]], [[0, 2]], [[2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormCData125 S l g p q a x i k j m) :=
  resC2 C tg hr (by decide)

theorem resS30 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 40 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[0, 3], [2]], [[3, 4]], [[1, 4]], [[0, 2]], [[2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormCData125 S l g p q a x i k j m) :=
  resC2 C tg hr (by decide)

theorem resS31 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 98 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[2, 3]], [[3, 4]], [[1, 4]], [[0, 2]], [[2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : Nonempty (FormCData125 S l g p q a x i k j m) :=
  resC2 C tg hr (by decide)

theorem resS32 (C : S.SingleCell125 l g p q a x i j k m)
    (tg : tabOf S a x i j k p q = normTabs.getD 100 [])
    (hr : ∀ r sw, sw ∈ ([[[1]], [[2, 3]], [[3, 4]], [[1, 4]], [[0, 2]], [[1, 2, 3]], [[2, 4]], [[0, 3]], [[0, 4]], [[0, 1]]] : List (List (List Nat))).getD r [] →
      ∃ cs, RowWord (atomF a x i j k) p q r sw cs) : ¬ S.FullAt i := by
  have w : Words a x i j k p q _ := hr
  obtain ⟨c1_0, c1_1, h1_0, h1_1, e1⟩ := getW2 w (r := 1) (c := 2) (d := 3) (lc := true) (ld := true) (by decide)
  obtain ⟨c2_0, c2_1, h2_0, h2_1, e2⟩ := getW2 w (r := 2) (c := 3) (d := 4) (lc := true) (ld := true) (by decide)
  obtain ⟨c3_0, c3_1, h3_0, h3_1, e3⟩ := getW2 w (r := 3) (c := 1) (d := 4) (lc := true) (ld := true) (by decide)
  obtain ⟨c4_0, c4_1, h4_0, h4_1, e4⟩ := getW2 w (r := 4) (c := 0) (d := 2) (lc := true) (ld := true) (by decide)
  obtain ⟨c5_0, c5_1, c5_2, h5_0, h5_1, h5_2, e5⟩ := getW3 w (r := 5) (c := 1) (d := 2) (e := 3) (lc := true) (ld := true) (le := true) (by decide)
  obtain ⟨c6_0, c6_1, h6_0, h6_1, e6⟩ := getW2 w (r := 6) (c := 2) (d := 4) (lc := true) (ld := true) (by decide)
  obtain ⟨c7_0, c7_1, h7_0, h7_1, e7⟩ := getW2 w (r := 7) (c := 0) (d := 3) (lc := true) (ld := true) (by decide)
  obtain ⟨c8_0, c8_1, h8_0, h8_1, e8⟩ := getW2 w (r := 8) (c := 0) (d := 4) (lc := true) (ld := true) (by decide)
  obtain ⟨c9_0, c9_1, h9_0, h9_1, e9⟩ := getW2 w (r := 9) (c := 0) (d := 1) (lc := true) (ld := true) (by decide)
  exact noFormE123 {
    C := C, A := c1_0, hA1 := h1_0, B := c1_1, hB1 := h1_1, C' := c2_0, hC1 := h2_0, D := c2_1
    hD1 := h2_1, L := c3_0, hL1 := h3_0, M := c3_1, hM1 := h3_1, E := c4_0, hE1 := h4_0
    H := c4_1, hH1 := h4_1, R := c5_0, hR1 := h5_0, N := c5_1, hN1 := h5_1, O := c5_2
    hO1 := h5_2, T := c6_0, hT1 := h6_0, U := c6_1, hU1 := h6_1, V := c7_0, hV1 := h7_0
    W := c7_1, hW1 := h7_1, Y := c8_0, hY1 := h8_0, Z := c8_1, hZ1 := h8_1, Pa := c9_0
    hP1 := h9_0, S' := c9_1, hS1 := h9_1
    hpx := e1, hpi := e2, hpj := e3, hpk := e4, hqa := e5, hqx := e6, hqi := e7, hqj := e8
    hqk := e9
    upxOnly := getOnl C.fr tg (r := 1) (c := 2) (d := 3) (by decide)
    upjOnly := getOnl C.fr tg (r := 3) (c := 1) (d := 4) (by decide) }

end P20.Chk
