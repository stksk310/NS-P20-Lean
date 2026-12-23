module

public import P20.LastCases.MNCov138
public import P20.Fast.PairSound

@[expose] public section

/-!
# Faster coverage checks for pairs of families

Almost all the time of `covB` and `covM` goes into `bndOK`, which is evaluated for many permutations.
`covK` transfers the bounds of both colours once and compares them with bit operations.
`covB_fast` and `covM_fast` are what the certificate modules use.
-/
noncomputable section

namespace P20.Fast202
open P20.Chk202 P20.Builder202 P20.E138

local notation:35 a:36 " &&' " b:35 => Bool.rec (motive := fun _ => Bool) false b a
local notation:30 a:31 " ||' " b:30 => Bool.rec (motive := fun _ => Bool) b true a

/-- renamed masks of the second colour, five cells from `off` -/
def trM (perm bs ms : List Nat) (off : Nat) : List Nat :=
  mapK (fun h => imgK bs (nth ms (Nat.add off (invPerm perm h)))) [0, 1, 2, 3, 4]

def cellK (la ha lb hb : Nat) : Bool :=
  fN (Nat.land ha hb) fun h => subE (Nat.lor la lb) h &&' notK (Nat.beq h 0)

def cellsOK (la : List Nat) : List Nat → List Nat → List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Bool) (fun _ _ _ => true)
    (fun a _ ih ha lb hb => cellK a (nth ha 0) (nth lb 0) (nth hb 0) &&' ih (tailK ha) (tailK lb) (tailK hb)) la

def bndK (la ha lb hb pm : List Nat) : Bool :=
  fL (mapK (fun p => Nat.shiftLeft 1 p) pm) fun bs =>
  fL (trM pm bs lb 0) fun l0 => fL (trM pm bs lb 5) fun l5 =>
  fL (trM pm bs hb 0) fun h0 => fL (trM pm bs hb 5) fun h5 =>
  cellsOK la ha (appK l0 l5) (appK h0 h5) ||' cellsOK la ha (appK l5 l0) (appK h5 h0)

def okM (ms : List Nat) : Bool := Nat.beq (lenK ms) 10 &&' allK (fun m => Nat.ble m 31) ms

def covK (isO : Bool) (tA tB : List Nat) (wA wB : List (List Nat)) (cs : List PEnt) : Bool :=
  fB isO fun isO => fL tA fun tA => fL tB fun tB => fLL wA fun wA => fLL wB fun wB =>
  fL (transfer10 wA).1 fun la => fL (transfer10 wA).2 fun ha =>
  fL (transfer10 wB).1 fun lb => fL (transfer10 wB).2 fun hb =>
  okM la &&' okM ha &&' okM lb &&' okM hb &&'
  allK (fun pm => fB (samePerms.contains pm) fun same =>
    notK (same ||' (isO &&' (getAtD pm 1 9 != 1) &&' diffOK tA tB pm &&' bndK la ha lb hb pm)) ||' hasE cs pm none ||'
    (same &&' (List.range 5).all fun c => (List.range 5).all fun t =>
      c == t || !notSingle tA c || !notSingle (translateMasks10 tB pm) c || hasE cs pm (some (c, t)))) perms120

theorem okM_spec {ms : List Nat} (h : okM ms = true) : ms.length = 10 ∧ lt32 ms := by
  unfold okM at h
  rw [rand, Bool.and_eq_true, allK_eq, List.all_eq_true, lenK_eq] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, fun x hx => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (h.2 x hx))⟩

theorem cellK_eq (a c b d : Nat) (ha : a < 32) (hc : c < 32) (hb : b < 32) (hd : d < 32) :
    (maskSubEq (maskOr a b) (maskAnd c d) && maskAnd c d != 0) = cellK a c b d := by
  unfold cellK
  rw [fN_eq, rand, notK_eq, mOr a ha b hb, mAnd c hc d hd, mSubE _ (lor_lt ha hb) _ (land_lt hc)]
  rfl

theorem range10 (F : Nat → Nat → Nat → Nat → Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Nat) (sh : Nat) (hs : sh = 0 ∨ sh = 5) :
    ((List.range 10).all fun c => F (getAtD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] c 0) (getAtD [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] c 0)
      (getAtD [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ((c + sh) % 10) 0) (getAtD [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9] ((c + sh) % 10) 0)) =
    if sh = 0 then F a0 c0 b0 d0 && (F a1 c1 b1 d1 && (F a2 c2 b2 d2 && (F a3 c3 b3 d3 && (F a4 c4 b4 d4 && (F a5 c5 b5 d5 &&
      (F a6 c6 b6 d6 && (F a7 c7 b7 d7 && (F a8 c8 b8 d8 && (F a9 c9 b9 d9 && true)))))))))
    else F a0 c0 b5 d5 && (F a1 c1 b6 d6 && (F a2 c2 b7 d7 && (F a3 c3 b8 d8 && (F a4 c4 b9 d9 && (F a5 c5 b0 d0 &&
      (F a6 c6 b1 d1 && (F a7 c7 b2 d2 && (F a8 c8 b3 d3 && (F a9 c9 b4 d4 && true))))))))) := by
  rcases hs with rfl | rfl <;> rfl

theorem perm120_ok : ∀ pm ∈ perms120, pm.length = 5 ∧ ∀ x ∈ pm, x < 5 := by decide +kernel

theorem trM_eq (perm : List Nat) (hp : perm.length = 5) (h5 : ∀ x ∈ perm, x < 5) (ms : List Nat) (hm : lt32 ms) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, translateMasks10 ms perm = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ∧
      trM perm (mapK (fun p => Nat.shiftLeft 1 p) perm) ms 0 = [b0, b1, b2, b3, b4] ∧
      trM perm (mapK (fun p => Nat.shiftLeft 1 p) perm) ms 5 = [b5, b6, b7, b8, b9] ∧
      b0 < 32 ∧ b1 < 32 ∧ b2 < 32 ∧ b3 < 32 ∧ b4 < 32 ∧ b5 < 32 ∧ b6 < 32 ∧ b7 < 32 ∧ b8 < 32 ∧ b9 < 32 := by
  have M : ∀ m < 32, maskMapPerm perm m = imgK (mapK (fun p => Nat.shiftLeft 1 p) perm) m ∧ maskMapPerm perm m < 32 := by
    match perm, hp with
    | [p0, p1, p2, p3, p4], _ =>
      intro m hm
      exact img_eq p0 p1 p2 p3 p4 m (h5 _ (by simp)) (h5 _ (by simp)) (h5 _ (by simp)) (h5 _ (by simp)) (h5 _ (by simp)) hm
  have C : ∀ n, imgK (mapK (fun p => Nat.shiftLeft 1 p) perm) (nth ms n) = maskMapPerm perm (getAtD ms n 0) := by
    intro n
    rw [nth_eq]; exact (M _ (getD_lt hm n)).1.symm
  have L : ∀ n, maskMapPerm perm (getAtD ms n 0) < 32 := fun n => (M _ (getD_lt hm n)).2
  refine ⟨_, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_, L _, L _, L _, L _, L _, L _, L _, L _, L _, L _⟩
  · unfold trM; simp only [C]; rfl
  · unfold trM; simp only [C]; rfl

theorem bndK_eq {wA wB : List (List Nat)} {pm : List Nat} (hpm : pm ∈ perms120)
    (h1 : okM (transfer10 wA).1 = true) (h2 : okM (transfer10 wA).2 = true)
    (h3 : okM (transfer10 wB).1 = true) (h4 : okM (transfer10 wB).2 = true) :
    bndK (transfer10 wA).1 (transfer10 wA).2 (transfer10 wB).1 (transfer10 wB).2 pm = bndOK wA wB pm := by
  obtain ⟨n1, l1⟩ := okM_spec h1; obtain ⟨n2, l2⟩ := okM_spec h2
  obtain ⟨_, l3⟩ := okM_spec h3; obtain ⟨_, l4⟩ := okM_spec h4
  obtain ⟨hp, h5⟩ := perm120_ok pm hpm
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, eb, eb0, eb5, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9⟩ := trM_eq pm hp h5 _ l3
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, ed, ed0, ed5, D0, D1, D2, D3, D4, D5, D6, D7, D8, D9⟩ := trM_eq pm hp h5 _ l4
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, ea⟩ := len10 _ n1
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ec⟩ := len10 _ n2
  unfold bndK bndOK
  simp only [fL_eq]
  rw [eb0, eb5, ed0, ed5, eb, ed]
  rw [ea] at l1 ⊢; rw [ec] at l2 ⊢
  simp only [lt32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at l1 l2
  obtain ⟨A0, A1, A2, A3, A4, A5, A6, A7, A8, A9⟩ := l1
  obtain ⟨C0, C1, C2, C3, C4, C5, C6, C7, C8, C9⟩ := l2
  unfold bndShift
  rw [range10 (fun a c b d => maskSubEq (maskOr a b) (maskAnd c d) && maskAnd c d != 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 (.inl rfl),
    range10 (fun a c b d => maskSubEq (maskOr a b) (maskAnd c d) && maskAnd c d != 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 5 (.inr rfl)]
  simp only [cellK_eq, *]
  rw [ror]
  simp only [cellsOK, rand]
  rfl

theorem covM_fast {isO : Bool} {tA tB : List Nat} {wA wB : List (List Nat)} {cs : List PEnt}
    (h : covK isO tA tB wA wB cs = true) : covM isO tA tB wA wB cs = true := by
  unfold covK at h
  simp only [fB_eq, fL_eq, fLL_eq, rand, ror, notK_eq, Bool.and_eq_true, allK_eq] at h
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  unfold covM
  rw [List.all_eq_true] at h ⊢
  intro pm hpm
  have h := h pm hpm
  rw [bndK_eq hpm h1 h2 h3 h4] at h
  rw [← h]
  unfold pairCond
  generalize samePerms.contains pm = s
  cases s <;> cases isO <;> simp only [Bool.or_assoc, Bool.and_assoc, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and]

theorem covB_fast {tA tB : List Nat} {wA wB : List (List Nat)} {cs : List PEnt}
    (h : covK true tA tB wA wB cs = true) : covB tA tB wA wB cs = true := by
  have h := covM_fast h
  unfold covM at h
  unfold covB
  rw [List.all_eq_true] at h ⊢
  intro pm hpm
  have h := h pm hpm
  rw [← h]
  unfold pairCond
  generalize samePerms.contains pm = s
  cases s <;> rfl
end P20.Fast202
