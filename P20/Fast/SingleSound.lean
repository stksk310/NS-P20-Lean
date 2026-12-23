module

public import P20.Fast.TraceSound
public import P20.Fast.Build

@[expose] public section

/-!
# `singleK` is sound

`singleK_sound : singleK … = true → checkSingleCase … = true`.  Masks are below 32, so facts about
them are checked by evaluation over all values.
-/
noncomputable section

namespace P20.Fast202
open P20.Chk202 P20.Builder202

theorem fN_eq {β : Type} (n : Nat) (k : Nat → β) : fN n k = k n := by cases n <;> rfl
theorem fL_eq {β : Type} : ∀ (xs : List Nat) (k : List Nat → β), fL xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by
    show fN x (fun x => fL xs fun ys => k (x :: ys)) = _
    rw [fN_eq, fL_eq xs]
theorem fB_eq {β : Type} (b : Bool) (k : Bool → β) : fB b k = k b := by cases b <;> rfl
theorem ifK_eq {α : Type} (c : Bool) (t e : α) : ifK c t e = if c = true then t else e := by cases c <;> rfl
theorem notK_eq (b : Bool) : notK b = !b := by cases b <;> rfl
theorem nth_eq (xs : List Nat) (n : Nat) : nth xs n = getAtD xs n 0 := by
  unfold nth getAtD; rw [getK_eq]; cases getAt xs n <;> rfl

/-! ### masks below 32, by finite evaluation -/
theorem mOr : ∀ a < 32, ∀ b < 32, maskOr a b = Nat.lor a b := by decide +kernel
theorem mAnd : ∀ a < 32, ∀ b < 32, maskAnd a b = Nat.land a b := by decide +kernel
theorem mSub : ∀ a < 32, ∀ b < 32, maskSub a b = subM a b := by decide +kernel
theorem mSubE : ∀ a < 32, ∀ b < 32, maskSubEq a b = subE a b := by decide +kernel
theorem mHas : ∀ m < 32, ∀ z < 5, hasBit m z = !noB m (2 ^ z) := by decide +kernel
theorem mPop1 : ∀ m < 32, Nat.beq (maskPop m) 1 = one m := by decide +kernel
theorem mPop2 : ∀ m < 32, Nat.beq (maskPop m) 2 = one (low m) := by decide +kernel
theorem mPop3 : ∀ m < 32, Nat.beq (maskPop m) 3 = one (low (low m)) := by decide +kernel
theorem mSing : ∀ m < 32, ∀ z < 5, (match maskSingle m with | some z' => Nat.beq z' z | none => false) = Nat.beq m (2 ^ z) := by
  decide +kernel
theorem mSome : ∀ m < 32, (match maskSingle m with | some _ => true | none => false) = one m := by decide +kernel
theorem bitLt : ∀ z < 5, bitOf z = 2 ^ z ∧ 2 ^ z < 32 := by decide +kernel
theorem lor_lt {a b : Nat} (ha : a < 32) (hb : b < 32) : Nat.lor a b < 32 := Nat.or_lt_two_pow (n := 5) ha hb
theorem land_lt {a b : Nat} (ha : a < 32) : Nat.land a b < 32 := Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem subM_lt : ∀ a < 32, ∀ b < 32, subM a b < 32 := by decide +kernel
theorem lorA (a b c : Nat) : Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := Nat.or_assoc a b c
theorem lorC (a b : Nat) : Nat.lor a b = Nat.lor b a := Nat.or_comm a b
theorem lor0 (a : Nat) : Nat.lor a 0 = a := Nat.or_zero a
theorem lor0' (a : Nat) : Nat.lor 0 a = a := Nat.zero_or a

/-! ### the support -/
theorem upd_if (c : Prop) [Decidable c] (l : List Nat) (i : Nat) (f : Nat → Nat) :
    (if c then updAt l i f else l) = updAt l i (fun m => if c then f m else m) := by
  by_cases h : c
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    induction l generalizing i with
    | nil => rfl
    | cons x xs ih => cases i with
      | zero => rfl
      | succ i => exact congrArg (x :: ·) (ih i)

theorem upd_upd : ∀ (l : List Nat) (i : Nat) (f g : Nat → Nat), updAt (updAt l i f) i g = updAt l i (fun m => g (f m))
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | x :: xs, i + 1, f, g => congrArg (x :: ·) (upd_upd xs i f g)
theorem upd_id : ∀ (l : List Nat) (i : Nat), updAt l i (fun m => m) = l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: xs, i + 1 => congrArg (x :: ·) (upd_id xs i)

/-- the summand of a word in the transferred lower mask -/
def add2 (broad3 : Bool) (src dst pos : Nat) : Nat :=
  if Nat.beq (maskPop pos) 1 && !broad3 then maskOr (maskOr (bitOf dst) (maskSub pos (bitOf src))) (bitOf src)
  else maskOr (bitOf dst) (maskSub pos (bitOf src))

theorem fold_upd (P : Nat → Prop) [∀ x, Decidable (P x)] (g : Nat → Nat) (i : Nat) : ∀ (ws : List Nat) (l : List Nat),
    ws.foldl (fun acc pos => if P pos then updAt acc i (fun m => maskOr m (g pos)) else acc) l =
      updAt l i (fun m => ws.foldl (fun m pos => if P pos then maskOr m (g pos) else m) m)
  | [], l => (upd_id l i).symm
  | w :: ws, l => by
    rw [List.foldl_cons, upd_if, fold_upd P g i ws, upd_upd]; rfl

theorem add2_eq : ∀ sd ∈ [(2, 0), (0, 2)], ∀ t : Bool, ∀ pos < 32, hasBit pos sd.1 = true →
    add2 t sd.1 sd.2 pos = ifK (Nat.beq pos (2 ^ sd.1)) (ifK t (2 ^ sd.2) 5) (Nat.lor (2 ^ sd.2) (subM pos (2 ^ sd.1))) ∧
    add2 t sd.1 sd.2 pos < 32 := by decide +kernel

theorem loCell_eq (sd : Nat × Nat) (hs : sd ∈ [(2, 0), (0, 2)]) (t : Bool) : ∀ (ws : List Nat) (m : Nat), m < 32 →
    (∀ w ∈ ws, w < 32) →
    ws.foldl (fun m pos => if hasBit pos sd.1 = true then maskOr m (add2 t sd.1 sd.2 pos) else m) m =
      Nat.lor m (loCell (2 ^ sd.1) (2 ^ sd.2) t ws) ∧ loCell (2 ^ sd.1) (2 ^ sd.2) t ws < 32
  | [], m, _, _ => ⟨(lor0 m).symm, by show 0 < 32; decide⟩
  | w :: ws, m, hm, hw => by
    have h5 : sd.1 < 5 := by rcases List.mem_cons.mp hs with rfl | h
                             · decide
                             · rw [List.mem_singleton.mp h]; decide
    have hw0 := hw w (by simp)
    have e : loCell (2 ^ sd.1) (2 ^ sd.2) t (w :: ws) = ifK (noB w (2 ^ sd.1)) (loCell (2 ^ sd.1) (2 ^ sd.2) t ws)
      (Nat.lor (ifK (Nat.beq w (2 ^ sd.1)) (ifK t (2 ^ sd.2) 5) (Nat.lor (2 ^ sd.2) (subM w (2 ^ sd.1)))) (loCell (2 ^ sd.1) (2 ^ sd.2) t ws)) := rfl
    rw [List.foldl_cons, e]
    have hh := mHas w hw0 sd.1 h5
    cases hb : noB w (2 ^ sd.1) with
    | true =>
      rw [hb] at hh
      rw [hh]
      exact loCell_eq sd hs t ws m hm (fun x hx => hw x (by simp [hx]))
    | false =>
      rw [hb] at hh
      obtain ⟨h1, h2⟩ := add2_eq sd hs t w hw0 hh
      rw [hh]
      simp only [Bool.not_false, ite_true]
      rw [mOr m hm _ h2]
      obtain ⟨h3, h4⟩ := loCell_eq sd hs t ws _ (lor_lt hm h2) (fun x hx => hw x (by simp [hx]))
      rw [h3, lorA, ← h1]
      exact ⟨rfl, lor_lt h2 h4⟩

/-- five successive removals -/
theorem cut5 : ∀ h < 32, ∀ b0 b1 b2 b3 b4 : Bool,
    (fun s4 => if b4 then maskSub s4 16 else s4) ((fun s4 => if b3 then maskSub s4 8 else s4)
     ((fun s4 => if b2 then maskSub s4 4 else s4) ((fun s4 => if b1 then maskSub s4 2 else s4)
      ((fun s4 => if b0 then maskSub s4 1 else s4) h)))) =
    subM h (ifK (!b0) (ifK (!b1) (ifK (!b2) (ifK (!b3) (ifK (!b4) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (!b4) 0 (Nat.lor 16 0))))
      (Nat.lor 4 (ifK (!b3) (ifK (!b4) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (!b4) 0 (Nat.lor 16 0))))))
      (Nat.lor 2 (ifK (!b2) (ifK (!b3) (ifK (!b4) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (!b4) 0 (Nat.lor 16 0))))
      (Nat.lor 4 (ifK (!b3) (ifK (!b4) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (!b4) 0 (Nat.lor 16 0))))))))
     (Nat.lor 1 (ifK (!b1) (ifK (!b2) (ifK (!b3) (ifK (!b4) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (!b4) 0 (Nat.lor 16 0))))
      (Nat.lor 4 (ifK (!b3) (ifK (!b4) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (!b4) 0 (Nat.lor 16 0))))))
      (Nat.lor 2 (ifK (!b2) (ifK (!b3) (ifK (!b4) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (!b4) 0 (Nat.lor 16 0))))
      (Nat.lor 4 (ifK (!b3) (ifK (!b4) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (!b4) 0 (Nat.lor 16 0)))))))))) := by
  decide +kernel
end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

/-- lower mask of the transferred cell `c` -/
def Lc (broad : Bool) (c w : Nat) (ws : List Nat) (m : Nat) : Nat :=
  ws.foldl (fun m pos => if hasBit pos (if Nat.ble c 4 then 2 else 0) = true then
    maskOr m (add2 (broad && Nat.beq (maskPop w) 3) (if Nat.ble c 4 then 2 else 0) (if Nat.ble c 4 then 0 else 2) pos) else m) m
def Uc (c w m : Nat) : Nat :=
  if (!(hasBit w (if Nat.ble c 4 then 2 else 0))) = true then maskSub m (bitOf (if Nat.ble c 4 then 0 else 2)) else m
/-- removals from one cell by the five masks of the opposite layer -/
def Cc (a0 a1 a2 a3 a4 z h : Nat) : Nat :=
  (fun s4 => if hasBit a4 z then maskSub s4 16 else s4) ((fun s4 => if hasBit a3 z then maskSub s4 8 else s4)
     ((fun s4 => if hasBit a2 z then maskSub s4 4 else s4) ((fun s4 => if hasBit a1 z then maskSub s4 2 else s4)
      ((fun s4 => if hasBit a0 z then maskSub s4 1 else s4) h))))

theorem stage1 (tab : List Nat) (words : List (List Nat)) (broad : Bool) (cs : List Nat) (st : List Nat × List Nat) :
    cs.foldl (fun (st : List Nat × List Nat) c =>
    let w := getAtD tab c 0
    let src := if Nat.ble c 4 then 2 else 0
    let dst := if Nat.ble c 4 then 0 else 2
    let dstIdx := Nat.add c 10
    let hi' := if !(hasBit w src) then updAt st.2 dstIdx (fun m => maskSub m (bitOf dst)) else st.2
    let lo' := (getAtD words c []).foldl (fun acc pos =>
      if hasBit pos src then
        let add1 := maskOr (bitOf dst) (maskSub pos (bitOf src))
        let add2 := if Nat.beq (maskPop pos) 1 && !(broad && Nat.beq (maskPop w) 3)
                    then maskOr add1 (bitOf src) else add1
        updAt acc dstIdx (fun m => maskOr m add2)
      else acc) st.1
    (lo', hi')) st =
    cs.foldl (fun (st : List Nat × List Nat) c =>
      (updAt st.1 (Nat.add c 10) (Lc broad c (getAtD tab c 0) (getAtD words c [])),
       updAt st.2 (Nat.add c 10) (Uc c (getAtD tab c 0)))) st := by
  congr 1
  funext st c
  dsimp only
  rw [upd_if]
  have := fold_upd (fun pos => hasBit pos (if Nat.ble c 4 then 2 else 0) = true)
    (add2 (broad && Nat.beq (maskPop (getAtD tab c 0)) 3) (if Nat.ble c 4 then 2 else 0) (if Nat.ble c 4 then 0 else 2))
    (Nat.add c 10) (getAtD words c []) st.1
  exact congrArg (·, _) this

theorem stage3 (lo2 : List Nat) (cs : List Nat) (st : List Nat) :
    cs.foldl (fun acc k =>
    let c := Nat.add 10 k
    let lm := getAtD lo2 c 0
    let inpBit := bitOf (Nat.mod c 5)
    let oppBase := if Nat.ble c 14 then 15 else 10
    let stepZ (hacc : List Nat) (z : Nat) :=
      if hasBit lm z then updAt hacc (Nat.add oppBase z) (fun m => maskSub m inpBit) else hacc
    stepZ (stepZ (stepZ (stepZ (stepZ acc 0) 1) 2) 3) 4) st =
    cs.foldl (fun acc k =>
      (fun hacc => updAt hacc (Nat.add (if Nat.ble (Nat.add 10 k) 14 then 15 else 10) 4) (fun m => if hasBit (getAtD lo2 (Nat.add 10 k) 0) 4 then maskSub m (bitOf (Nat.mod (Nat.add 10 k) 5)) else m))
      ((fun hacc => updAt hacc (Nat.add (if Nat.ble (Nat.add 10 k) 14 then 15 else 10) 3) (fun m => if hasBit (getAtD lo2 (Nat.add 10 k) 0) 3 then maskSub m (bitOf (Nat.mod (Nat.add 10 k) 5)) else m))
      ((fun hacc => updAt hacc (Nat.add (if Nat.ble (Nat.add 10 k) 14 then 15 else 10) 2) (fun m => if hasBit (getAtD lo2 (Nat.add 10 k) 0) 2 then maskSub m (bitOf (Nat.mod (Nat.add 10 k) 5)) else m))
      ((fun hacc => updAt hacc (Nat.add (if Nat.ble (Nat.add 10 k) 14 then 15 else 10) 1) (fun m => if hasBit (getAtD lo2 (Nat.add 10 k) 0) 1 then maskSub m (bitOf (Nat.mod (Nat.add 10 k) 5)) else m))
      ((fun hacc => updAt hacc (Nat.add (if Nat.ble (Nat.add 10 k) 14 then 15 else 10) 0) (fun m => if hasBit (getAtD lo2 (Nat.add 10 k) 0) 0 then maskSub m (bitOf (Nat.mod (Nat.add 10 k) 5)) else m))
        acc))))) st := by
  congr 1
  funext acc k
  dsimp only
  simp only [upd_if]

theorem fold1 (F G : Nat → Nat → Nat) (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Nat) :
    (List.range 10).foldl (fun (st : List Nat × List Nat) c =>
      (updAt st.1 (Nat.add c 10) (F c), updAt st.2 (Nat.add c 10) (G c)))
      ([t0, t1, t2, t3, t4, t5, t6, t7, t8, t9] ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9] ++ [30, 29, 27, 23, 15, 30, 29, 27, 23, 15]) =
    ([t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, F 0 0, F 1 0, F 2 0, F 3 0, F 4 0, F 5 0, F 6 0, F 7 0, F 8 0, F 9 0],
     [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, G 0 30, G 1 29, G 2 27, G 3 23, G 4 15, G 5 30, G 6 29, G 7 27, G 8 23, G 9 15]) := rfl

theorem fold3 (B : Nat → Nat → Nat → Nat) (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 : Nat) :
    (List.range 10).foldl (fun acc k =>
      updAt (updAt (updAt (updAt (updAt acc (Nat.add (if Nat.ble (Nat.add 10 k) 14 then 15 else 10) 0) (B k 0))
        (Nat.add (if Nat.ble (Nat.add 10 k) 14 then 15 else 10) 1) (B k 1))
        (Nat.add (if Nat.ble (Nat.add 10 k) 14 then 15 else 10) 2) (B k 2))
        (Nat.add (if Nat.ble (Nat.add 10 k) 14 then 15 else 10) 3) (B k 3))
        (Nat.add (if Nat.ble (Nat.add 10 k) 14 then 15 else 10) 4) (B k 4))
      [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9] =
    [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, (B 9 0 (B 8 0 (B 7 0 (B 6 0 (B 5 0 u0))))), (B 9 1 (B 8 1 (B 7 1 (B 6 1 (B 5 1 u1))))), (B 9 2 (B 8 2 (B 7 2 (B 6 2 (B 5 2 u2))))), (B 9 3 (B 8 3 (B 7 3 (B 6 3 (B 5 3 u3))))), (B 9 4 (B 8 4 (B 7 4 (B 6 4 (B 5 4 u4))))), (B 4 0 (B 3 0 (B 2 0 (B 1 0 (B 0 0 u5))))), (B 4 1 (B 3 1 (B 2 1 (B 1 1 (B 0 1 u6))))), (B 4 2 (B 3 2 (B 2 2 (B 1 2 (B 0 2 u7))))), (B 4 3 (B 3 3 (B 2 3 (B 1 3 (B 0 3 u8))))), (B 4 4 (B 3 4 (B 2 4 (B 1 4 (B 0 4 u9)))))] := by
  rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add, Nat.ble, ite_true, ite_false, Bool.false_eq_true, updAt]

theorem support_old (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Nat) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : List Nat) (broad : Bool)
    {L0 L1 L2 L3 L4 L5 L6 L7 L8 L9 : Nat}
    (h0 : Lc broad 0 t0 w0 0 = L0) (h1 : Lc broad 1 t1 w1 0 = L1) (h2 : maskOr (Lc broad 2 t2 w2 0) t0 = L2)
    (h3 : Lc broad 3 t3 w3 0 = L3) (h4 : Lc broad 4 t4 w4 0 = L4) (h5 : maskOr (Lc broad 5 t5 w5 0) t7 = L5)
    (h6 : Lc broad 6 t6 w6 0 = L6) (h7 : Lc broad 7 t7 w7 0 = L7) (h8 : Lc broad 8 t8 w8 0 = L8)
    (h9 : Lc broad 9 t9 w9 0 = L9) :
    computeSupport20 [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9] [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9] broad =
      ([t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9],
       [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9,
        Cc L5 L6 L7 L8 L9 0 (Uc 0 t0 30), Cc L5 L6 L7 L8 L9 1 (Uc 1 t1 29), Cc L5 L6 L7 L8 L9 2 (maskAnd (Uc 2 t2 27) t0),
        Cc L5 L6 L7 L8 L9 3 (Uc 3 t3 23), Cc L5 L6 L7 L8 L9 4 (Uc 4 t4 15),
        Cc L0 L1 L2 L3 L4 0 (maskAnd (Uc 5 t5 30) t7), Cc L0 L1 L2 L3 L4 1 (Uc 6 t6 29), Cc L0 L1 L2 L3 L4 2 (Uc 7 t7 27),
        Cc L0 L1 L2 L3 L4 3 (Uc 8 t8 23), Cc L0 L1 L2 L3 L4 4 (Uc 9 t9 15)]) := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold computeSupport20
  dsimp only
  rw [stage1, stage3]
  rw [fold1 (fun c => Lc broad c (getAtD [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9] c 0) (getAtD [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9] c []))
    (fun c => Uc c (getAtD [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9] c 0))]
  dsimp only [updAt]
  refine (congrArg (Prod.mk _) (fold3 (fun k z m => if hasBit (getAtD _ (Nat.add 10 k) 0) z then maskSub m (bitOf (Nat.mod (Nat.add 10 k) 5)) else m) ..)).trans ?_
  rfl
end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

theorem Lc_lo (broad : Bool) (c w : Nat) (ws : List Nat) (hw : w < 32) (hws : ∀ x ∈ ws, x < 32) (sd : Nat × Nat)
    (hs : sd ∈ [(2, 0), (0, 2)]) (h1 : (if Nat.ble c 4 then 2 else 0) = sd.1) (h2 : (if Nat.ble c 4 then 0 else 2) = sd.2) :
    Lc broad c w ws 0 = loCell (2 ^ sd.1) (2 ^ sd.2) (broad && one (low (low w))) ws ∧
      loCell (2 ^ sd.1) (2 ^ sd.2) (broad && one (low (low w))) ws < 32 := by
  unfold Lc
  rw [h1, h2, mPop3 w hw]
  obtain ⟨a, b⟩ := loCell_eq sd hs (broad && one (low (low w))) ws 0 (by decide) hws
  exact ⟨a.trans (lor0' _), b⟩

def upK (c w : Nat) : Nat :=
  ifK (Nat.ble 32 c) (ifK (noB w 1) (Nat.land (Nat.land c 31) 27) (Nat.land c 31)) (ifK (noB w 4) (Nat.land c 30) c)
theorem upK_eq : ∀ p ∈ [(0, 30, 30), (1, 29, 29), (2, 27, 27), (3, 23, 23), (4, 15, 15), (5, 30, 62), (6, 29, 61), (7, 27, 59), (8, 23, 55), (9, 15, 47)],
    ∀ w < 32, Uc p.1 w p.2.1 = upK p.2.2 w ∧ upK p.2.2 w < 32 := by decide +kernel

theorem Cc_eq (a0 a1 a2 a3 a4 z h : Nat) (h0 : a0 < 32) (h1 : a1 < 32) (h2 : a2 < 32) (h3 : a3 < 32) (h4 : a4 < 32)
    (hz : z < 5) (hh : h < 32) : Cc a0 a1 a2 a3 a4 z h = subM h (col (2 ^ z) [a0, a1, a2, a3, a4]) := by
  unfold Cc
  rw [mHas a0 h0 z hz, mHas a1 h1 z hz, mHas a2 h2 z hz, mHas a3 h3 z hz, mHas a4 h4 z hz]
  refine (cut5 h hh _ _ _ _ _).trans ?_
  simp only [Bool.not_not]
  rfl

theorem col_lt (Z a0 a1 a2 a3 a4 : Nat) : col Z [a0, a1, a2, a3, a4] < 32 := by
  show (ifK (noB a0 Z) (ifK (noB a1 Z) (ifK (noB a2 Z) (ifK (noB a3 Z) (ifK (noB a4 Z) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (noB a4 Z) 0 (Nat.lor 16 0))))
      (Nat.lor 4 (ifK (noB a3 Z) (ifK (noB a4 Z) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (noB a4 Z) 0 (Nat.lor 16 0))))))
      (Nat.lor 2 (ifK (noB a2 Z) (ifK (noB a3 Z) (ifK (noB a4 Z) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (noB a4 Z) 0 (Nat.lor 16 0))))
      (Nat.lor 4 (ifK (noB a3 Z) (ifK (noB a4 Z) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (noB a4 Z) 0 (Nat.lor 16 0))))))))
     (Nat.lor 1 (ifK (noB a1 Z) (ifK (noB a2 Z) (ifK (noB a3 Z) (ifK (noB a4 Z) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (noB a4 Z) 0 (Nat.lor 16 0))))
      (Nat.lor 4 (ifK (noB a3 Z) (ifK (noB a4 Z) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (noB a4 Z) 0 (Nat.lor 16 0))))))
      (Nat.lor 2 (ifK (noB a2 Z) (ifK (noB a3 Z) (ifK (noB a4 Z) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (noB a4 Z) 0 (Nat.lor 16 0))))
      (Nat.lor 4 (ifK (noB a3 Z) (ifK (noB a4 Z) 0 (Nat.lor 16 0)) (Nat.lor 8 (ifK (noB a4 Z) 0 (Nat.lor 16 0)))))))))) < 32
  generalize noB a0 Z = b0; generalize noB a1 Z = b1; generalize noB a2 Z = b2; generalize noB a3 Z = b3; generalize noB a4 Z = b4
  revert b0 b1 b2 b3 b4
  decide +kernel

theorem landC (a b : Nat) : Nat.land a b = Nat.land b a := Nat.and_comm a b
def lt32 (xs : List Nat) : Prop := ∀ x ∈ xs, x < 32

theorem supportK_eq (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Nat) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : List Nat) (broad : Bool)
    (ht0 : t0 < 32) (ht1 : t1 < 32) (ht2 : t2 < 32) (ht3 : t3 < 32) (ht4 : t4 < 32) (ht5 : t5 < 32) (ht6 : t6 < 32) (ht7 : t7 < 32) (ht8 : t8 < 32) (ht9 : t9 < 32)
    (hw0 : ∀ x ∈ w0, x < 32) (hw1 : ∀ x ∈ w1, x < 32) (hw2 : ∀ x ∈ w2, x < 32) (hw3 : ∀ x ∈ w3, x < 32) (hw4 : ∀ x ∈ w4, x < 32) (hw5 : ∀ x ∈ w5, x < 32) (hw6 : ∀ x ∈ w6, x < 32) (hw7 : ∀ x ∈ w7, x < 32) (hw8 : ∀ x ∈ w8, x < 32) (hw9 : ∀ x ∈ w9, x < 32) :
    ∃ lo hi, computeSupport20 [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9] [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9] broad = (lo, hi) ∧ lo.length = 20 ∧ hi.length = 20 ∧ lt32 lo ∧ lt32 hi ∧
      ∀ k, supportK [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9] [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9] broad k = k lo hi := by
  obtain ⟨a0, b0⟩ := Lc_lo broad 0 t0 w0 ht0 hw0 (2, 0) (by decide) rfl rfl
  obtain ⟨c0, d0⟩ := upK_eq (0, 30, 30) (by decide) t0 ht0
  obtain ⟨a1, b1⟩ := Lc_lo broad 1 t1 w1 ht1 hw1 (2, 0) (by decide) rfl rfl
  obtain ⟨c1, d1⟩ := upK_eq (1, 29, 29) (by decide) t1 ht1
  obtain ⟨a2, b2⟩ := Lc_lo broad 2 t2 w2 ht2 hw2 (2, 0) (by decide) rfl rfl
  obtain ⟨c2, d2⟩ := upK_eq (2, 27, 27) (by decide) t2 ht2
  obtain ⟨a3, b3⟩ := Lc_lo broad 3 t3 w3 ht3 hw3 (2, 0) (by decide) rfl rfl
  obtain ⟨c3, d3⟩ := upK_eq (3, 23, 23) (by decide) t3 ht3
  obtain ⟨a4, b4⟩ := Lc_lo broad 4 t4 w4 ht4 hw4 (2, 0) (by decide) rfl rfl
  obtain ⟨c4, d4⟩ := upK_eq (4, 15, 15) (by decide) t4 ht4
  obtain ⟨a5, b5⟩ := Lc_lo broad 5 t5 w5 ht5 hw5 (0, 2) (by decide) rfl rfl
  obtain ⟨c5, d5⟩ := upK_eq (5, 30, 62) (by decide) t5 ht5
  obtain ⟨a6, b6⟩ := Lc_lo broad 6 t6 w6 ht6 hw6 (0, 2) (by decide) rfl rfl
  obtain ⟨c6, d6⟩ := upK_eq (6, 29, 61) (by decide) t6 ht6
  obtain ⟨a7, b7⟩ := Lc_lo broad 7 t7 w7 ht7 hw7 (0, 2) (by decide) rfl rfl
  obtain ⟨c7, d7⟩ := upK_eq (7, 27, 59) (by decide) t7 ht7
  obtain ⟨a8, b8⟩ := Lc_lo broad 8 t8 w8 ht8 hw8 (0, 2) (by decide) rfl rfl
  obtain ⟨c8, d8⟩ := upK_eq (8, 23, 55) (by decide) t8 ht8
  obtain ⟨a9, b9⟩ := Lc_lo broad 9 t9 w9 ht9 hw9 (0, 2) (by decide) rfl rfl
  obtain ⟨c9, d9⟩ := upK_eq (9, 15, 47) (by decide) t9 ht9
  simp only [] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  have a2' := (congrArg (maskOr · t0) a2).trans ((mOr _ b2 _ ht0).trans (lorC _ _))
  have b2' := lor_lt ht0 b2
  have a5' := (congrArg (maskOr · t7) a5).trans ((mOr _ b5 _ ht7).trans (lorC _ _))
  have b5' := lor_lt ht7 b5
  have c2' := (congrArg (maskAnd · t0) c2).trans ((mAnd _ d2 _ ht0).trans (landC _ _))
  have d2' : Nat.land t0 (upK 27 t2) < 32 := land_lt ht0
  have c5' := (congrArg (maskAnd · t7) c5).trans ((mAnd _ d5 _ ht7).trans (landC _ _))
  have d5' : Nat.land t7 (upK 62 t5) < 32 := land_lt ht7
  have E := support_old t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 broad a0 a1 a2' a3 a4 a5' a6 a7 a8 a9
  rw [c0, c1, c2', c3, c4, c5', c6, c7, c8, c9] at E
  have e0 := Cc_eq _ _ _ _ _ 0 _ b5' b6 b7 b8 b9 (by decide) d0
  have e1 := Cc_eq _ _ _ _ _ 1 _ b5' b6 b7 b8 b9 (by decide) d1
  have e2 := Cc_eq _ _ _ _ _ 2 _ b5' b6 b7 b8 b9 (by decide) d2'
  have e3 := Cc_eq _ _ _ _ _ 3 _ b5' b6 b7 b8 b9 (by decide) d3
  have e4 := Cc_eq _ _ _ _ _ 4 _ b5' b6 b7 b8 b9 (by decide) d4
  have e5 := Cc_eq _ _ _ _ _ 0 _ b0 b1 b2' b3 b4 (by decide) d5'
  have e6 := Cc_eq _ _ _ _ _ 1 _ b0 b1 b2' b3 b4 (by decide) d6
  have e7 := Cc_eq _ _ _ _ _ 2 _ b0 b1 b2' b3 b4 (by decide) d7
  have e8 := Cc_eq _ _ _ _ _ 3 _ b0 b1 b2' b3 b4 (by decide) d8
  have e9 := Cc_eq _ _ _ _ _ 4 _ b0 b1 b2' b3 b4 (by decide) d9
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at E
  refine ⟨_, _, E, rfl, rfl, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | (refine subM_lt _ ?_ _ ?_ <;> first | assumption | exact col_lt _ _ _ _ _ _)
  · intro k
    unfold supportK
    simp only [fL_eq]
    cases broad <;> rfl
end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

def U (b : Bool) (a v : Nat) : Nat := if b = true then maskOr a v else a
def pk (b0 b1 b2 b3 b4 : Bool) : Nat :=
  ifK b0 (Nat.lor 1 (ifK b1 (Nat.lor 2 (ifK b2 (Nat.lor 4 (ifK b3 (Nat.lor 8 (ifK b4 (Nat.lor 16 0) 0)) (ifK b4 (Nat.lor 16 0) 0)))
    (ifK b3 (Nat.lor 8 (ifK b4 (Nat.lor 16 0) 0)) (ifK b4 (Nat.lor 16 0) 0))))
    (ifK b2 (Nat.lor 4 (ifK b3 (Nat.lor 8 (ifK b4 (Nat.lor 16 0) 0)) (ifK b4 (Nat.lor 16 0) 0)))
    (ifK b3 (Nat.lor 8 (ifK b4 (Nat.lor 16 0) 0)) (ifK b4 (Nat.lor 16 0) 0)))))
   (ifK b1 (Nat.lor 2 (ifK b2 (Nat.lor 4 (ifK b3 (Nat.lor 8 (ifK b4 (Nat.lor 16 0) 0)) (ifK b4 (Nat.lor 16 0) 0)))
    (ifK b3 (Nat.lor 8 (ifK b4 (Nat.lor 16 0) 0)) (ifK b4 (Nat.lor 16 0) 0))))
    (ifK b2 (Nat.lor 4 (ifK b3 (Nat.lor 8 (ifK b4 (Nat.lor 16 0) 0)) (ifK b4 (Nat.lor 16 0) 0)))
    (ifK b3 (Nat.lor 8 (ifK b4 (Nat.lor 16 0) 0)) (ifK b4 (Nat.lor 16 0) 0))))
theorem pk_eq (Z a b c d e : Nat) : pureK Z [a, b, c, d, e] =
    pk (Nat.beq a Z) (Nat.beq b Z) (Nat.beq c Z) (Nat.beq d Z) (Nat.beq e Z) := rfl
theorem pk_lt : ∀ b0 b1 b2 b3 b4 : Bool, pk b0 b1 b2 b3 b4 < 32 := by decide +kernel
theorem P5 : ∀ a < 32, ∀ b0 b1 b2 b3 b4 : Bool,
    U b4 (U b3 (U b2 (U b1 (U b0 a (bitOf 0)) (bitOf 1)) (bitOf 2)) (bitOf 3)) (bitOf 4) = Nat.lor a (pk b0 b1 b2 b3 b4) := by decide +kernel
theorem or2 : ∀ a < 32, ∀ v < 32, maskOr (maskOr a v) v = maskOr a v := by decide +kernel
theorem V5 (a v : Nat) (ha : a < 32) (hv : v < 32) (b0 b1 b2 b3 b4 : Bool) :
    U b4 (U b3 (U b2 (U b1 (U b0 a v) v) v) v) v = Nat.lor a (ifK (Nat.beq (pk b0 b1 b2 b3 b4) 0) 0 v) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp only [U, ite_true, ite_false, Bool.false_eq_true, or2 a ha v hv] <;>
    first | exact mOr a ha v hv | exact (lor0 a).symm
theorem X5 : ∀ b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : Bool,
    (false || b0 || b1 || b2 || b3 || b4 || c0 || c1 || c2 || c3 || c4) =
      notK (Nat.beq (Nat.lor (pk b0 b1 b2 b3 b4) (pk c0 c1 c2 c3 c4)) 0) := by decide +kernel

theorem scan_step (lo hi : List Nat) (z h : Nat) (hh : h < 32) (hz : z < 5) (rest : List Nat)
    (c kP bL : Nat) (xy : Bool) (l0 l1 l2 l3 : Nat) :
    scanSingleAxis lo hi z (h :: rest) c kP bL xy l0 l1 l2 l3 =
    scanSingleAxis lo hi z rest (Nat.add c 1) (U (Nat.beq h (2 ^ z)) kP (bitOf (Nat.mod c 5)))
      (U (Nat.beq h (2 ^ z)) bL (getAtD lo (Nat.add (Nat.mul (Nat.div c 5) 5) z) 0))
      (xy || (Nat.beq h (2 ^ z) && Nat.ble c 9))
      (if Nat.beq (Nat.div c 5) 0 then U (Nat.beq h (2 ^ z)) l0 (bitOf (Nat.mod c 5)) else l0)
      (if Nat.beq (Nat.div c 5) 1 then U (Nat.beq h (2 ^ z)) l1 (bitOf (Nat.mod c 5)) else l1)
      (if Nat.beq (Nat.div c 5) 2 then U (Nat.beq h (2 ^ z)) l2 (bitOf (Nat.mod c 5)) else l2)
      (if Nat.beq (Nat.div c 5) 3 then U (Nat.beq h (2 ^ z)) l3 (bitOf (Nat.mod c 5)) else l3) := by
  have e := mSing h hh z hz
  rw [scanSingleAxis.eq_def]
  dsimp only
  cases hm : maskSingle h with
  | none => rw [hm] at e; dsimp only at e; rw [← e]; simp [U]
  | some z' =>
    rw [hm] at e; dsimp only at e; rw [← e]
    dsimp only
    cases Nat.beq z' z <;> simp [U]

theorem Y5 : ∀ xy b0 b1 b2 b3 b4 : Bool, (xy || (b0 && true) || (b1 && true) || (b2 && true) || (b3 && true) || (b4 && true)) =
    (xy || notK (Nat.beq (pk b0 b1 b2 b3 b4) 0)) := by decide +kernel
theorem N5 : ∀ xy b0 b1 b2 b3 b4 : Bool, (xy || (b0 && false) || (b1 && false) || (b2 && false) || (b3 && false) || (b4 && false)) = xy := by decide +kernel
theorem scanL0 (lo hi : List Nat) (z : Nat) (hz : z < 5) (hv : ∀ n, getAtD lo n 0 < 32) (h0 h1 h2 h3 h4 : Nat)
    (a0 : h0 < 32) (a1 : h1 < 32) (a2 : h2 < 32) (a3 : h3 < 32) (a4 : h4 < 32) (rest : List Nat)
    (kP bL : Nat) (xy : Bool) (l0 l1 l2 l3 : Nat) (hk : kP < 32) (hb : bL < 32) (hl : l0 < 32) :
    scanSingleAxis lo hi z (h0 :: h1 :: h2 :: h3 :: h4 :: rest) 0 kP bL xy l0 l1 l2 l3 =
    scanSingleAxis lo hi z rest 5 (Nat.lor kP (pureK (2 ^ z) [h0, h1, h2, h3, h4]))
      (Nat.lor bL (ifK (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0) 0 (getAtD lo (Nat.add 0 z) 0))) (xy || notK (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0)) (Nat.lor l0 (pureK (2 ^ z) [h0, h1, h2, h3, h4])) l1 l2 l3 := by
  rw [scan_step _ _ _ _ a0 hz, scan_step _ _ _ _ a1 hz, scan_step _ _ _ _ a2 hz, scan_step _ _ _ _ a3 hz, scan_step _ _ _ _ a4 hz, pk_eq]
  generalize Nat.beq h0 _ = b0; generalize Nat.beq h1 _ = b1; generalize Nat.beq h2 _ = b2; generalize Nat.beq h3 _ = b3; generalize Nat.beq h4 _ = b4
  rw [← P5 kP hk, ← P5 l0 hl, ← V5 bL _ hb (hv _), ← Y5]
  rfl
theorem scanL1 (lo hi : List Nat) (z : Nat) (hz : z < 5) (hv : ∀ n, getAtD lo n 0 < 32) (h0 h1 h2 h3 h4 : Nat)
    (a0 : h0 < 32) (a1 : h1 < 32) (a2 : h2 < 32) (a3 : h3 < 32) (a4 : h4 < 32) (rest : List Nat)
    (kP bL : Nat) (xy : Bool) (l0 l1 l2 l3 : Nat) (hk : kP < 32) (hb : bL < 32) (hl : l1 < 32) :
    scanSingleAxis lo hi z (h0 :: h1 :: h2 :: h3 :: h4 :: rest) 5 kP bL xy l0 l1 l2 l3 =
    scanSingleAxis lo hi z rest 10 (Nat.lor kP (pureK (2 ^ z) [h0, h1, h2, h3, h4]))
      (Nat.lor bL (ifK (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0) 0 (getAtD lo (Nat.add 5 z) 0))) (xy || notK (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0)) l0 (Nat.lor l1 (pureK (2 ^ z) [h0, h1, h2, h3, h4])) l2 l3 := by
  rw [scan_step _ _ _ _ a0 hz, scan_step _ _ _ _ a1 hz, scan_step _ _ _ _ a2 hz, scan_step _ _ _ _ a3 hz, scan_step _ _ _ _ a4 hz, pk_eq]
  generalize Nat.beq h0 _ = b0; generalize Nat.beq h1 _ = b1; generalize Nat.beq h2 _ = b2; generalize Nat.beq h3 _ = b3; generalize Nat.beq h4 _ = b4
  rw [← P5 kP hk, ← P5 l1 hl, ← V5 bL _ hb (hv _), ← Y5]
  rfl
theorem scanL2 (lo hi : List Nat) (z : Nat) (hz : z < 5) (hv : ∀ n, getAtD lo n 0 < 32) (h0 h1 h2 h3 h4 : Nat)
    (a0 : h0 < 32) (a1 : h1 < 32) (a2 : h2 < 32) (a3 : h3 < 32) (a4 : h4 < 32) (rest : List Nat)
    (kP bL : Nat) (xy : Bool) (l0 l1 l2 l3 : Nat) (hk : kP < 32) (hb : bL < 32) (hl : l2 < 32) :
    scanSingleAxis lo hi z (h0 :: h1 :: h2 :: h3 :: h4 :: rest) 10 kP bL xy l0 l1 l2 l3 =
    scanSingleAxis lo hi z rest 15 (Nat.lor kP (pureK (2 ^ z) [h0, h1, h2, h3, h4]))
      (Nat.lor bL (ifK (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0) 0 (getAtD lo (Nat.add 10 z) 0))) xy l0 l1 (Nat.lor l2 (pureK (2 ^ z) [h0, h1, h2, h3, h4])) l3 := by
  rw [scan_step _ _ _ _ a0 hz, scan_step _ _ _ _ a1 hz, scan_step _ _ _ _ a2 hz, scan_step _ _ _ _ a3 hz, scan_step _ _ _ _ a4 hz, pk_eq]
  generalize Nat.beq h0 _ = b0; generalize Nat.beq h1 _ = b1; generalize Nat.beq h2 _ = b2; generalize Nat.beq h3 _ = b3; generalize Nat.beq h4 _ = b4
  rw [← P5 kP hk, ← P5 l2 hl, ← V5 bL _ hb (hv _)]
  conv => rhs; rw [← N5 xy b0 b1 b2 b3 b4]
  rfl
theorem scanL3 (lo hi : List Nat) (z : Nat) (hz : z < 5) (hv : ∀ n, getAtD lo n 0 < 32) (h0 h1 h2 h3 h4 : Nat)
    (a0 : h0 < 32) (a1 : h1 < 32) (a2 : h2 < 32) (a3 : h3 < 32) (a4 : h4 < 32) (rest : List Nat)
    (kP bL : Nat) (xy : Bool) (l0 l1 l2 l3 : Nat) (hk : kP < 32) (hb : bL < 32) (hl : l3 < 32) :
    scanSingleAxis lo hi z (h0 :: h1 :: h2 :: h3 :: h4 :: rest) 15 kP bL xy l0 l1 l2 l3 =
    scanSingleAxis lo hi z rest 20 (Nat.lor kP (pureK (2 ^ z) [h0, h1, h2, h3, h4]))
      (Nat.lor bL (ifK (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0) 0 (getAtD lo (Nat.add 15 z) 0))) xy l0 l1 l2 (Nat.lor l3 (pureK (2 ^ z) [h0, h1, h2, h3, h4])) := by
  rw [scan_step _ _ _ _ a0 hz, scan_step _ _ _ _ a1 hz, scan_step _ _ _ _ a2 hz, scan_step _ _ _ _ a3 hz, scan_step _ _ _ _ a4 hz, pk_eq]
  generalize Nat.beq h0 _ = b0; generalize Nat.beq h1 _ = b1; generalize Nat.beq h2 _ = b2; generalize Nat.beq h3 _ = b3; generalize Nat.beq h4 _ = b4
  rw [← P5 kP hk, ← P5 l3 hl, ← V5 bL _ hb (hv _)]
  conv => rhs; rw [← N5 xy b0 b1 b2 b3 b4]
  rfl

theorem lor0L (a b : Nat) (h : b = Nat.lor 0 a) : b = a := h.trans (lor0' a)
theorem pure_lt (Z a b c d e : Nat) : pureK Z [a, b, c, d, e] < 32 := by rw [pk_eq]; exact pk_lt ..
theorem ik_lt (b : Bool) (v : Nat) (h : v < 32) : ifK b 0 v < 32 := by cases b <;> first | exact h | exact (by decide : 0 < 32)
theorem scan_eq (lo : List Nat) (z : Nat) (hz : z < 5) (hv : ∀ n, getAtD lo n 0 < 32)
    (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 : Nat) (hi : List Nat)
    (e : hi = [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]) (hl : lt32 hi) :
    scanSingleAxis lo hi z hi 0 0 0 false 0 0 0 0 =
      (fun l0 l1 l2 l3 => (Nat.lor (Nat.lor (Nat.lor l0 l1) l2) l3,
        Nat.lor (Nat.lor (Nat.lor (ifK (Nat.beq l0 0) 0 (getAtD lo z 0)) (ifK (Nat.beq l1 0) 0 (getAtD lo (Nat.add 5 z) 0)))
          (ifK (Nat.beq l2 0) 0 (getAtD lo (Nat.add 10 z) 0))) (ifK (Nat.beq l3 0) 0 (getAtD lo (Nat.add 15 z) 0)),
        notK (Nat.beq (Nat.lor l0 l1) 0), l0, l1, l2, l3))
      (pureK (2 ^ z) [h0, h1, h2, h3, h4]) (pureK (2 ^ z) [h5, h6, h7, h8, h9])
      (pureK (2 ^ z) [g0, g1, g2, g3, g4]) (pureK (2 ^ z) [g5, g6, g7, g8, g9]) := by
  have hl' := hl
  rw [e] at hl
  simp only [lt32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hl
  have z32 : (0 : Nat) < 32 := by decide
  have lt0 : ∀ {a}, a < 32 → Nat.lor 0 a < 32 := fun h => lor_lt z32 h
  have L0 := scanL0 lo hi z hz hv _ _ _ _ _ a0 a1 a2 a3 a4 [h5, h6, h7, h8, h9, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9] 0 0 false 0 0 0 0 z32 z32 z32
  have p0 := pure_lt (2 ^ z) h0 h1 h2 h3 h4
  have v0 := ik_lt (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0) _ (hv (Nat.add 0 z))
  simp only [lor0', Bool.false_or] at L0
  have L1 := scanL1 lo hi z hz hv _ _ _ _ _ a5 a6 a7 a8 a9 [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9] _ _
    (notK (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0)) (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0 0 0 p0 v0 z32
  have p1 := lor_lt p0 (pure_lt (2 ^ z) h5 h6 h7 h8 h9)
  have v1 := lor_lt v0 (ik_lt (Nat.beq (pureK (2 ^ z) [h5, h6, h7, h8, h9]) 0) _ (hv (Nat.add 5 z)))
  simp only [lor0'] at L1
  have L2 := scanL2 lo hi z hz hv _ _ _ _ _ c0 c1 c2 c3 c4 [g5, g6, g7, g8, g9] _ _
    (notK (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0) || notK (Nat.beq (pureK (2 ^ z) [h5, h6, h7, h8, h9]) 0))
    (pureK (2 ^ z) [h0, h1, h2, h3, h4]) (pureK (2 ^ z) [h5, h6, h7, h8, h9]) 0 0 p1 v1 z32
  have p2 := lor_lt p1 (pure_lt (2 ^ z) g0 g1 g2 g3 g4)
  have v2 := lor_lt v1 (ik_lt (Nat.beq (pureK (2 ^ z) [g0, g1, g2, g3, g4]) 0) _ (hv (Nat.add 10 z)))
  simp only [lor0'] at L2
  have L3 := scanL3 lo hi z hz hv _ _ _ _ _ c5 c6 c7 c8 c9 [] _ _
    (notK (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0) || notK (Nat.beq (pureK (2 ^ z) [h5, h6, h7, h8, h9]) 0))
    (pureK (2 ^ z) [h0, h1, h2, h3, h4]) (pureK (2 ^ z) [h5, h6, h7, h8, h9]) (pureK (2 ^ z) [g0, g1, g2, g3, g4]) 0 p2 v2 z32
  simp only [lor0'] at L3
  have T := L0.trans (L1.trans (L2.trans L3))
  have xe : ∀ a < 32, ∀ b < 32, (notK (Nat.beq a 0) || notK (Nat.beq b 0)) = notK (Nat.beq (Nat.lor a b) 0) := by decide +kernel
  rw [xe _ p0 _ (pure_lt ..), ← e, show (Nat.add 0 z) = z from Nat.zero_add z] at T
  exact T
end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

/-! ### split cells -/
theorem mPairU : ∀ h < 32, ∀ z < 5, ∀ k < 32,
    (match maskPair h with
     | some (u, v) => if Nat.beq u z then maskOr k (bitOf v) else if Nat.beq v z then maskOr k (bitOf u) else k
     | none => k) = Nat.lor k (ifK (one (low h) && notK (noB h (2 ^ z))) (subM h (2 ^ z)) 0) := by decide +kernel

theorem splitK_lt (Z : Nat) (hZ : Z < 32) : ∀ (xs : List Nat) (s : Nat), lt32 xs → splitK Z xs s < 32
  | [], _, _ => by show 0 < 32; decide
  | h :: xs, s, hx => by
    have ih := splitK_lt Z hZ xs (Nat.div s 2) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hh := hx h (List.mem_cons_self ..)
    show ifK (Nat.beq s 0) 0 (ifK (Nat.beq (Nat.land s 1) 0) (splitK Z xs (Nat.div s 2))
        (ifK (Bool.rec (motive := fun _ => Bool) false (notK (noB h Z)) (one (low h))) (Nat.lor (subM h Z) (splitK Z xs (Nat.div s 2))) (splitK Z xs (Nat.div s 2)))) < 32
    cases Nat.beq s 0 <;> cases Nat.beq (Nat.land s 1) 0 <;>
      cases (Bool.rec (motive := fun _ => Bool) false (notK (noB h Z)) (one (low h)) : Bool) <;>
      first | exact ih | exact (by decide : 0 < 32) | exact lor_lt (subM_lt h hh Z hZ) ih

theorem splitK_zero (Z : Nat) (xs : List Nat) : splitK Z xs 0 = 0 := by cases xs <;> rfl

theorem scanSplit_eq (hi : List Nat) (sm z : Nat) (hz : z < 5) : ∀ (xs : List Nat) (c k : Nat) (n : Nat), c + n = 10 →
    lt32 xs → k < 32 → scanSplitK hi sm z xs c k = Nat.lor k (splitK (2 ^ z) (takeK xs n) (sm / 2 ^ c))
  | [], c, k, n, _, _, _ => (lor0 k).symm
  | h :: xs, c, k, 0, hc, _, _ => by
    have : c = 10 := hc
    subst this
    show (if Nat.ble 10 10 then k else _) = _
    exact (lor0 k).symm
  | h :: xs, c, k, n + 1, hc, hx, hk => by
    have hh := hx h (List.mem_cons_self ..)
    have hZ := (bitLt z hz).2
    have hb : Nat.ble 10 c = false := by
      cases hq : Nat.ble 10 c with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true hq; omega
    have M : scanSplitK hi sm z (h :: xs) c k = if Nat.ble 10 c = true then k else scanSplitK hi sm z xs (Nat.add c 1)
        (if hasBit10 sm c = true then Nat.lor k (ifK (one (low h) && notK (noB h (2 ^ z))) (subM h (2 ^ z)) 0) else k) := by
      rw [scanSplitK.eq_def]
      exact congrArg (fun q => if Nat.ble 10 c = true then k else scanSplitK hi sm z xs (Nat.add c 1) (if hasBit10 sm c = true then q else k))
        (mPairU h hh z hz k hk)
    rw [M, hb]
    simp only [Bool.false_eq_true, ite_false]
    have hk' : (if hasBit10 sm c = true then Nat.lor k (ifK (one (low h) && notK (noB h (2 ^ z))) (subM h (2 ^ z)) 0) else k) < 32 := by
      cases hasBit10 sm c
      · exact hk
      · refine lor_lt hk ?_
        cases (one (low h) && notK (noB h (2 ^ z)))
        · exact (by decide : 0 < 32)
        · exact subM_lt h hh _ hZ
    rw [scanSplit_eq hi sm z hz xs (Nat.add c 1) _ n (by show c + 1 + n = 10; omega) (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hk']
    have hd : sm / 2 ^ (Nat.add c 1) = Nat.div (sm / 2 ^ c) 2 := by
      show sm / 2 ^ (c + 1) = sm / 2 ^ c / 2
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hbit : hasBit10 sm c = !(Nat.beq (Nat.land (sm / 2 ^ c) 1) 0) := by
      show Nat.beq (sm / 2 ^ c % 2) 1 = !(Nat.beq ((sm / 2 ^ c) &&& 1) 0)
      rw [Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (sm / 2 ^ c) with q | q <;> rw [q] <;> rfl
    rw [hd, hbit]
    generalize sm / 2 ^ c = s
    show _ = Nat.lor k (ifK (Nat.beq s 0) 0 (ifK (Nat.beq (Nat.land s 1) 0) (splitK (2 ^ z) (takeK xs n) (Nat.div s 2))
        (ifK (Bool.rec (motive := fun _ => Bool) false (notK (noB h (2 ^ z))) (one (low h))) (Nat.lor (subM h (2 ^ z)) (splitK (2 ^ z) (takeK xs n) (Nat.div s 2))) (splitK (2 ^ z) (takeK xs n) (Nat.div s 2)))))
    cases hs : Nat.beq s 0 with
    | true =>
      have := Nat.eq_of_beq_eq_true hs
      subst this
      show Nat.lor k (splitK _ _ 0) = _
      rw [splitK_zero]; rfl
    | false =>
      cases Nat.beq (Nat.land s 1) 0
      · rw [rand]
        cases (one (low h) && notK (noB h (2 ^ z)))
        · show Nat.lor (Nat.lor k 0) _ = _
          rw [lor0]; rfl
        · exact lorA ..
      · rfl

/-! ### generic scan over rows -/
theorem edges_cons (av : Nat → Nat → Nat) (f : Nat → Nat → Nat → List Edge → List Edge) (Z c w : Nat) (rows : List (Nat × Nat)) (n : Nat) :
    edgesK av f Z ((c, w) :: rows) n = ifK (noB (av c w) Z) (edgesK av f Z rows n) (f c w n (edgesK av f Z rows (Nat.succ n))) := rfl

/-- per-axis variables -/
def varsK (av : Nat → Nat → Nat) (Z : Nat) (rows : List (Nat × Nat)) : Nat → List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun r _ ih n => ifK (noB (av r.1 r.2) Z) (0 :: ih n) (n :: ih (Nat.succ n))) rows

theorem specK_eq (av : Nat → Nat → Nat) : ∀ (rows : List (Nat × Nat)) (a x i j k : Nat),
    zipRows5 rows (varsK av 1 rows a) (varsK av 2 rows x) (varsK av 4 rows i) (varsK av 8 rows j) (varsK av 16 rows k) =
      specK av rows a x i j k
  | [], _, _, _, _, _ => rfl
  | (c, w) :: rows, a, x, i, j, k => by
    have v : ∀ Z n, varsK av Z ((c, w) :: rows) n = ifK (noB (av c w) Z) 0 n :: varsK av Z rows (ifK (noB (av c w) Z) n (Nat.succ n)) := by
      intro Z n
      show ifK (noB (av c w) Z) _ _ = _
      cases noB (av c w) Z <;> rfl
    rw [v, v, v, v, v]
    have r : specK av ((c, w) :: rows) a x i j k = fN (av c w) fun m =>
      fB (noB m 1) fun ba => fB (noB m 2) fun bx => fB (noB m 4) fun bi => fB (noB m 8) fun bj => fB (noB m 16) fun bk =>
      ⟨Nat.div c 5, Nat.mod c 5, ⟨ifK ba 0 a, ifK bx 0 x, ifK bi 0 i, ifK bj 0 j, ifK bk 0 k⟩⟩ ::
        specK av rows (ifK ba a (Nat.succ a)) (ifK bx x (Nat.succ x)) (ifK bi i (Nat.succ i)) (ifK bj j (Nat.succ j)) (ifK bk k (Nat.succ k)) := rfl
    rw [r, fN_eq]
    simp only [fB_eq]
    rw [← specK_eq av rows]
    rfl
end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

theorem mHas' (m : Nat) (h : m < 32) (z : Nat) (hz : z < 5) : hasBit m z = !noB m (2 ^ z) := mHas m h z hz
theorem beqPow : ∀ z < 5, ∀ y < 5, Nat.beq z y = Nat.beq (2 ^ z) (2 ^ y) := by decide +kernel
theorem shl : ∀ i < 5, Nat.shiftLeft 1 i = bitOf i ∧ bitOf i < 32 := by decide +kernel
theorem lay4 (l0 l1 l2 l3 : Nat) : ∀ n < 4, (match n with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3) = nth [l0, l1, l2, l3] n
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
theorem getD_lt {xs : List Nat} (h : lt32 xs) : ∀ n, getAtD xs n 0 < 32 := by
  induction xs with
  | nil => intro n; exact (by decide : 0 < 32)
  | cons x xs ih =>
    intro n
    cases n with
    | zero => exact h x (List.mem_cons_self ..)
    | succ n => exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) n

theorem rowS (hi : List Nat) (hl : lt32 hi) (st0 : Bool) (z km bm : Nat) (hz : z < 5) (hkm : km < 32) (hbm : bm < 32)
    (xy : Bool) (l0 l1 l2 l3 : Nat) (h0 : l0 < 32) (h1 : l1 < 32) (h2 : l2 < 32) (h3 : l3 < 32) (c w u : Nat) (hc : c < 20) (hw : w < 32)
    (tl er : List Edge) :
    let hc := getAtD hi c 0
    let avail := if (Nat.ble 10 c || (st0 && Nat.beq (maskPop hc) 3)) = true then hc else w
    let isAvailOne := Nat.beq (maskPop avail) 1
    let minV := if isAvailOne then 2 else if hasBit w z then 1 else 0
    let e1 : List Edge := ⟨u, ZERO, Nat.add OFF minV⟩ :: er
    let isSingleC := match maskSingle hc with | some _ => true | none => false
    let e2 := if isAvailOne then
              if isSingleC then ⟨BETA, u, OFF⟩ :: ⟨u, BETA, OFF⟩ :: e1
              else ⟨BETA, u, Nat.sub OFF 1⟩ :: ⟨u, BETA, Nat.add OFF 1⟩ :: e1
            else e1
    let layer := Nat.div c 5
    let inp := Nat.mod c 5
    let lsM := match layer with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3
    let sameLayerSingle := !(Nat.beq (maskSub lsM (bitOf inp)) 0)
    let missK := !(maskSubEq km hc)
    let distinct :=
            (Nat.ble c 9 && !isSingleC) ||
            (Nat.ble 10 c && xy) ||
            (Nat.beq (maskPop km) 2 && !(hasBit km inp))
    let missB := !(maskSubEq bm hc) || (xy && Nat.beq (maskPop hc) 2)
    let e3 := if sameLayerSingle || (missK && distinct) then ⟨BETA, u, Nat.add OFF 1⟩ :: e2
            else if missK || missB then ⟨BETA, u, OFF⟩ :: e2
            else e2
    let moving := if Nat.beq layer 0 || Nat.beq layer 3 then 2 else 0
    let targetIdx := if Nat.ble c 9 then Nat.add c 10 else Nat.sub c 10
    let target := getAtD hi targetIdx 0
    let singleIsMoving := match maskSingle hc with | some z' => Nat.beq z' moving | none => false
    let e4 := if !(Nat.beq z moving) && !(hasBit target z) && (hasBit w moving || singleIsMoving) then
              ⟨ZERO, u, OFF⟩ :: e3
            else if Nat.beq z moving && !(hasBit target z) then
              ⟨ZERO, u, Nat.sub OFF 1⟩ :: e3
            else e3
    e4.reverse ++ tl = er.reverse ++ rowES hi st0 (2 ^ z) km bm xy l0 l1 l2 l3 c w u tl := by
  intro hc' avail isAvailOne minV e1 isSingleC e2 layer inp lsM sameLayerSingle missK distinct missB e3 moving targetIdx target singleIsMoving e4
  have hh : hc' < 32 := getD_lt hl c
  have hZ := bitLt z hz
  have hi5 : inp < 5 := Nat.mod_lt _ (by decide)
  have hl4 : layer < 4 := Nat.div_lt_of_lt_mul (by omega)
  have ha : avail < 32 := by simp only [avail]; split <;> assumption
  have E1 : isAvailOne = one (ifK (Nat.ble 10 c || (st0 && one (low (low hc')))) hc' w) := by
    simp only [isAvailOne]
    rw [mPop1 _ ha]
    simp only [avail]
    rw [mPop3 _ hh, ifK_eq]
  have E2 : isSingleC = one hc' := mSome _ hh
  have E3 : hasBit w z = !noB w (2 ^ z) := mHas w hw z hz
  have E4 : sameLayerSingle = !(Nat.beq (subM (nth [l0, l1, l2, l3] (Nat.div c 5)) (Nat.shiftLeft 1 (Nat.mod c 5))) 0) := by
    have : lsM = nth [l0, l1, l2, l3] layer := lay4 l0 l1 l2 l3 layer hl4
    have ll : nth [l0, l1, l2, l3] layer < 32 := by
      rw [nth_eq]; exact getD_lt (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) _
    simp only [sameLayerSingle]
    rw [this, mSub _ ll _ (shl _ hi5).2, (shl _ hi5).1]
  have E5 : missK = !(subE km hc') := by simp only [missK]; rw [mSubE _ hkm _ hh]
  have E6 : distinct = (ifK (Nat.ble 10 c) xy (!(one hc')) || (one (low km) && noB km (Nat.shiftLeft 1 (Nat.mod c 5)))) := by
    have b9 : Nat.ble c 9 = !(Nat.ble 10 c) := by
      rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', ← Bool.not_eq_true, Nat.ble_eq]; omega
    simp only [distinct]
    rw [E2, b9, mPop2 _ hkm, mHas _ hkm _ hi5, (shl _ hi5).1, (bitLt _ hi5).1]
    cases Nat.ble 10 c <;> cases one hc' <;> cases xy <;> simp [ifK]
  have E7 : missB = (!(subE bm hc') || (xy && one (low hc'))) := by simp only [missB]; rw [mSubE _ hbm _ hh, mPop2 _ hh]
  have mv : moving < 5 ∧ 2 ^ moving = ifK (Nat.beq (Nat.div c 5) 0 || Nat.beq (Nat.div c 5) 3) 4 1 := by
    simp only [moving, layer]; cases (Nat.beq (Nat.div c 5) 0 || Nat.beq (Nat.div c 5) 3) <;> exact ⟨by decide, rfl⟩
  have E8 : Nat.beq z moving = Nat.beq (2 ^ z) (2 ^ moving) := beqPow z hz _ mv.1
  have E9 : hasBit w moving = !noB w (2 ^ moving) := mHas w hw _ mv.1
  have E10 : singleIsMoving = Nat.beq hc' (2 ^ moving) := mSing _ hh _ mv.1
  have E11 : hasBit target z = !noB (nth hi (ifK (Nat.ble c 9) (Nat.add c 10) (Nat.sub c 10))) (2 ^ z) := by
    simp only [target]; rw [mHas _ (getD_lt hl _) z hz, nth_eq, ifK_eq]
  have R : rowES hi st0 (2 ^ z) km bm xy l0 l1 l2 l3 c w u tl =
     (fun tl => ⟨u, 0, ifK isAvailOne 66 (ifK (noB w (2 ^ z)) 64 65)⟩ ::
    ifK isAvailOne (ifK isSingleC (⟨u, 1, 64⟩ :: ⟨1, u, 64⟩ :: tl) (⟨u, 1, 65⟩ :: ⟨1, u, 63⟩ :: tl)) tl)
    ((fun tl => ifK (sameLayerSingle || (missK && distinct)) (⟨1, u, 65⟩ :: tl)
      (ifK (missK || missB) (⟨1, u, 64⟩ :: tl) tl))
    (ifK (!hasBit target z) (ifK (Nat.beq z moving) (⟨0, u, 63⟩ :: tl)
        (ifK (hasBit w moving || singleIsMoving) (⟨0, u, 64⟩ :: tl) tl)) tl)) := by
    rw [E1, E2, E4, E5, E6, E7, E8, E9, E10, E11, mv.2]
    unfold rowES
    simp only [fN_eq, fB_eq, rand, ror, notK_eq, Bool.not_not, nth_eq, Bool.or_assoc]
    rfl
  rw [R]
  simp only [e4, e3, e2, e1, minV, E3]
  cases isAvailOne <;> cases isSingleC <;> cases noB w (2 ^ z) <;> cases (sameLayerSingle || (missK && distinct)) <;>
    cases (missK || missB) <;> cases hasBit target z <;> cases Nat.beq z moving <;> cases (hasBit w moving || singleIsMoving) <;>
    simp [ifK, OFF, ZERO, BETA]
end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

def rowOK (raw : List (Nat × Nat)) (N : Nat) : Prop := ∀ r ∈ raw, r.1 < N ∧ r.2 < 32

theorem goS (hi : List Nat) (hl : lt32 hi) (stage : Nat) (z km bm : Nat) (hz : z < 5) (hkm : km < 32) (hbm : bm < 32)
    (xy : Bool) (l0 l1 l2 l3 : Nat) (h0 : l0 < 32) (h1 : l1 < 32) (h2 : l2 < 32) (h3 : l3 < 32) :
    ∀ (raw : List (Nat × Nat)) (n : Nat) (vr : List Nat) (er : List Edge), rowOK raw 20 →
    buildSingleAxis.go hi stage z xy l0 l1 l2 l3 km bm (maskPop km) raw n vr er =
      (vr.reverse ++ varsK (avS hi (Nat.beq stage 0)) (2 ^ z) raw n,
       er.reverse ++ edgesK (avS hi (Nat.beq stage 0)) (rowES hi (Nat.beq stage 0) (2 ^ z) km bm xy l0 l1 l2 l3) (2 ^ z) raw n)
  | [], n, vr, er, _ => by
    show (_, _) = (_ ++ [], _ ++ [])
    rw [List.append_nil, List.append_nil]
  | (c, w) :: raw, n, vr, er, hr => by
    have hcw := hr (c, w) (List.mem_cons_self ..)
    have hr' : rowOK raw 20 := fun r h => hr r (List.mem_cons_of_mem _ h)
    have hh := getD_lt hl c
    have av : (if (Nat.ble 10 c || (Nat.beq stage 0 && Nat.beq (maskPop (getAtD hi c 0)) 3)) = true then getAtD hi c 0 else w) = avS hi (Nat.beq stage 0) c w := by
      unfold avS
      rw [fN_eq, nth_eq, mPop3 _ hh]
      simp only [rand, ror, ifK_eq]
    have ha : avS hi (Nat.beq stage 0) c w < 32 := by rw [← av]; split <;> first | exact hh | exact hcw.2
    rw [buildSingleAxis.go.eq_def]
    dsimp only
    rw [av, mHas _ ha z hz, Bool.not_not, edges_cons]
    show _ = (_ ++ ifK (noB (avS hi (Nat.beq stage 0) c w) (2 ^ z)) (0 :: varsK (avS hi (Nat.beq stage 0)) (2 ^ z) raw n) (n :: varsK (avS hi (Nat.beq stage 0)) (2 ^ z) raw (Nat.succ n)), _)
    cases noB (avS hi (Nat.beq stage 0) c w) (2 ^ z) with
    | true =>
      simp only [ite_true]
      rw [goS hi hl stage z km bm hz hkm hbm xy l0 l1 l2 l3 h0 h1 h2 h3 raw _ _ _ hr']
      simp only [List.reverse_cons, List.append_assoc]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [goS hi hl stage z km bm hz hkm hbm xy l0 l1 l2 l3 h0 h1 h2 h3 raw _ _ _ hr']
      refine Prod.ext ?_ ?_
      · simp only [List.reverse_cons, List.append_assoc]; rfl
      · dsimp only
        have := rowS hi hl (Nat.beq stage 0) z km bm hz hkm hbm xy l0 l1 l2 l3 h0 h1 h2 h3 c w n hcw.1 hcw.2
          (edgesK (avS hi (Nat.beq stage 0)) (rowES hi (Nat.beq stage 0) (2 ^ z) km bm xy l0 l1 l2 l3) (2 ^ z) raw (Nat.succ n)) er
        dsimp only at this
        rw [av] at this
        exact this

theorem list20 : ∀ xs : List Nat, xs.length = 20 → ∃ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9,
    xs = [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem axisS_eq (lo hi : List Nat) (hll : lt32 lo) (hl : lt32 hi) (hn : hi.length = 20) (sp stage : Nat) (raw : List (Nat × Nat))
    (hr : rowOK raw 20) (z : Nat) (hz : z < 5) :
    buildSingleAxis lo hi sp stage raw z =
      (varsK (avS hi (Nat.beq stage 0)) (2 ^ z) raw 2, axisS lo hi sp (Nat.beq stage 0) raw z (2 ^ z)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, e⟩ := list20 hi hn
  have S := scan_eq lo z hz (getD_lt hll) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi e hl
  have p0 := pure_lt (2 ^ z) h0 h1 h2 h3 h4
  have p1 := pure_lt (2 ^ z) h5 h6 h7 h8 h9
  have p2 := pure_lt (2 ^ z) g0 g1 g2 g3 g4
  have p3 := pure_lt (2 ^ z) g5 g6 g7 g8 g9
  have t0 : takeK hi 5 = [h0, h1, h2, h3, h4] := by rw [e]; rfl
  have t1 : takeK (skipK 5 hi) 5 = [h5, h6, h7, h8, h9] := by rw [e]; rfl
  have t2 : takeK (skipK 10 hi) 5 = [g0, g1, g2, g3, g4] := by rw [e]; rfl
  have t3 : skipK 15 hi = [g5, g6, g7, g8, g9] := by rw [e]; rfl
  clear e
  unfold buildSingleAxis axisS
  rw [S, t0, t1, t2, t3]
  clear S
  dsimp only
  simp only [fN_eq, fB_eq, nth_eq, notK_eq]
  generalize pureK (2 ^ z) [h0, h1, h2, h3, h4] = l0 at *
  generalize pureK (2 ^ z) [h5, h6, h7, h8, h9] = l1 at *
  generalize pureK (2 ^ z) [g0, g1, g2, g3, g4] = l2 at *
  generalize pureK (2 ^ z) [g5, g6, g7, g8, g9] = l3 at *
  have pk := lor_lt (lor_lt (lor_lt p0 p1) p2) p3
  have hZ := (bitLt z hz).2
  have ht : lt32 (takeK hi 10) := by
    have : ∀ (n : Nat) (xs : List Nat), lt32 xs → lt32 (takeK xs n) := by
      intro n
      induction n with
      | zero => intro xs _ y hy; cases xs <;> cases hy
      | succ n ih =>
        intro xs h y hy
        cases xs with
        | nil => cases hy
        | cons x xs =>
          rcases List.mem_cons.mp hy with rfl | hy
          · exact h _ (List.mem_cons_self ..)
          · exact ih xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) y hy
    exact this 10 hi hl
  have K : (if Nat.beq sp 0 = true then Nat.lor (Nat.lor (Nat.lor l0 l1) l2) l3 else
      scanSplitK hi sp z hi 0 (Nat.lor (Nat.lor (Nat.lor l0 l1) l2) l3)) =
      Nat.lor (splitK (2 ^ z) (takeK hi 10) sp) (Nat.lor l0 (Nat.lor l1 (Nat.lor l2 l3))) := by
    rw [← lorA l1, ← lorA l0, ← lorA l0, lorC (splitK _ _ _)]
    cases hs : Nat.beq sp 0 with
    | true =>
      have := Nat.eq_of_beq_eq_true hs
      subst this
      rw [splitK_zero, lor0]; rfl
    | false =>
      have := scanSplit_eq hi sp z hz hi 0 _ 10 rfl hl pk
      rw [Nat.pow_zero, Nat.div_one] at this
      simpa using this
  rw [K]
  have hK : Nat.lor (splitK (2 ^ z) (takeK hi 10) sp) (Nat.lor l0 (Nat.lor l1 (Nat.lor l2 l3))) < 32 :=
    lor_lt (splitK_lt _ hZ _ _ ht) (lor_lt p0 (lor_lt p1 (lor_lt p2 p3)))
  generalize Nat.lor (splitK (2 ^ z) (takeK hi 10) sp) (Nat.lor l0 (Nat.lor l1 (Nat.lor l2 l3))) = km at *
  have v0 := ik_lt (Nat.beq l0 0) _ (getD_lt hll z)
  have v1 := ik_lt (Nat.beq l1 0) _ (getD_lt hll (Nat.add 5 z))
  have v2 := ik_lt (Nat.beq l2 0) _ (getD_lt hll (Nat.add 10 z))
  have v3 := ik_lt (Nat.beq l3 0) _ (getD_lt hll (Nat.add 15 z))
  generalize ifK (Nat.beq l0 0) 0 _ = u0 at *
  generalize ifK (Nat.beq l1 0) 0 _ = u1 at *
  generalize ifK (Nat.beq l2 0) 0 _ = u2 at *
  generalize ifK (Nat.beq l3 0) 0 _ = u3 at *
  have B : maskOr (maskOr (bitOf z) km) (Nat.lor (Nat.lor (Nat.lor u0 u1) u2) u3) =
      Nat.lor (2 ^ z) (Nat.lor km (Nat.lor u0 (Nat.lor u1 (Nat.lor u2 u3)))) := by
    rw [(bitLt z hz).1, mOr _ hZ _ hK, mOr _ (lor_lt hZ hK) _ (lor_lt (lor_lt (lor_lt v0 v1) v2) v3)]
    simp only [lorA]
  rw [B]
  exact goS hi hl stage z km _ hz hK (lor_lt hZ (lor_lt hK (lor_lt v0 (lor_lt v1 (lor_lt v2 v3))))) _ l0 l1 l2 l3 p0 p1 p2 p3 raw 2 [] _ hr
end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

theorem len10 {α : Type} : ∀ xs : List α, xs.length = 10 → ∃ a b c d e f g h i j, xs = [a, b, c, d, e, f, g, h, i, j]
  | [_, _, _, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

def tailRows (stage : Nat) : List (Nat × Nat) :=
  if Nat.beq stage 2 = true then [(10, 0), (11, 0), (13, 0), (14, 0), (16, 0), (17, 0), (18, 0), (19, 0)] else []

theorem raw_eq (words : List (List Nat)) (stage : Nat) (isMid : Bool) (hn : words.length = 10) :
    appK (rawK (ifK isMid (List.rec (motive := fun _ => List (List Nat)) [] (fun a t _ => a :: List.rec (motive := fun _ => List (List Nat)) [] (fun a t _ => a :: List.rec (motive := fun _ => List (List Nat)) [] (fun a t _ => a :: List.rec (motive := fun _ => List (List Nat)) [] (fun a t _ => a :: List.rec (motive := fun _ => List (List Nat)) [] (fun a _ _ => [a]) t) t) t) t) words) words) 0)
      (ifK (Nat.beq stage 2) [(10, 0), (11, 0), (13, 0), (14, 0), (16, 0), (17, 0), (18, 0), (19, 0)] []) = singleRawRows words stage isMid := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, rfl⟩ := len10 words hn
  have R : ∀ (x : List Nat) (t : List (List Nat)) (n : Nat), rawK (x :: t) n = x.map (fun w => (n, w)) ++ rawK t (Nat.succ n) := by
    intro x t n
    show appK (mapK _ x) _ = _
    rw [appK_eq, mapK_eq]; rfl
  have R0 : ∀ n, rawK [] n = [] := fun _ => rfl
  rw [appK_eq]
  unfold singleRawRows
  cases isMid <;> cases Nat.beq stage 2 <;>
    simp [ifK, R, R0, List.range, List.range.loop, getAtD, getAt]

theorem raw_ok (words : List (List Nat)) (stage : Nat) (isMid : Bool) (hw : ∀ ws ∈ words, lt32 ws) :
    rowOK (singleRawRows words stage isMid) 20 := by
  have G : ∀ cs : List Nat, (∀ c ∈ cs, c < 20) → rowOK (cs.foldr (fun c acc => (getAtD words c []).map (fun w => (c, w)) ++ acc) []) 20 := by
    have D : ∀ (ws : List (List Nat)), (∀ x ∈ ws, lt32 x) → ∀ c, lt32 (getAtD ws c []) := by
      intro ws
      induction ws with
      | nil => intro _ c x hx; cases hx
      | cons y ys ih =>
        intro h c
        cases c with
        | zero => exact h y (List.mem_cons_self ..)
        | succ c => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) c
    intro cs
    induction cs with
    | nil => intro _ r hr; cases hr
    | cons c cs ih =>
      intro hc r hr
      rcases List.mem_append.mp hr with h | h
      · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp h
        exact ⟨hc c (List.mem_cons_self ..), D words hw c w hw'⟩
      · exact ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) r h
  have G' := G (List.range (if isMid = true then 5 else 10)) (fun c hc => by
    have := List.mem_range.mp hc; cases isMid <;> simp at this <;> omega)
  unfold singleRawRows
  dsimp only
  split
  · intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact G' r h
    · exact (by decide : ∀ r ∈ [(10, 0), (11, 0), (13, 0), (14, 0), (16, 0), (17, 0), (18, 0), (19, 0)], r.1 < 20 ∧ r.2 < 32) r h
  · exact G'

theorem singleK_sound {tab : List Nat} {sp : Nat} {words : List (List Nat)} {stage : Nat} {isMid : Bool} {tr : List Step}
    (h : singleK tab sp words stage isMid tr = true) : checkSingleCase tab sp words stage isMid tr = true := by
  unfold singleK at h
  simp only [rand, Bool.and_eq_true, lenK_eq, allK_eq, List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  have n1 := Nat.eq_of_beq_eq_true h1
  have n2 := Nat.eq_of_beq_eq_true h2
  have t32 : lt32 tab := fun x hx => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (h3 x hx))
  have w32 : ∀ ws ∈ words, lt32 ws := fun ws hs x hx => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (h4 ws hs x hx))
  have S : ∃ lo hi, computeSupport20 tab words (Nat.beq stage 0) = (lo, hi) ∧ lo.length = 20 ∧ hi.length = 20 ∧ lt32 lo ∧ lt32 hi ∧
      ∀ k, supportK tab words (Nat.beq stage 0) k = k lo hi := by
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, rfl⟩ := len10 tab n1
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, rfl⟩ := len10 words n2
    apply supportK_eq <;> first | (apply t32; simp) | (apply w32; simp)
  obtain ⟨lo, hi, e, _, nh, ll, lh, s⟩ := S
  unfold buildSK at h
  rw [fB_eq, s, raw_eq words stage isMid n2] at h
  dsimp only at h
  unfold checkSingleCase buildSingle
  rw [e]
  dsimp only
  cases supportBad lo hi with
  | true => rfl
  | false =>
    have A := axisS_eq lo hi ll lh nh sp stage _ (raw_ok words stage isMid w32)
    simp only [Bool.false_eq_true, ite_false]
    rw [A 0 (by decide), A 1 (by decide), A 2 (by decide), A 3 (by decide), A 4 (by decide)]
    dsimp only
    have Z := specK_eq (avS hi (Nat.beq stage 0)) (singleRawRows words stage isMid) 2 2 2 2 2
    rw [← Z] at h
    exact traceK_sound _ _ _ h
end P20.Fast202
