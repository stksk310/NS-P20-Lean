module

public import P20.Fast.Trace

@[expose] public section

/-!
# `traceK` is sound

`traceK_sound : traceK cfg tr es = true → checkTrace cfg es tr = true`.
-/
noncomputable section

namespace P20.Fast202
open P20.Chk202 P20.Builder202

theorem rand (a b : Bool) : (Bool.rec (motive := fun _ => Bool) false b a : Bool) = (a && b) := by cases a <;> rfl
theorem ror (a b : Bool) : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = (a || b) := by cases a <;> rfl

theorem getK_eq {α : Type} : ∀ (xs : List α) (n : Nat), getK xs n = getAt xs n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => getK_eq xs n
theorem appK_eq {α : Type} : ∀ (xs ys : List α), appK xs ys = xs ++ ys
  | [], _ => rfl
  | x :: xs, ys => congrArg (x :: ·) (appK_eq xs ys)
theorem mapK_eq {α β : Type} (f : α → β) : ∀ xs, mapK f xs = xs.map f
  | [] => rfl
  | x :: xs => congrArg (f x :: ·) (mapK_eq f xs)
theorem allK_eq {α : Type} (f : α → Bool) : ∀ xs, allK f xs = xs.all f
  | [] => rfl
  | x :: xs => by
    show (Bool.rec (motive := fun _ => Bool) false (allK f xs) (f x) : Bool) = _
    rw [rand, allK_eq f xs, List.all_cons]
theorem anyK_eq {α : Type} (f : α → Bool) : ∀ xs, anyK f xs = xs.any f
  | [] => rfl
  | x :: xs => by
    show (Bool.rec (motive := fun _ => Bool) (anyK f xs) true (f x) : Bool) = _
    rw [ror, anyK_eq f xs, List.any_cons]
theorem lenK_eq {α : Type} : ∀ xs : List α, lenK xs = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (lenK_eq xs)

theorem maxK_eq (a b : Nat) : maxK a b = max a b := by
  unfold maxK
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun e => by rw [Nat.ble_eq.mpr e] at h; cases h
    show a = _; omega
  · have := Nat.le_of_ble_eq_true h
    show b = _; omega

theorem walkC_eq (es : List Edge) (k : Nat → Nat → Nat → Bool) : ∀ (path : List Nat) (cur acc cnt : Nat),
    walkC es path cur acc cnt k = (match walkPath es cur acc cnt path with
      | some (a, b, c) => k a b c | none => false)
  | [], _, _, _ => rfl
  | ei :: rest, cur, acc, cnt => by
    show (Option.rec (motive := fun _ => Bool) false (fun e => Bool.rec (motive := fun _ => Bool) false
      (walkC es rest e.v (Nat.add acc e.w) (Nat.succ cnt) k) (Nat.beq e.u cur)) (getK es ei) : Bool) = _
    rw [getK_eq]; unfold walkPath
    cases getAt es ei with
    | none => rfl
    | some e =>
      show (Bool.rec (motive := fun _ => Bool) false
        (walkC es rest e.v (Nat.add acc e.w) (Nat.succ cnt) k) (Nat.beq e.u cur) : Bool) = _
      rw [rand, walkC_eq es k rest]
      cases h : Nat.beq e.u cur <;> simp only [h, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_true, ite_false] <;> rfl

def hd0 (us : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun u _ _ => u) us
def tl0 (us : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun _ t _ => t) us
def at0 (neg : List Nat) (i : Nat) : Nat := Option.rec (motive := fun _ => Nat) 0 (fun v => v) (getK neg i)

theorem getAt_replicate : ∀ (m i : Nat), i < m → getAt (List.replicate m ZERO) i = some 0
  | m + 1, 0, _ => rfl
  | m + 1, i + 1, h => getAt_replicate m i (by omega)
theorem at0_pad : ∀ (neg : List Nat) (m i : Nat), i < neg.length + m →
    getAt (neg ++ List.replicate m ZERO) i = some (at0 neg i)
  | [], m, i, h => by rw [List.nil_append, getAt_replicate m i (by simpa using h)]; rfl
  | _ :: _, _, 0, _ => rfl
  | _ :: neg, m, i + 1, h => at0_pad neg m i (by simp only [List.length_cons] at h; omega)

theorem sumC_eq (es : List Edge) (neg : List Nat) (mn : Nat) (k : Nat → Nat → Bool) :
    ∀ (perm us : List Nat) (m : Nat) (paths : List (List Nat)) (acc cnt : Nat),
      us.length + m = perm.length → (∀ p ∈ perm, p < neg.length + mn) →
      sumC es neg k perm us paths acc cnt =
        (match sumPaths es (neg ++ List.replicate mn ZERO) (us ++ List.replicate m ZERO) perm paths acc cnt with
          | some (a, c) => k a c | none => false)
  | [], us, m, paths, acc, cnt, hl, _ => by
    have h1 : us = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at hl; omega)
    subst h1
    have h2 : m = 0 := by simpa using hl
    subst h2
    cases paths <;> rfl
  | pi :: ps, us, m, [], acc, cnt, hl, hp => by
    have : ∃ u l, us ++ List.replicate m ZERO = u :: l := by
      cases us with
      | cons u l => exact ⟨u, _, rfl⟩
      | nil => cases m with
        | zero => simp at hl
        | succ m => exact ⟨ZERO, List.replicate m ZERO, rfl⟩
    obtain ⟨u, l, e⟩ := this
    rw [e]; rfl
  | pi :: ps, us, m, path :: paths, acc, cnt, hl, hp => by
    have : ∃ m', us ++ List.replicate m ZERO = hd0 us :: (tl0 us ++ List.replicate m' ZERO) ∧
        (tl0 us).length + m' = ps.length := by
      cases us with
      | cons u l => exact ⟨m, rfl, by simp only [List.length_cons] at hl; show l.length + m = ps.length; omega⟩
      | nil => cases m with
        | zero => simp at hl
        | succ m => exact ⟨m, rfl, by simp only [List.length_cons, List.length_nil] at hl; show 0 + m = ps.length; omega⟩
    obtain ⟨m', e, hl'⟩ := this
    rw [e]
    show walkC es path (hd0 us) acc cnt (fun cur acc' cnt' => Bool.rec (motive := fun _ => Bool) false
      (sumC es neg k ps (tl0 us) paths acc' cnt') (Nat.beq cur (at0 neg pi))) = _
    rw [walkC_eq]
    unfold sumPaths
    rw [at0_pad neg mn pi (hp pi (by simp))]
    show (match walkPath es (hd0 us) acc cnt path with | some (a, b, c) => _ | none => false) = _
    cases walkPath es (hd0 us) acc cnt path with
    | none => rfl
    | some q =>
      obtain ⟨a, b, c⟩ := q
      show (Bool.rec (motive := fun _ => Bool) false (sumC es neg k ps (tl0 us) paths b c) (Nat.beq a (at0 neg pi)) : Bool) = _
      rw [rand, sumC_eq es neg mn k ps (tl0 us) m' paths b c hl' (fun p h => hp p (by simp [h]))]
      cases h : Nat.beq a (at0 neg pi) <;> simp only [h, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_true, ite_false]

theorem permK_sound {n : Nat} {perm : List Nat} (h : permK n perm = true) :
    isPerm n perm = true ∧ perm.length = n ∧ ∀ p ∈ perm, p < n := by
  match perm, h with
  | [], h => have := Nat.eq_of_beq_eq_true h; subst this; exact ⟨rfl, rfl, by simp⟩
  | [a], h =>
    change (Bool.rec (motive := fun _ => Bool) false _ _ : Bool) = true at h
    rw [rand, Bool.and_eq_true] at h
    have h1 := Nat.eq_of_beq_eq_true h.1; have h2 := Nat.eq_of_beq_eq_true h.2; subst h1 h2
    exact ⟨rfl, rfl, by simp⟩
  | [a, b], h =>
    change (Bool.rec (motive := fun _ => Bool) false _ _ : Bool) = true at h
    simp only [rand, ror, Bool.and_eq_true, Bool.or_eq_true] at h
    have h1 := Nat.eq_of_beq_eq_true h.1; subst h1
    rcases h.2 with ⟨x, y⟩ | ⟨x, y⟩ <;>
      (have x := Nat.eq_of_beq_eq_true x; have y := Nat.eq_of_beq_eq_true y; subst x y; exact ⟨rfl, rfl, by simp⟩)
  | a :: b :: c :: t, h =>
    change (Bool.rec (motive := fun _ => Bool) false (allK _ _) (isPerm n (a :: b :: c :: t)) : Bool) = true at h
    rw [rand, allK_eq, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨h.1, ?_, fun p hp => Nat.le_of_ble_eq_true (h.2 p hp)⟩
    have h1 := h.1
    match t, h1 with
    | [], h1 => simp only [isPerm, Bool.and_eq_true] at h1; have := Nat.eq_of_beq_eq_true h1.1; subst this; rfl
    | d :: t, h1 =>
      simp only [isPerm, Bool.and_eq_true] at h1; exact Nat.eq_of_beq_eq_true h1.1

theorem step2 {o : Option (Nat × Nat × Nat)} {v : Nat} {f : Nat → Nat → Option (Nat × Nat)} {g : Nat → Nat → Bool}
    (h : (match (match o with
        | some (cur, a, c) => if Nat.beq cur v then f a c else none
        | none => none) with | some (x, y) => g x y | none => false) = true) :
    ∃ a c, o = some (v, a, c) ∧ (match f a c with | some (x, y) => g x y | none => false) = true := by
  rcases o with _ | ⟨cur, a, c⟩
  · cases h
  · by_cases e : Nat.beq cur v = true
    · have := Nat.eq_of_beq_eq_true e; subst this
      simp only [e, ite_true] at h
      exact ⟨a, c, rfl, h⟩
    · simp only [e] at h; cases h

theorem gen_imp {es : List Edge} {cP cN : Nat} {pos neg : List Nat} {dOff : Nat} {wit : SumWit}
    (h : checkSumGeGen es cP cN pos neg dOff wit = true) : checkSumGe es cP cN pos neg dOff wit = true := by
  have two : ∀ (u0 u1 v0 v1 : Nat) (p0 p1 : List Nat),
      (match (match walkPath es u0 (Nat.add OFF cP) 0 p0 with
        | some (cur, a, c) => if Nat.beq cur v0 then
            (match walkPath es u1 a c p1 with
              | some (cur, a, c) => if Nat.beq cur v1 then some (a, c) else none
              | none => none) else none
        | none => none) with
        | some (acc, cnt) => Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul OFF cnt)) acc
        | none => false) = true → walk2 es cP cN dOff u0 v0 u1 v1 p0 p1 = true := by
    intro u0 u1 v0 v1 p0 p1 h
    obtain ⟨a, c, e, h⟩ := step2 (f := fun a c => (match walkPath es u1 a c p1 with
              | some (cur, a, c) => if Nat.beq cur v1 then some (a, c) else none
              | none => none)) (g := fun x y => Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul OFF y)) x) h
    obtain ⟨a', c', e', h⟩ := step2 (f := fun a c => some (a, c))
      (g := fun x y => Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul OFF y)) x) h
    simp only [walk2, e, e', Nat.beq_refl, ite_true, Bool.true_and]
    exact h
  have three : ∀ (u0 u1 u2 v0 v1 v2 : Nat) (p0 p1 p2 : List Nat),
      (match (match walkPath es u0 (Nat.add OFF cP) 0 p0 with
        | some (cur, a, c) => if Nat.beq cur v0 then
            (match walkPath es u1 a c p1 with
              | some (cur, a, c) => if Nat.beq cur v1 then
                (match walkPath es u2 a c p2 with
                  | some (cur, a, c) => if Nat.beq cur v2 then some (a, c) else none
                  | none => none) else none
              | none => none) else none
        | none => none) with
        | some (acc, cnt) => Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul OFF cnt)) acc
        | none => false) = true → walk3 es cP cN dOff u0 v0 u1 v1 u2 v2 p0 p1 p2 = true := by
    intro u0 u1 u2 v0 v1 v2 p0 p1 p2 h
    obtain ⟨a, c, e, h⟩ := step2 (f := fun a c => (match walkPath es u1 a c p1 with
              | some (cur, a, c) => if Nat.beq cur v1 then
                (match walkPath es u2 a c p2 with
                  | some (cur, a, c) => if Nat.beq cur v2 then some (a, c) else none
                  | none => none) else none
              | none => none)) (g := fun x y => Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul OFF y)) x) h
    obtain ⟨a', c', e', h⟩ := step2 (f := fun a c => (match walkPath es u2 a c p2 with
                  | some (cur, a, c) => if Nat.beq cur v2 then some (a, c) else none
                  | none => none)) (g := fun x y => Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul OFF y)) x) h
    obtain ⟨a'', c'', e'', h⟩ := step2 (f := fun a c => some (a, c))
      (g := fun x y => Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul OFF y)) x) h
    simp only [walk3, e, e', e'', Nat.beq_refl, ite_true, Bool.true_and]
    exact h
  have perm3 : ∀ {p : List Nat}, isPerm 3 p = true → p = [0,1,2] ∨ p = [0,2,1] ∨ p = [1,0,2] ∨ p = [1,2,0] ∨ p = [2,0,1] ∨ p = [2,1,0] := by
    intro p hp
    match p, hp with
    | [], hp => cases hp
    | [a], hp => simp [isPerm] at hp
    | [a, b], hp => simp [isPerm] at hp
    | [a, b, c], hp =>
      simp only [isPerm, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hp
      simp only [List.cons.injEq, and_true]
      omega
    | a :: b :: c :: d :: t, hp => simp [isPerm] at hp
  obtain ⟨perm, paths⟩ := wit
  unfold checkSumGe
  split
  case h_7 => exact h
  case h_1 e1 e2 => simp only at e1 e2; subst e1 e2; exact two _ _ _ _ _ _ h
  case h_2 e1 e2 => simp only at e1 e2; subst e1 e2; exact two _ _ _ _ _ _ h
  case h_3 e1 e2 => simp only at e1 e2; subst e1 e2; exact two _ _ _ _ _ _ h
  case h_4 e1 e2 => simp only at e1 e2; subst e1 e2; exact two _ _ _ _ _ _ h
  all_goals
    rename_i e2
    simp only at e2; subst e2
    have hp : isPerm 3 perm = true := by
      unfold checkSumGeGen at h
      cases hh : isPerm 3 perm with
      | true => rfl
      | false => simp [hh] at h
    rcases perm3 hp with e | e | e | e | e | e <;> (subst e; exact three _ _ _ _ _ _ _ _ _ h)

theorem sumGeK_sound {es : List Edge} {n cP cN : Nat} {pos neg : List Nat} {dOff : Nat} {wit : SumWit}
    (hn : n = max pos.length neg.length) (h : sumGeK es n cP cN pos neg dOff wit = true) :
    checkSumGe es cP cN pos neg dOff wit = true := by
  unfold sumGeK at h
  rw [rand, Bool.and_eq_true] at h
  obtain ⟨hp, hl, hb⟩ := permK_sound h.1
  have h2 := h.2
  rw [sumC_eq es neg (n - neg.length) _ wit.perm pos (n - pos.length) wit.paths _ _ (by omega)
    (fun p hm => by have := hb p hm; omega)] at h2
  apply gen_imp
  unfold checkSumGeGen
  have en : (if Nat.ble pos.length neg.length then neg.length else pos.length) = n := by
    have := maxK_eq pos.length neg.length
    unfold maxK at this
    cases hh : Nat.ble pos.length neg.length <;> rw [hh] at this <;> simp <;> simp at this <;> omega
  simp only [en, padZero, hp, ite_true]
  exact h2
end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

/-- the rows with indices `rs` are `ps` -/
inductive Rows (cfg : CaseCfg) : List Nat → List RowSpec → Prop
  | nil : Rows cfg [] []
  | cons {r p rs ps} : getAt cfg.rows r = some p → Rows cfg rs ps → Rows cfg (r :: rs) (p :: ps)

theorem rowsC_sound (cfg : CaseCfg) : ∀ (rs : List Nat) (k : List RowSpec → Bool),
    rowsC cfg.rows rs k = true → ∃ ps, Rows cfg rs ps ∧ k ps = true
  | [], k, h => ⟨[], .nil, h⟩
  | r :: rs, k, h => by
    change (Option.rec (motive := fun _ => Bool) false
      (fun row => rowsC cfg.rows rs (fun l => k (row :: l))) (getK cfg.rows r) : Bool) = true at h
    rw [getK_eq] at h
    cases e : getAt cfg.rows r with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      obtain ⟨ps, h1, h2⟩ := rowsC_sound cfg rs _ h
      exact ⟨p :: ps, .cons e h1, h2⟩

/-- every row has a layer -/
def Lay (cfg : CaseCfg) (ps : List RowSpec) : Prop := ∀ p ∈ ps, ∃ L, getAt cfg.layers p.layer = some L

theorem pfC_sound (cfg : CaseCfg) : ∀ (rs : List Nat) (ps : List RowSpec), Rows cfg rs ps →
    ∀ (a b c n : Nat) (k : Nat → Nat → Nat → Nat → Bool), pfC cfg.layers ps a b c n k = true →
      Lay cfg ps ∧ ∃ A B C, sumPF cfg rs = some (A, B, C, ps.length) ∧ k (a + A) (b + B) (c + C) (n + ps.length) = true := by
  intro rs ps hr
  induction hr with
  | nil => intro a b c n k h; exact ⟨by simp [Lay], 0, 0, 0, rfl, h⟩
  | @cons r p rs ps e hr ih =>
    intro a b c n k h
    change (Option.rec (motive := fun _ => Bool) false
      (fun L => pfC cfg.layers ps (Nat.add a L.pf0) (Nat.add b L.pf1) (Nat.add c L.pf2) (Nat.succ n) k)
      (getK cfg.layers p.layer) : Bool) = true at h
    rw [getK_eq] at h
    cases el : getAt cfg.layers p.layer with
    | none => rw [el] at h; cases h
    | some L =>
      rw [el] at h
      obtain ⟨h1, A, B, C, h2, h3⟩ := ih _ _ _ _ _ h
      refine ⟨?_, L.pf0 + A, L.pf1 + B, L.pf2 + C, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨L, el⟩
        · exact h1 q hq
      · simp only [sumPF, e, el, h2, List.length_cons, Nat.add_eq]; rw [Nat.add_comm 1]
      · simp only [Nat.add_eq, Nat.succ_eq_add_one, List.length_cons] at h3 ⊢
        rw [show a + (L.pf0 + A) = a + L.pf0 + A by omega, show b + (L.pf1 + B) = b + L.pf1 + B by omega,
          show c + (L.pf2 + C) = c + L.pf2 + C by omega, show n + (ps.length + 1) = n + 1 + ps.length by omega]
        exact h3

theorem eqDiffK_eq (p0 p1 p2 kp n0 n1 n2 kn g0 g1 g2 : Nat) :
    eqDiffK p0 p1 p2 kp n0 n1 n2 kn g0 g1 g2 = eqDiffPF p0 p1 p2 kp n0 n1 n2 kn g0 g1 g2 := by
  unfold eqDiffK eqDiffPF; rw [rand, rand, Bool.and_assoc]; rfl
theorem eqSameK_eq (p0 p1 p2 kp n0 n1 n2 kn : Nat) :
    eqSameK p0 p1 p2 kp n0 n1 n2 kn = eqSamePF p0 p1 p2 kp n0 n1 n2 kn := by
  unfold eqSameK eqSamePF; rw [rand, rand, Bool.and_assoc]; rfl

theorem rowVars_eq (cfg : CaseCfg) (z : Nat) (v : RowSpec → Nat) (hv : ∀ r : RowSpec, r.vars.get z = v r)
    {rs : List Nat} {ps : List RowSpec} (hr : Rows cfg rs ps) : rowVars cfg rs z = mapK v ps := by
  rw [mapK_eq]
  induction hr with
  | nil => rfl
  | cons e _ ih => simp only [rowVars, List.map_cons, e, hv] at ih ⊢; rw [ih]

/-- offsets of an axis -/
def dOf (z : Nat) (L : LayerSpec) : Nat := if z = 0 then L.d0 else if z = 2 then L.d2 else 0
def oOf (z : Nat) : Nat := if z = 0 ∨ z = 2 then 64 else 0

theorem beq_dec (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · symm; apply decide_eq_false; intro e; subst e; rw [Nat.beq_refl] at h; cases h
  · symm; apply decide_eq_true; exact Nat.eq_of_beq_eq_true h

theorem inp_eq (z i : Nat) : (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq z i) : Nat) = if z = i then 1 else 0 := by
  rw [beq_dec]; by_cases h : z = i <;> simp [h]

theorem sumRow_eq (cfg : CaseCfg) (z : Nat) {rs : List Nat} {ps : List RowSpec} (hr : Rows cfg rs ps) (hl : Lay cfg ps) :
    sumRowConstPN cfg z rs = (oOf z * ps.length, inpN z ps + addK (fun r => layN cfg.layers r (dOf z)) ps) := by
  induction hr with
  | nil => rfl
  | @cons r p rs ps e _ ih =>
    obtain ⟨L, el⟩ := hl p (by simp)
    have h1 : rowConstPN cfg r z = (oOf z, (if z = p.inp then 1 else 0) + dOf z L) := by
      simp only [rowConstPN, e, el, beq_dec, oOf, dOf, OFF, Nat.add_eq]
      by_cases z0 : z = 0
      · simp [z0]
      · by_cases z2 : z = 2 <;> simp [z0, z2]
    have h2 : layN cfg.layers p (dOf z) = dOf z L := by unfold layN; rw [getK_eq, el]
    have ih := ih (fun q hq => hl q (by simp [hq]))
    simp only [sumRowConstPN, h1, ih]
    have h3 : inpN z (p :: ps) = (if z = p.inp then 1 else 0) + inpN z ps := by
      show Nat.add (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq z p.inp)) (inpN z ps) = _; rw [inp_eq]; rfl
    have h4 : addK (fun r => layN cfg.layers r (dOf z)) (p :: ps) = dOf z L + addK (fun r => layN cfg.layers r (dOf z)) ps := by
      show Nat.add (layN cfg.layers p (dOf z)) _ = _; rw [h2]; rfl
    rw [h3, h4]
    simp only [Nat.add_eq, List.length_cons, Prod.mk.injEq, Nat.mul_add, Nat.mul_one]
    omega

/-- `A` carries the adjustment `adj` -/
def AdjRel (cfg : CaseCfg) (adj : Option (Nat × Nat × Nat)) (A : AdjK) : Prop :=
  ∀ z, z < 5 → adjConstPN cfg adj z =
    ((if z = 0 then A.d0 else if z = 2 then A.d2 else 0) + b1 z A.h, (if z = 0 ∨ z = 2 then A.on else 0) + b1 z A.zF)

theorem b1_eq (a b : Nat) : b1 a b = if a = b then 1 else 0 := inp_eq a b

theorem adjRel_none (cfg : CaseCfg) : AdjRel cfg none A0 := by
  intro z hz
  have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem adjRel_some (cfg : CaseCfg) (h zF t : Nat) (L : LayerSpec) (e : getAt cfg.layers t = some L) :
    AdjRel cfg (some (h, zF, t)) ⟨h, zF, L.d0, L.d2, 64⟩ := by
  intro z hz
  simp only [adjConstPN, e, beq_dec, OFF, b1_eq, Nat.add_eq]
  by_cases z0 : z = 0
  · simp [z0]
  · by_cases z2 : z = 2 <;> simp [z0, z2]

theorem hasBit_eq (m z : Nat) (hz : z ≤ 4) : hasBit m z = Nat.beq (Nat.land (Nat.shiftRight m z) 1) 1 := by
  have h1 : Nat.land (Nat.shiftRight m z) 1 = m / 2 ^ z % 2 := by
    show (m >>> z) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [h1]
  have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [hasBit] <;> rfl

theorem validOutK_sound (cfg : CaseCfg) (neg : Nat) (pos : List Nat) (adj : Option (Nat × Nat × Nat))
    {ps ns : List RowSpec} (hp : Rows cfg pos ps) (hn : Rows cfg [neg] ns)
    (k : AdjK → Bool) (h : validOutK cfg ps ns adj k = true) :
    validOutside cfg neg pos adj = true ∧ Lay cfg ps ∧ Lay cfg ns ∧ ∃ A, AdjRel cfg adj A ∧ k A = true := by
  unfold validOutK at h
  obtain ⟨lp, a0, a1, a2, ea, h⟩ := pfC_sound cfg pos ps hp _ _ _ _ _ h
  obtain ⟨ln, b0, b1, b2, eb, h⟩ := pfC_sound cfg [neg] ns hn _ _ _ _ _ h
  simp only [Nat.zero_add] at h
  unfold validOutside
  rw [ea, eb]
  cases adj with
  | none =>
    dsimp only at h ⊢
    rw [rand, ror, anyK_eq, Bool.and_eq_true] at h
    refine ⟨?_, lp, ln, A0, adjRel_none cfg, h.2⟩
    have h1 := h.1
    simp only [eqDiffK_eq, rand] at h1
    rw [← h1]
    simp only [Bool.and_assoc, OFF]
  | some a =>
    obtain ⟨hh, zF, t⟩ := a
    dsimp only at h ⊢
    simp only [getK_eq] at h
    cases e : getAt cfg.layers t with
    | none => rw [e] at h; cases h
    | some L =>
      rw [e] at h
      simp only [rand, eqDiffK_eq, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      refine ⟨?_, lp, ln, _, adjRel_some cfg hh zF t L e, h6⟩
      have e3 : Nat.beq hh zF = false := by cases x : Nat.beq hh zF with
        | false => rfl
        | true => rw [x] at h3; cases h3
      have e5 : hasBit (getAtD cfg.hiMask (Nat.add (Nat.mul 5 t) hh) 31) zF = false := by
        rw [hasBit_eq _ _ (Nat.le_of_ble_eq_true h2)]
        unfold getAtD
        have cl : ∀ b : Bool, (Bool.rec (motive := fun _ => Bool) true false b : Bool) = true → b = false := by
          intro b; cases b <;> simp
        cases x : getAt cfg.hiMask (Nat.add (Nat.mul 5 t) hh) <;> rw [x] at h5 <;> exact cl _ h5
      dsimp only
      rw [h1, h2, h4, e3, e5]; rfl

end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

theorem addK_zero {α : Type} (f : α → Nat) (hf : ∀ a, f a = 0) : ∀ xs, addK f xs = 0
  | [] => rfl
  | x :: xs => by show Nat.add (f x) (addK f xs) = 0; rw [hf, addK_zero f hf xs]

theorem layN_zero (ls : List LayerSpec) (r : RowSpec) (z : Nat) (h0 : z ≠ 0) (h2 : z ≠ 2) : layN ls r (dOf z) = 0 := by
  unfold layN; cases getK ls r.layer with
  | none => rfl
  | some L => show dOf z L = 0; simp [dOf, h0, h2]

variable {cfg : CaseCfg} {pos neg : List Nat} {ps ns : List RowSpec} {adj : Option (Nat × Nat × Nat)} {A : AdjK}

theorem expr_eq (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (lp : Lay cfg ps) (ln : Lay cfg ns)
    (hA : AdjRel cfg adj A) (z : Nat) (hz : z < 5) : exprConstPN cfg pos neg adj z =
      ((oOf z * ps.length + (inpN z ns + addK (fun r => layN cfg.layers r (dOf z)) ns)) +
        ((if z = 0 then A.d0 else if z = 2 then A.d2 else 0) + b1 z A.h),
       ((inpN z ps + addK (fun r => layN cfg.layers r (dOf z)) ps) + oOf z * ns.length) +
        ((if z = 0 ∨ z = 2 then A.on else 0) + b1 z A.zF)) := by
  unfold exprConstPN
  rw [sumRow_eq cfg z hp lp, sumRow_eq cfg z hn ln, hA z hz]; rfl

/-- what one axis is checked against -/
def At {α : Type} (cfg : CaseCfg) (pos neg : List Nat) (adj : Option (Nat × Nat × Nat)) (es : Vec5 (List Edge)) (w : Vec5 α)
    (F : Nat → Nat → Nat → (RowSpec → Nat) → List Edge → α → Bool) (z : Nat) : Prop :=
  F z (exprConstPN cfg pos neg adj z).1 (exprConstPN cfg pos neg adj z).2 (fun r => r.vars.get z) (es.get z) (w.get z) = true

theorem off_eq (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (lp : Lay cfg ps) (ln : Lay cfg ns)
    (hA : AdjRel cfg adj A) (z : Nat) (hz : z = 0 ∨ z = 2) (f : LayerSpec → Nat) (hf : f = dOf z) (aP aN : Nat)
    (h1 : aP = (if z = 0 then A.d0 else if z = 2 then A.d2 else 0) + b1 z A.h) (h2 : aN = A.on + b1 z A.zF)
    (k : Nat → Nat → Bool) : axOff cfg.layers ps ns (lenK ps) (lenK ns) z f aP aN k =
      k (exprConstPN cfg pos neg adj z).1 (exprConstPN cfg pos neg adj z).2 := by
  have hz5 : z < 5 := by omega
  rw [expr_eq hp hn lp ln hA z hz5]
  unfold axOff cN0
  subst hf h1 h2
  rw [lenK_eq, lenK_eq]
  have : oOf z = 64 := by simp [oOf, hz]
  simp only [this, hz, ite_true]; rfl

theorem pl_eq (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (lp : Lay cfg ps) (ln : Lay cfg ns)
    (hA : AdjRel cfg adj A) (z : Nat) (hz : z = 1 ∨ z = 3 ∨ z = 4) (aP aN : Nat)
    (h1 : aP = b1 z A.h) (h2 : aN = b1 z A.zF)
    (k : Nat → Nat → Bool) : axPl ps ns z aP aN k =
      k (exprConstPN cfg pos neg adj z).1 (exprConstPN cfg pos neg adj z).2 := by
  have hz5 : z < 5 := by omega
  have n0 : z ≠ 0 := by omega
  have n2 : z ≠ 2 := by omega
  rw [expr_eq hp hn lp ln hA z hz5]
  unfold axPl
  subst h1 h2
  rw [addK_zero _ (fun r => layN_zero cfg.layers r z n0 n2), addK_zero _ (fun r => layN_zero cfg.layers r z n0 n2)]
  have : oOf z = 0 := by simp [oOf, n0, n2]
  simp only [this, n0, n2, or_self, ite_false, Nat.zero_mul, Nat.zero_add, Nat.add_zero]; rfl

theorem axes5_sound {α : Type} (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (lp : Lay cfg ps) (ln : Lay cfg ns)
    (hA : AdjRel cfg adj A) {es : Vec5 (List Edge)} {w : Vec5 α}
    {F : Nat → Nat → Nat → (RowSpec → Nat) → List Edge → α → Bool}
    (h : axes5 cfg.layers ps ns A es w F = true) : ∀ z, z < 5 → At cfg pos neg adj es w F z := by
  unfold axes5 at h
  simp only [rand, Bool.and_eq_true] at h
  obtain ⟨h1, h3, h4, h0, h2⟩ := h
  rw [pl_eq hp hn lp ln hA 1 (by simp) _ _ rfl rfl] at h1
  rw [pl_eq hp hn lp ln hA 3 (by simp) _ _ rfl rfl] at h3
  rw [pl_eq hp hn lp ln hA 4 (by simp) _ _ rfl rfl] at h4
  rw [off_eq hp hn lp ln hA 0 (by simp) (fun L => L.d0) rfl (Nat.add A.d0 (b1 0 A.h)) (Nat.add A.on (b1 0 A.zF)) rfl rfl] at h0
  rw [off_eq hp hn lp ln hA 2 (by simp) (fun L => L.d2) rfl (Nat.add A.d2 (b1 2 A.h)) (Nat.add A.on (b1 2 A.zF)) rfl rfl] at h2
  intro z hz
  have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem all_of {α : Type} (v : Vec5 α) (f : Nat → α → Bool) (h : ∀ z, z < 5 → f z (v.get z) = true) : v.all f = true :=
  (vec5_all_iff v f).mpr h

theorem axis1_sound (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (lp : Lay cfg ps) (ln : Lay cfg ns)
    {es : Vec5 (List Edge)} {z : Nat} {F : Nat → Nat → (RowSpec → Nat) → List Edge → Bool}
    (h : axis1 cfg.layers ps ns es z F = true) : z < 5 ∧
      F (exprConstPN cfg pos neg none z).1 (exprConstPN cfg pos neg none z).2 (fun r => r.vars.get z) (es.get z) = true := by
  have hA := adjRel_none cfg
  match z, h with
  | 0, h => exact ⟨by omega, (off_eq hp hn lp ln hA 0 (by simp) (dOf 0) rfl 0 0 rfl rfl (fun cP cN => F cP cN (fun r => r.vars.a) es.a)).symm.trans h⟩
  | 1, h => exact ⟨by omega, (pl_eq hp hn lp ln hA 1 (by simp) 0 0 rfl rfl (fun cP cN => F cP cN (fun r => r.vars.x) es.x)).symm.trans h⟩
  | 2, h => exact ⟨by omega, (off_eq hp hn lp ln hA 2 (by simp) (dOf 2) rfl 0 0 rfl rfl (fun cP cN => F cP cN (fun r => r.vars.i) es.i)).symm.trans h⟩
  | 3, h => exact ⟨by omega, (pl_eq hp hn lp ln hA 3 (by simp) 0 0 rfl rfl (fun cP cN => F cP cN (fun r => r.vars.j) es.j)).symm.trans h⟩
  | 4, h => exact ⟨by omega, (pl_eq hp hn lp ln hA 4 (by simp) 0 0 rfl rfl (fun cP cN => F cP cN (fun r => r.vars.k) es.k)).symm.trans h⟩
  | n + 5, h => cases h

theorem setC_eq (z : Nat) (hz : z < 5) (es : Vec5 (List Edge)) (f : List Edge → List Edge) (k : Vec5 (List Edge) → Bool) :
    setC z es f k = k (es.set z (f (es.get z))) := by
  have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem rlen {rs : List Nat} {ps : List RowSpec} (h : Rows cfg rs ps) : rs.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem rv (h : Rows cfg pos ps) (z : Nat) : mapK (fun r => r.vars.get z) ps = rowVars cfg pos z :=
  (rowVars_eq cfg z _ (fun _ => rfl) h).symm
theorem rvl (h : Rows cfg pos ps) (z : Nat) : (rowVars cfg pos z).length = ps.length := by
  rw [← rv h, mapK_eq, List.length_map]

/-! ### `signedAdd` -/
theorem lowC_eq (es : List Edge) (skip : Option Nat) (k : Nat → Nat → Bool) :
    ∀ (us : List Nat) (idx : Nat) (paths : List (List Nat)) (acc cnt : Nat),
      lowC es skip k us idx paths acc cnt =
        (match sumLowerSkip es skip idx us paths acc cnt with | some (a, c) => k a c | none => false)
  | [], idx, paths, acc, cnt => by cases paths <;> rfl
  | u :: us, idx, paths, acc, cnt => by
    have go : (List.rec (motive := fun _ => Bool) false (fun p ps _ =>
          walkC es p u acc cnt fun cur acc' cnt' => Bool.rec (motive := fun _ => Bool) false
            (lowC es skip k us (Nat.succ idx) ps acc' cnt') (Nat.beq cur 0)) paths : Bool) =
        (match (match paths with
          | p :: ps => (match walkPath es u acc cnt p with
            | some (cur, acc', cnt') => if Nat.beq cur ZERO then sumLowerSkip es skip (Nat.add idx 1) us ps acc' cnt' else none
            | none => none)
          | [] => none) with | some (a, c) => k a c | none => false) := by
      cases paths with
      | nil => rfl
      | cons p ps =>
        dsimp only
        rw [walkC_eq]
        cases walkPath es u acc cnt p with
        | none => rfl
        | some q =>
          obtain ⟨a, b, c⟩ := q
          dsimp only
          rw [rand, lowC_eq es skip k us]
          show (Nat.beq a 0 && _) = (match (if Nat.beq a 0 = true then _ else _) with | some (a, c) => k a c | none => false)
          cases Nat.beq a 0
          · rfl
          · rfl
    show (Bool.rec (motive := fun _ => Bool)
        (List.rec (motive := fun _ => Bool) false (fun p ps _ =>
          walkC es p u acc cnt fun cur acc' cnt' => Bool.rec (motive := fun _ => Bool) false
            (lowC es skip k us (Nat.succ idx) ps acc' cnt') (Nat.beq cur 0)) paths)
        (lowC es skip k us (Nat.succ idx) paths acc cnt)
        (Option.rec (motive := fun _ => Bool) false (fun k => Nat.beq k idx) skip) : Bool) = _
    rw [go, lowC_eq es skip k us]
    conv => rhs; rw [sumLowerSkip.eq_def]
    cases skip with
    | none => rfl
    | some j =>
      dsimp only
      by_cases hb : Nat.beq j idx = true
      · simp only [hb, ite_true]
      · have hb : Nat.beq j idx = false := Bool.eq_false_iff.mpr hb
        simp only [hb, Bool.false_eq_true, ite_false]; rfl

theorem sAddK_sound (cP cN : Nat) (u : List Nat) (v : Nat) : ∀ (added : List SignedEdge) (es : List Edge),
    sAddK cP cN u v added es = true → checkSignedAdd es cP cN u v added = true
  | [], _, _ => by unfold checkSignedAdd; rfl
  | se :: rest, es, h => by
    change (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
      (sAddK cP cN u v rest (appK es [⟨v, se.target, se.w⟩]))
      (lowC es se.skip (fun acc cnt => Nat.ble (Nat.add (Nat.add se.w cN) (Nat.mul 64 cnt)) acc) u 0 se.paths
        (Nat.add 65 cP) 0))
      (Nat.beq se.target (Option.rec (motive := fun _ => Nat) 0 (fun k =>
        Option.rec (motive := fun _ => Nat) (Nat.succ se.target) (fun t => t) (getK u k)) se.skip)) : Bool) = true at h
    rw [rand, rand, lowC_eq, appK_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h3 := sAddK_sound cP cN u v rest _ h3
    unfold checkSignedAdd
    dsimp only
    rw [h3, Bool.and_true, Bool.and_eq_true]
    refine ⟨?_, h2⟩
    cases hs : se.skip with
    | none => rw [hs] at h1; exact h1
    | some j =>
      rw [hs] at h1
      simp only [getK_eq] at h1
      dsimp only
      cases hj : getAt u j with
      | none => rw [hj] at h1; have := Nat.eq_of_beq_eq_true h1; simp at this
      | some t => rw [hj] at h1; exact h1

/-! ### `checkImpose` -/
theorem dropK_eq {α : Type} : ∀ (xs : List α) (n : Nat), dropK xs n = dropAt n xs
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | x :: xs, n + 1 => congrArg (x :: ·) (dropK_eq xs n)

theorem dropAt_len {α : Type} : ∀ (n : Nat) (xs : List α), n < xs.length → (dropAt n xs).length = xs.length - 1
  | _, [], h => by simp at h
  | 0, _ :: xs, _ => rfl
  | n + 1, x :: xs, h => by
    simp only [List.length_cons] at h
    show (dropAt n xs).length + 1 = xs.length + 1 - 1
    rw [dropAt_len n xs (by omega)]; omega

/-- dropping entry `i` of a padded list, as a padded list again -/
theorem dropAt_pad : ∀ (l : List Nat) (m i : Nat), i < l.length + m → ∃ m',
    dropAt i (l ++ List.replicate m ZERO) = dropAt i l ++ List.replicate m' ZERO ∧ (dropAt i l).length + m' = l.length + m - 1
  | [], 0, i, h => by simp at h
  | [], m + 1, i, h => by
    refine ⟨m, ?_, ?_⟩
    · have : ∀ (m i : Nat), i < m + 1 → dropAt i (List.replicate (m + 1) ZERO) = List.replicate m ZERO := by
        intro m; induction m with
        | zero => intro i hi; have : i = 0 := by omega
                  subst this; rfl
        | succ m ih => intro i hi; cases i with
          | zero => rfl
          | succ i => show ZERO :: dropAt i (List.replicate (m + 1) ZERO) = _
                      rw [ih i (by omega)]; rfl
      rw [List.nil_append, this m i (by simpa using h)]
      cases i <;> rfl
    · cases i <;> simp [dropAt]
  | x :: l, m, 0, h => ⟨m, rfl, by simp only [dropAt, List.length_cons]; omega⟩
  | x :: l, m, i + 1, h => by
    simp only [List.length_cons] at h
    obtain ⟨m', h1, h2⟩ := dropAt_pad l m i (by omega)
    refine ⟨m', ?_, ?_⟩
    · show x :: dropAt i (l ++ _) = _; rw [h1]; rfl
    · show (dropAt i l).length + 1 + m' = l.length + 1 + m - 1
      omega

theorem sel_max (a b : Nat) : (if Nat.ble a b then b else a) = max a b := by
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun e => by rw [Nat.ble_eq.mpr e] at h; cases h
    simp; omega
  · have := Nat.le_of_ble_eq_true h
    simp; omega

theorem imposeK_sound {n cP cN : Nat} {pos neg : List Nat} (hn : n = max 1 (max pos.length neg.length)) :
    ∀ (res : List ResEdge) (es : List Edge), imposeK n cP cN pos neg res es = true →
      checkImpose es cP cN pos neg res = true
  | [], _, _ => by unfold checkImpose; rfl
  | re :: rest, es, h => by
    change (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (imposeK n cP cN pos neg rest (appK es [⟨re.u, re.v, re.w⟩]))
        (sumGeK es (Nat.pred n) cP cN (dropK pos re.i) (dropK neg re.j) re.w ⟨re.perm, re.paths⟩))
        (Nat.beq (at0 pos re.i) re.v)) (Nat.beq (at0 neg re.j) re.u))
        (Nat.ble (Nat.succ re.j) n)) (Nat.ble (Nat.succ re.i) n) : Bool) = true at h
    simp only [rand, appK_eq, dropK_eq, Bool.and_eq_true] at h
    obtain ⟨hi, hj, hu, hv, hs, hr⟩ := h
    have hi := Nat.le_of_ble_eq_true hi
    have hj := Nat.le_of_ble_eq_true hj
    have hr := imposeK_sound hn rest _ hr
    unfold checkImpose
    dsimp only
    have en : (if Nat.ble (if Nat.ble pos.length neg.length then neg.length else pos.length) 1 then 1 else
        (if Nat.ble pos.length neg.length then neg.length else pos.length)) = n := by
      rw [sel_max, sel_max, hn]; omega
    rw [hr, Bool.and_true, en]
    unfold padZero
    show (match getAt (pos ++ List.replicate (n - pos.length) ZERO) re.i, getAt (neg ++ List.replicate (n - neg.length) ZERO) re.j with
      | some a, some b => _ | _, _ => false) = true
    rw [at0_pad pos _ re.i (by omega), at0_pad neg _ re.j (by omega)]
    dsimp only
    rw [hu, hv, Bool.true_and, Bool.true_and]
    obtain ⟨mp, e1, l1⟩ := dropAt_pad pos (n - pos.length) re.i (by omega)
    obtain ⟨mn, e2, l2⟩ := dropAt_pad neg (n - neg.length) re.j (by omega)
    show (if isPerm (dropAt re.i (pos ++ List.replicate (n - pos.length) ZERO)).length re.perm = true then
      (match sumPaths es (dropAt re.j (neg ++ List.replicate (n - neg.length) ZERO))
        (dropAt re.i (pos ++ List.replicate (n - pos.length) ZERO)) re.perm re.paths (Nat.add OFF cP) 0 with
        | some (acc, cnt) => Nat.ble (Nat.add (Nat.add re.w cN) (Nat.mul OFF cnt)) acc
        | none => false) else false) = true
    rw [e1, e2]
    unfold sumGeK at hs
    rw [rand, Bool.and_eq_true] at hs
    obtain ⟨hp, hl, hb⟩ := permK_sound hs.1
    have h2 := hs.2
    have pn : Nat.pred n = n - 1 := rfl
    rw [sumC_eq es _ mn _ re.perm _ mp re.paths _ _ (by rw [hl, pn]; omega)
      (fun p hm => by have := hb p hm; rw [pn] at this; omega)] at h2
    have hlen : (dropAt re.i pos ++ List.replicate mp ZERO).length = Nat.pred n := by
      rw [List.length_append, List.length_replicate, l1, pn]; omega
    rw [hlen, hp]
    exact h2

end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

variable {cfg : CaseCfg} {pos neg : List Nat} {ps ns : List RowSpec} {adj : Option (Nat × Nat × Nat)} {A : AdjK}

/-- the generic comparison of one axis -/
theorem side (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (z : Nat) {es : List Edge} {n P N d : Nat} {w : SumWit}
    (e : n = max ps.length ns.length)
    (h : sumGeK es n P N (mapK (fun r => r.vars.get z) ps) (mapK (fun r => r.vars.get z) ns) d w = true) :
    checkSumGe es P N (rowVars cfg pos z) (rowVars cfg neg z) d w = true := by
  rw [rv hp, rv hn] at h
  exact sumGeK_sound (by rw [rvl hp, rvl hn]; exact e) h

theorem side1 (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (z : Nat) {es : List Edge} {n P N d : Nat} {w : SumWit}
    (e : n = max (ps.length + 1) ns.length)
    (h : sumGeK es n P N (appK (mapK (fun r => r.vars.get z) ps) [1]) (mapK (fun r => r.vars.get z) ns) d w = true) :
    checkSumGe es P N (rowVars cfg pos z ++ [BETA]) (rowVars cfg neg z) d w = true := by
  rw [rv hp, rv hn, appK_eq] at h
  exact sumGeK_sound (by rw [List.length_append, rvl hp, rvl hn]; exact e) h

theorem mx (a b : List RowSpec) : maxK (lenK a) (lenK b) = max a.length b.length := by rw [maxK_eq, lenK_eq, lenK_eq]
theorem mx1 (a b : List RowSpec) : maxK 1 (maxK (lenK a) (lenK b)) = max 1 (max a.length b.length) := by
  rw [maxK_eq, mx]
theorem mxs (a b : List RowSpec) : maxK (Nat.succ (lenK a)) (lenK b) = max (a.length + 1) b.length := by
  rw [maxK_eq, lenK_eq, lenK_eq]

theorem strictK_sound (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (lp : Lay cfg ps) (ln : Lay cfg ns)
    {es : Vec5 (List Edge)} {st : StrictWit} (h : strictK cfg.layers ps ns es st = true) :
    checkStrict cfg es pos neg st = true := by
  unfold strictK at h
  obtain ⟨hz, h⟩ := axis1_sound hp hn lp ln h
  unfold checkStrict
  have hb : Nat.ble st.z 4 = true := Nat.ble_eq.mpr (by omega)
  rw [hb, Bool.true_and]
  dsimp only at h ⊢
  cases hs : st.isPos with
  | true =>
    rw [hs] at h
    simp only [ite_true]
    exact side hp hn st.z (mx ps ns) h
  | false =>
    rw [hs] at h
    simp only [Bool.false_eq_true, ite_false]
    exact side hn hp st.z ((mx ps ns).trans (Nat.max_comm _ _)) h

theorem zeroCertK_sound (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (lp : Lay cfg ps) (ln : Lay cfg ns)
    {es : Vec5 (List Edge)} {zc : ZeroCert} (h : zeroCertK cfg.layers ps ns es zc = true) :
    checkZeroCert cfg es pos neg zc = true := by
  cases zc with
  | noNeg w =>
    change axes5 cfg.layers ps ns A0 es w (fun _ cP cN v e w =>
      sumGeK e (maxK (lenK ps) (lenK ns)) cP cN (mapK v ps) (mapK v ns) 64 w) = true at h
    have h := axes5_sound hp hn lp ln (adjRel_none cfg) h
    exact all_of _ _ fun z hz => side hp hn z (mx ps ns) (h z hz)
  | noPos w =>
    change axes5 cfg.layers ps ns A0 es w (fun _ cP cN v e w =>
      sumGeK e (maxK (lenK ps) (lenK ns)) cN cP (mapK v ns) (mapK v ps) 64 w) = true at h
    have h := axes5_sound hp hn lp ln (adjRel_none cfg) h
    exact all_of _ _ fun z hz => side hn hp z ((mx ps ns).trans (Nat.max_comm _ _)) (h z hz)
  | oneNegNoB zN w bW =>
    change (Bool.rec (motive := fun _ => Bool) false _ (Nat.ble zN 4) : Bool) = true at h
    rw [rand, Bool.and_eq_true] at h
    have h2 := axes5_sound hp hn lp ln (adjRel_none cfg) h.2
    unfold checkZeroCert
    dsimp only
    rw [h.1, Bool.true_and]
    refine all_of _ _ fun z hz => ?_
    have h3 := h2 z hz
    unfold At at h3
    dsimp only at h3 ⊢
    cases hb : Nat.beq z zN with
    | true => rw [hb] at h3; simp only [ite_true]; exact side1 hp hn z (mxs ps ns) h3
    | false => rw [hb] at h3; simp only [Bool.false_eq_true, ite_false]; exact side hp hn z (mx ps ns) h3

theorem imp (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (z : Nat) {es : List Edge} {n P N : Nat} {der : List ResEdge}
    (e : n = max 1 (max ps.length ns.length))
    (h : imposeK n P N (mapK (fun r => r.vars.get z) ps) (mapK (fun r => r.vars.get z) ns) der es = true) :
    checkImpose es P N (rowVars cfg pos z) (rowVars cfg neg z) der = true := by
  rw [rv hp, rv hn] at h
  exact imposeK_sound (by rw [rvl hp, rvl hn]; exact e) _ _ h

theorem imp1 (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (z : Nat) {es : List Edge} {n P N : Nat} {der : List ResEdge}
    (e : n = max (ps.length + 1) ns.length)
    (h : imposeK n P N (appK (mapK (fun r => r.vars.get z) ps) [1]) (mapK (fun r => r.vars.get z) ns) der es = true) :
    checkImpose es P N (rowVars cfg pos z ++ [BETA]) (rowVars cfg neg z) der = true := by
  rw [rv hp, rv hn, appK_eq] at h
  exact imposeK_sound (by rw [List.length_append, rvl hp, rvl hn, e]; simp only [List.length_cons, List.length_nil]; omega) _ _ h

theorem resK_eq (es : List Edge) (der : List ResEdge) : resK es der = es ++ resEdges der := by
  unfold resK resEdges; rw [appK_eq, mapK_eq]

/-- the loop of `zeroAdd` -/
def addsK (ls : List LayerSpec) (ps ns : List RowSpec) (ih : Vec5 (List Edge) → Bool) (adds : List (Nat × Bool × List ResEdge)) :
    Vec5 (List Edge) → Bool :=
  List.rec (motive := fun _ => Vec5 (List Edge) → Bool) ih
        (fun a _ ih es => Prod.rec (motive := fun _ => Bool) (fun z b => Prod.rec (motive := fun _ => Bool) (fun isNeg der =>
          Bool.rec (motive := fun _ => Bool) false (setC z es (fun e => resK e der) ih)
          (axis1 ls ps ns es z fun cP cN v e =>
            Bool.rec (motive := fun _ => Bool)
              (imposeK (maxK 1 (maxK (lenK ps) (lenK ns))) cP cN (mapK v ps) (mapK v ns) der e)
              (imposeK (maxK 1 (maxK (lenK ps) (lenK ns))) cN cP (mapK v ns) (mapK v ps) der e) isNeg)
          ) b) a) adds

theorem addsK_sound (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (lp : Lay cfg ps) (ln : Lay cfg ns)
    (ih : Vec5 (List Edge) → Bool) : ∀ (adds : List (Nat × Bool × List ResEdge)) (es : Vec5 (List Edge)),
    addsK cfg.layers ps ns ih adds es = true →
      checkZeroAdds cfg pos neg es adds = true ∧ ih (addZeroEdges es adds) = true
  | [], es, h => ⟨by unfold checkZeroAdds; rfl, h⟩
  | (z, isNeg, der) :: rest, es, h => by
    change (Bool.rec (motive := fun _ => Bool) false (setC z es (fun e => resK e der) (addsK cfg.layers ps ns ih rest))
      (axis1 cfg.layers ps ns es z _) : Bool) = true at h
    rw [rand, Bool.and_eq_true] at h
    obtain ⟨hz, h1⟩ := axis1_sound hp hn lp ln h.1
    have h2 := h.2
    rw [setC_eq z hz, resK_eq] at h2
    obtain ⟨h3, h4⟩ := addsK_sound hp hn lp ln ih rest _ h2
    refine ⟨?_, h4⟩
    unfold checkZeroAdds
    have hb : Nat.ble z 4 = true := Nat.ble_eq.mpr (by omega)
    rw [h3, hb, Bool.and_true, Bool.true_and]
    dsimp only at h1 ⊢
    cases isNeg with
    | false => exact imp hp hn z (mx1 ps ns) h1
    | true => exact imp hn hp z (by rw [mx1, Nat.max_comm ps.length]) h1

theorem validZeroK_sound (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) {k : Bool} (h : validZeroK cfg ps ns k = true) :
    validZero cfg pos neg = true ∧ Lay cfg ps ∧ Lay cfg ns ∧ k = true := by
  unfold validZeroK at h
  obtain ⟨lp, a0, a1, a2, ea, h⟩ := pfC_sound cfg pos ps hp _ _ _ _ _ h
  obtain ⟨ln, b0, b1, b2, eb, h⟩ := pfC_sound cfg neg ns hn _ _ _ _ _ h
  simp only [Nat.zero_add, rand, eqSameK_eq, Bool.and_eq_true] at h
  refine ⟨?_, lp, ln, h.2⟩
  unfold validZero
  rw [ea, eb]; exact h.1

theorem ble4 {z : Nat} (h : Nat.ble z 4 = true) : z < 5 := by have := Nat.le_of_ble_eq_true h; omega

theorem cancelK_sound (hp : Rows cfg pos ps) (hn : Rows cfg neg ns) (lp : Lay cfg ps) (ln : Lay cfg ns)
    (hv : validZero cfg pos neg = true) {es : Vec5 (List Edge)} {m : CancelMode} {rest : List Step}
    {ih : Vec5 (List Edge) → Bool} (hih : ∀ es, ih es = true → checkTrace cfg es rest = true)
    (h : cancelK cfg ps ns es ih m = true) :
    checkTrace cfg es (.cancel pos neg m :: rest) = true := by
  unfold checkTrace
  dsimp only
  rw [hv, Bool.true_and]
  cases m with
  | zeroEnd st zc =>
    change (Bool.rec (motive := fun _ => Bool) false _ _ : Bool) = true at h
    rw [rand, Bool.and_eq_true] at h
    dsimp only
    rw [strictK_sound hp hn lp ln h.1, zeroCertK_sound hp hn lp ln h.2]; rfl
  | zeroAdd zc adds =>
    change (Bool.rec (motive := fun _ => Bool) false (addsK cfg.layers ps ns ih adds es) _ : Bool) = true at h
    rw [rand, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := addsK_sound hp hn lp ln _ adds es h.2
    dsimp only
    rw [zeroCertK_sound hp hn lp ln h.1, h1, hih _ h2]; rfl
  | oneNeg st zN elim der =>
    change (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (setC zN es (fun e => resK e der) ih) _)
      (Nat.ble zN 4)) (strictK cfg.layers ps ns es st) : Bool) = true at h
    simp only [rand, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hz := ble4 h2
    rw [setC_eq zN hz, resK_eq] at h4
    have h4 := hih _ h4
    have h3 := axes5_sound hp hn lp ln (adjRel_none cfg) h3
    dsimp only
    rw [strictK_sound hp hn lp ln h1, h2, h4, Bool.and_true, Bool.true_and, Bool.true_and, Bool.and_eq_true]
    refine ⟨all_of _ _ fun z hz' => ?_, ?_⟩
    · have h5 := h3 z hz'
      unfold At at h5
      dsimp only at h5 ⊢
      cases hb : Nat.beq z zN with
      | true => simp only [ite_true]
      | false => rw [hb] at h5; simp only [Bool.false_eq_true, ite_false]; exact side hp hn z (mx ps ns) h5
    · have h5 := h3 zN hz
      unfold At at h5
      dsimp only at h5 ⊢
      rw [Nat.beq_refl] at h5
      exact imp1 hp hn zN (mxs ps ns) h5
  | twoNeg st z1 z2 elim bW der =>
    change (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (setC z1 es (fun e => resK e der) ih) _)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.beq z1 z2)))
      (Nat.ble z2 4)) (Nat.ble z1 4)) (strictK cfg.layers ps ns es st) : Bool) = true at h
    simp only [rand, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h2', hne, h3, h4⟩ := h
    have hz := ble4 h2
    have hz2 := ble4 h2'
    have hne : Nat.beq z1 z2 = false := by
      cases x : Nat.beq z1 z2 with
      | false => rfl
      | true => rw [x] at hne; cases hne
    have hne' : Nat.beq z2 z1 = false := by rw [beq_dec] at hne ⊢; simp at hne ⊢; exact fun e => hne e.symm
    rw [setC_eq z1 hz, resK_eq] at h4
    have h4 := hih _ h4
    have h3 := axes5_sound hp hn lp ln (adjRel_none cfg) h3
    dsimp only
    rw [strictK_sound hp hn lp ln h1, h2, h2', hne, h4, Bool.and_true]
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true]
    refine ⟨⟨all_of _ _ fun z hz' => ?_, ?_⟩, ?_⟩
    · have h5 := h3 z hz'
      unfold At at h5
      dsimp only at h5 ⊢
      cases hb : Nat.beq z z1 with
      | true => simp only [Bool.true_or, ite_true]
      | false =>
        rw [hb] at h5
        dsimp only at h5
        cases hb2 : Nat.beq z z2 with
        | true => simp only [Bool.false_or, ite_true]
        | false => rw [hb2] at h5; simp only [Bool.or_self, Bool.false_eq_true, ite_false]; exact side hp hn z (mx ps ns) h5
    · have h5 := h3 z2 hz2
      unfold At at h5
      dsimp only at h5 ⊢
      rw [Nat.beq_refl, hne'] at h5
      exact side1 hp hn z2 (mxs ps ns) h5
    · have h5 := h3 z1 hz
      unfold At at h5
      dsimp only at h5 ⊢
      rw [Nat.beq_refl] at h5
      exact imp hp hn z1 (mx1 ps ns) h5

theorem traceK_sound (cfg : CaseCfg) : ∀ (tr : List Step) (es : Vec5 (List Edge)),
    traceK cfg tr es = true → checkTrace cfg es tr = true
  | [], _, h => by cases h
  | .cycle z start path :: rest, es, h => by
    change (Bool.rec (motive := fun _ => Bool) false (walkC _ path start 64 0 fun cur acc cnt =>
      Bool.rec (motive := fun _ => Bool) false (Nat.ble (Nat.add 65 (Nat.mul 64 cnt)) acc) (Nat.beq cur start)) (Nat.ble z 4) : Bool) = true at h
    rw [rand, Bool.and_eq_true] at h
    have hz := ble4 h.1
    have h2 := h.2
    unfold checkTrace
    dsimp only
    rw [h.1, Bool.true_and]
    unfold checkPath
    rw [walkC_eq] at h2
    simp only [rand] at h2
    have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> exact h2
  | .signedEnd neg pos adj wits :: rest, es, h => by
    change (rowsC cfg.rows [neg] fun ns => rowsC cfg.rows pos fun ps => validOutK cfg ps ns adj fun A => 
      axes5 cfg.layers ps ns A es wits fun _ cP cN v e w =>
        sumGeK e (maxK (lenK ps) 1) cP cN (mapK v ps) (mapK v ns) 64 w) = true at h
    obtain ⟨ns, hn, h⟩ := rowsC_sound cfg _ _ h
    obtain ⟨ps, hp, h⟩ := rowsC_sound cfg _ _ h
    obtain ⟨hv, lp, ln, A, hA, h⟩ := validOutK_sound cfg neg pos adj hp hn _ h
    have h := axes5_sound hp hn lp ln hA h
    unfold checkTrace
    dsimp only
    rw [hv, Bool.true_and]
    have hl := (rlen hn).symm
    refine all_of _ _ fun z hz => ?_
    exact side hp hn z (by rw [maxK_eq, lenK_eq, hl]; rfl) (h z hz)
  | .signedAdd neg pos adj zS vV elim added :: rest, es, h => by
    change (rowsC cfg.rows [neg] fun ns => rowsC cfg.rows pos fun ps => validOutK cfg ps ns adj fun A => 
      Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
        (setC zS es (fun e => edgeApp vV e added) (traceK cfg rest))
        (axes5 cfg.layers ps ns A es elim (fun z cP cN v e w =>
            Bool.rec (motive := fun _ => Bool)
              (sumGeK e (maxK (lenK ps) 1) cP cN (mapK v ps) (mapK v ns) 64 w)
              (Bool.rec (motive := fun _ => Bool) false (sAddK cP cN (mapK v ps) vV added e) (allK (fun r => Nat.beq vV (v r)) ns))
              (Nat.beq z zS)))) (Nat.ble zS 4)) = true at h
    obtain ⟨ns, hn, h⟩ := rowsC_sound cfg _ _ h
    obtain ⟨ps, hp, h⟩ := rowsC_sound cfg _ _ h
    obtain ⟨hv, lp, ln, A, hA, h⟩ := validOutK_sound cfg neg pos adj hp hn _ h
    simp only [rand, Bool.and_eq_true] at h
    obtain ⟨hz4, h, hr⟩ := h
    have hz := ble4 hz4
    have h := axes5_sound hp hn lp ln hA h
    rw [setC_eq zS hz] at hr
    have hr := traceK_sound cfg rest _ hr
    have ee : edgeApp vV (es.get zS) added = es.get zS ++ signedEdges vV added := by
      unfold edgeApp signedEdges; rw [appK_eq, mapK_eq]
    rw [ee] at hr
    have hl := (rlen hn).symm
    have h5 := h zS hz
    unfold At at h5
    dsimp only at h5
    rw [Nat.beq_refl] at h5
    dsimp only at h5
    rw [allK_eq, Bool.and_eq_true] at h5
    unfold checkTrace
    dsimp only
    rw [hv, hz4, hr, Bool.and_true, Bool.true_and, Bool.true_and]
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, all_of _ _ fun z hz' => ?_⟩, ?_⟩
    · cases hn with
      | cons e _ => simp only [e]; have := h5.1; rw [List.all_cons, Bool.and_eq_true] at this; exact this.1
    · have h6 := h z hz'
      unfold At at h6
      dsimp only at h6 ⊢
      cases hb : Nat.beq z zS with
      | true => simp only [ite_true]
      | false =>
        rw [hb] at h6; simp only [Bool.false_eq_true, ite_false]
        exact side hp hn z (by rw [maxK_eq, lenK_eq, hl]; rfl) h6
    · have h7 := h5.2
      rw [rv hp] at h7
      exact sAddK_sound _ _ _ _ _ _ h7
  | .cancel pos neg mode :: rest, es, h => by
    change (rowsC cfg.rows pos fun ps => rowsC cfg.rows neg fun ns =>
      validZeroK cfg ps ns (cancelK cfg ps ns es (traceK cfg rest) mode)) = true at h
    obtain ⟨ps, hp, h⟩ := rowsC_sound cfg _ _ h
    obtain ⟨ns, hn, h⟩ := rowsC_sound cfg _ _ h
    obtain ⟨hv, lp, ln, h⟩ := validZeroK_sound hp hn h
    exact cancelK_sound hp hn lp ln hv (fun es => traceK_sound cfg rest es) h
end P20.Fast202
