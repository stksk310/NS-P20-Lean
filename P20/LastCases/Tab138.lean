module


@[expose] public section

/-!
# E138N Tab138: the support tables of a one-mark-one-edge colour, by contests

Cells `0..4` are `p+h`, cells `5..9` are `q+h` (`h = a,x,i,j,k`).  For each of the twenty
contests `(g, 5+l)` (`g ≠ l`) exactly one of three things happens (E91-R):
outcome `0`: `l` is used by `p+g`; outcome `1`: `g` is used by `q+l`; outcome `2`: vacancy.

`dfs` enumerates outcome lists along a contest order, with forced cells (`fz c < 5` is the
single letter of cell `c`), forced vacancies `vp`, and a bound `dd` on vacancies.  Its pruning
only uses consequences of the final condition, so `dfs_mem` shows that every outcome
function satisfying the local rules and the final condition is found.
-/
namespace P20.E138

abbrev Out := Nat × Nat × Nat

/-- the twenty contests `(g, 5+l)`, `g ≠ l` -/
def allC : List (Nat × Nat) :=
  [(0,6),(0,7),(0,8),(0,9),(1,5),(1,7),(1,8),(1,9),(2,5),(2,6),(2,8),(2,9),
   (3,5),(3,6),(3,7),(3,9),(4,5),(4,6),(4,7),(4,8)]

/-- does outcome entry `e` give a letter to cell `c`? -/
def gives (c : Nat) (e : Out) : Bool :=
  (Nat.beq e.2.2 0 && Nat.beq e.1 c) || (Nat.beq e.2.2 1 && Nat.beq e.2.1 c)

def letterOf (e : Out) : Nat := if Nat.beq e.2.2 0 then e.2.1 - 5 else e.1

def cnt (os : List Out) (c : Nat) : Nat := os.countP (gives c)

def hasL (os : List Out) (c z : Nat) : Bool := os.any (fun e => gives c e && Nat.beq (letterOf e) z)

def maskOf (os : List Out) (c : Nat) : Nat :=
  (if hasL os c 0 then 1 else 0) + (if hasL os c 1 then 2 else 0) + (if hasL os c 2 then 4 else 0) +
  (if hasL os c 3 then 8 else 0) + (if hasL os c 4 then 16 else 0)

def tabOf (os : List Out) : List Nat := (List.range 10).map (maskOf os)

def isVac (e : Out) : Bool := Nat.beq e.2.2 2

def vacs (os : List Out) : Nat := os.countP isVac

def frc (fz : List Nat) (c : Nat) : Bool := Nat.blt (fz.getD c 5) 5

def touchC (fz : List Nat) (a b : Nat) : Bool := frc fz a || frc fz b

def opts (fz : List Nat) (vp : List (Nat × Nat)) (a b : Nat) : List Nat :=
  if touchC fz a b && vp.contains (a, b) then [2] else
  (if !(frc fz a) || Nat.beq (fz.getD a 5) (b - 5) then [0] else []) ++
  (if !(frc fz b) || Nat.beq (fz.getD b 5) a then [1] else []) ++
  (if touchC fz a b then [] else [2])

def req (fz : List Nat) (c : Nat) : Nat := if frc fz c then 1 else 2

def touches (c : Nat) (e : Nat × Nat) : Bool := Nat.beq e.1 c || Nat.beq e.2 c

def leftC (l : List (Nat × Nat)) (c : Nat) : Nat := l.countP (touches c)

def need (fz : List Nat) (os : List Out) : Nat :=
  (req fz 0 - cnt os 0) + (req fz 1 - cnt os 1) + (req fz 2 - cnt os 2) + (req fz 3 - cnt os 3) +
  (req fz 4 - cnt os 4) + (req fz 5 - cnt os 5) + (req fz 6 - cnt os 6) + (req fz 7 - cnt os 7) +
  (req fz 8 - cnt os 8) + (req fz 9 - cnt os 9)

def short (fz : List Nat) (os : List Out) (l : List (Nat × Nat)) : Bool :=
  (List.range 10).any (fun c => Nat.blt (cnt os c + leftC l c) (req fz c))

def bad (fz : List Nat) (dd : Nat) (os : List Out) (l : List (Nat × Nat)) : Bool :=
  Nat.blt dd (vacs os) || short fz os l || Nat.blt l.length (need fz os)

def cellOK (fz : List Nat) (os : List Out) (c : Nat) : Bool :=
  if frc fz c then Nat.beq (cnt os c) 1 else Nat.ble 2 (cnt os c)

def finalOK (fz : List Nat) (os : List Out) : Bool := (List.range 10).all (cellOK fz os)

def dfs (fz : List Nat) (vp : List (Nat × Nat)) (dd : Nat) :
    List (Nat × Nat) → List Out → List (List Out)
  | l, os =>
    if bad fz dd os l then [] else
    match l with
    | [] => if finalOK fz os then [os] else []
    | e :: rest => (opts fz vp e.1 e.2).flatMap (fun o => dfs fz vp dd rest (os ++ [(e.1, e.2, o)]))

/-! ## Completeness -/

section
variable (fz : List Nat) (vp : List (Nat × Nat)) (dd : Nat) (o : Nat → Nat → Nat)

def outs (l : List (Nat × Nat)) : List Out := l.map (fun e => (e.1, e.2, o e.1 e.2))

theorem cnt_append (xs ys : List Out) (c : Nat) : cnt (xs ++ ys) c = cnt xs c + cnt ys c := by
  unfold cnt; exact List.countP_append ..

theorem vacs_append (xs ys : List Out) : vacs (xs ++ ys) = vacs xs + vacs ys := by
  unfold vacs; exact List.countP_append ..

theorem cnt_outs_le (l : List (Nat × Nat)) (c : Nat) : cnt (outs o l) c ≤ leftC l c := by
  induction l with
  | nil => simp [cnt, outs, leftC]
  | cons e rest ih =>
    have hi : (gives c (e.1, e.2, o e.1 e.2) = true) → touches c e = true := by
      unfold gives touches
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · exact .inl h
      · exact .inr h
    show List.countP (gives c) ((e.1, e.2, o e.1 e.2) :: outs o rest) ≤ List.countP (touches c) (e :: rest)
    rw [List.countP_cons, List.countP_cons]
    have ih' : List.countP (gives c) (outs o rest) ≤ List.countP (touches c) rest := ih
    by_cases g : gives c (e.1, e.2, o e.1 e.2) = true
    · rw [if_pos g, if_pos (hi g)]; omega
    · rw [if_neg g]; split <;> omega

def gn (c : Nat) (e : Out) : Nat := if gives c e then 1 else 0

theorem gn_sum (e : Out) :
    gn 0 e + gn 1 e + gn 2 e + gn 3 e + gn 4 e + gn 5 e + gn 6 e + gn 7 e + gn 8 e + gn 9 e ≤ 1 := by
  obtain ⟨a, b, t⟩ := e
  have key : ∀ m : Nat, ((if Nat.beq m 0 then 1 else 0) + (if Nat.beq m 1 then 1 else 0) +
      (if Nat.beq m 2 then 1 else 0) + (if Nat.beq m 3 then 1 else 0) + (if Nat.beq m 4 then 1 else 0) +
      (if Nat.beq m 5 then 1 else 0) + (if Nat.beq m 6 then 1 else 0) + (if Nat.beq m 7 then 1 else 0) +
      (if Nat.beq m 8 then 1 else 0) + (if Nat.beq m 9 then 1 else 0) : Nat) ≤ 1 := by
    intro m
    by_cases hm : m < 10
    · have : ∀ m, m < 10 → ((if Nat.beq m 0 then 1 else 0) + (if Nat.beq m 1 then 1 else 0) +
        (if Nat.beq m 2 then 1 else 0) + (if Nat.beq m 3 then 1 else 0) + (if Nat.beq m 4 then 1 else 0) +
        (if Nat.beq m 5 then 1 else 0) + (if Nat.beq m 6 then 1 else 0) + (if Nat.beq m 7 then 1 else 0) +
        (if Nat.beq m 8 then 1 else 0) + (if Nat.beq m 9 then 1 else 0) : Nat) ≤ 1 := by decide
      exact this m hm
    · have h : ∀ k, k < 10 → Nat.beq m k = false := fun k hk => by
        cases h : Nat.beq m k
        · rfl
        · have := Nat.eq_of_beq_eq_true h; omega
      simp [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
        h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega)]
  unfold gn gives
  simp only
  by_cases t0 : Nat.beq t 0 = true
  · have t1 : Nat.beq t 1 = false := by
      have := Nat.eq_of_beq_eq_true t0; subst this; rfl
    simp only [t0, t1, Bool.true_and, Bool.false_and, Bool.or_false]
    exact key a
  · simp only [Bool.not_eq_true] at t0
    simp only [t0, Bool.false_and, Bool.false_or]
    by_cases t1 : Nat.beq t 1 = true
    · simp only [t1, Bool.true_and]
      exact key b
    · simp only [Bool.not_eq_true] at t1
      simp [t1]

def csum (os : List Out) : Nat :=
  cnt os 0 + cnt os 1 + cnt os 2 + cnt os 3 + cnt os 4 + cnt os 5 + cnt os 6 + cnt os 7 +
  cnt os 8 + cnt os 9

theorem csum_le (os : List Out) : csum os ≤ os.length := by
  induction os with
  | nil => simp [csum, cnt]
  | cons e rest ih =>
    have h := gn_sum e
    simp only [csum, cnt, List.countP_cons, List.length_cons, gn] at ih h ⊢
    omega

theorem cellOK_req {os : List Out} {c : Nat} (h : cellOK fz os c = true) : req fz c ≤ cnt os c := by
  unfold cellOK at h; unfold req
  by_cases hf : frc fz c = true
  · rw [if_pos hf] at h ⊢; have := Nat.eq_of_beq_eq_true h; omega
  · rw [if_neg hf] at h ⊢; exact Nat.le_of_ble_eq_true h

theorem final_cell {os : List Out} (h : finalOK fz os = true) (c : Nat) (hc : c < 10) :
    cellOK fz os c = true := by
  unfold finalOK at h
  exact List.all_eq_true.mp h c (List.mem_range.mpr hc)

theorem bad_false (os : List Out) (l : List (Nat × Nat))
    (hf : finalOK fz (os ++ outs o l) = true) (hv : vacs (os ++ outs o l) ≤ dd) :
    bad fz dd os l = false := by
  have hr : ∀ c, c < 10 → req fz c ≤ cnt os c + cnt (outs o l) c := fun c hc => by
    rw [← cnt_append]; exact cellOK_req fz (final_cell fz hf c hc)
  unfold bad
  have h1 : Nat.blt dd (vacs os) = false := by
    rw [vacs_append] at hv
    cases h : Nat.blt dd (vacs os)
    · rfl
    · have := Nat.blt_eq.mp h; omega
  have h2 : short fz os l = false := by
    unfold short
    cases h : (List.range 10).any (fun c => Nat.blt (cnt os c + leftC l c) (req fz c))
    · rfl
    · obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
      have hc' := List.mem_range.mp hc
      have := Nat.blt_eq.mp hb
      have := hr c hc'
      have := cnt_outs_le o l c
      omega
  have h3 : Nat.blt l.length (need fz os) = false := by
    have hs := csum_le (outs o l)
    have hl : (outs o l).length = l.length := by simp [outs]
    have hn : need fz os ≤ csum (outs o l) := by
      unfold need csum
      have t : ∀ c, c < 10 → req fz c - cnt os c ≤ cnt (outs o l) c := fun c hc => by
        have := hr c hc; omega
      have t0 := t 0 (by omega); have t1 := t 1 (by omega); have t2 := t 2 (by omega)
      have t3 := t 3 (by omega); have t4 := t 4 (by omega); have t5 := t 5 (by omega)
      have t6 := t 6 (by omega); have t7 := t 7 (by omega); have t8 := t 8 (by omega)
      have t9 := t 9 (by omega)
      generalize req fz 0 - cnt os 0 = n0 at *
      generalize req fz 1 - cnt os 1 = n1 at *
      generalize req fz 2 - cnt os 2 = n2 at *
      generalize req fz 3 - cnt os 3 = n3 at *
      generalize req fz 4 - cnt os 4 = n4 at *
      generalize req fz 5 - cnt os 5 = n5 at *
      generalize req fz 6 - cnt os 6 = n6 at *
      generalize req fz 7 - cnt os 7 = n7 at *
      generalize req fz 8 - cnt os 8 = n8 at *
      generalize req fz 9 - cnt os 9 = n9 at *
      omega
    cases h : Nat.blt l.length (need fz os)
    · rfl
    · have := Nat.blt_eq.mp h; omega
  rw [h1, h2, h3]; rfl

theorem dfs_mem : ∀ (l : List (Nat × Nat)) (os : List Out),
    (∀ e ∈ l, o e.1 e.2 ∈ opts fz vp e.1 e.2) →
    finalOK fz (os ++ outs o l) = true → vacs (os ++ outs o l) ≤ dd →
    os ++ outs o l ∈ dfs fz vp dd l os := by
  intro l
  induction l with
  | nil =>
    intro os _ hf hv
    have hb := bad_false fz dd o os [] hf hv
    simp only [outs, List.map_nil, List.append_nil] at hf ⊢
    rw [dfs, hb]
    simp [hf]
  | cons e rest ih =>
    intro os hopt hf hv
    have hb := bad_false fz dd o os (e :: rest) hf hv
    rw [dfs, hb]
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
    refine ⟨o e.1 e.2, hopt e (List.mem_cons_self ..), ?_⟩
    have heq : os ++ outs o (e :: rest) = (os ++ [(e.1, e.2, o e.1 e.2)]) ++ outs o rest := by
      simp [outs]
    rw [heq] at hf hv ⊢
    exact ih _ (fun e' he' => hopt e' (List.mem_cons_of_mem _ he')) hf hv

end

end P20.E138

namespace P20.E138

/-! ## The same search with incrementally kept counts (lighter for the kernel) -/

def cntV (os : List Out) : List Nat := (List.range 10).map (cnt os)

def updCnt (cn : List Nat) (e : Out) : List Nat :=
  (List.range 10).map (fun c => cn.getD c 0 + (if gives c e then 1 else 0))

def need2 (fz : List Nat) (cn : List Nat) : Nat :=
  (req fz 0 - cn.getD 0 0) + (req fz 1 - cn.getD 1 0) + (req fz 2 - cn.getD 2 0) +
  (req fz 3 - cn.getD 3 0) + (req fz 4 - cn.getD 4 0) + (req fz 5 - cn.getD 5 0) +
  (req fz 6 - cn.getD 6 0) + (req fz 7 - cn.getD 7 0) + (req fz 8 - cn.getD 8 0) +
  (req fz 9 - cn.getD 9 0)

def short2 (fz : List Nat) (cn : List Nat) (l : List (Nat × Nat)) : Bool :=
  (List.range 10).any (fun c => Nat.blt (cn.getD c 0 + leftC l c) (req fz c))

def bad2 (fz : List Nat) (dd : Nat) (cn : List Nat) (vc : Nat) (l : List (Nat × Nat)) : Bool :=
  Nat.blt dd vc || short2 fz cn l || Nat.blt l.length (need2 fz cn)

def final2 (fz : List Nat) (cn : List Nat) : Bool :=
  (List.range 10).all (fun c => if frc fz c then Nat.beq (cn.getD c 0) 1 else Nat.ble 2 (cn.getD c 0))

/-- results are reversed outcome lists -/
def dfs2 (fz : List Nat) (vp : List (Nat × Nat)) (dd : Nat) :
    List (Nat × Nat) → List Out → List Nat → Nat → List (List Out)
  | l, rs, cn, vc =>
    if bad2 fz dd cn vc l then [] else
    match l with
    | [] => if final2 fz cn then [rs] else []
    | e :: rest => (opts fz vp e.1 e.2).flatMap (fun o =>
        dfs2 fz vp dd rest ((e.1, e.2, o) :: rs) (updCnt cn (e.1, e.2, o))
          (vc + (if isVac (e.1, e.2, o) then 1 else 0)))

theorem cntV_get (os : List Out) (c : Nat) (hc : c < 10) : (cntV os).getD c 0 = cnt os c := by
  simp [cntV, List.getD_eq_getElem?_getD, hc]

theorem cntV_snoc (os : List Out) (e : Out) : cntV (os ++ [e]) = updCnt (cntV os) e := by
  unfold cntV updCnt
  apply List.map_congr_left
  intro c hc
  have hc' := List.mem_range.mp hc
  have := cntV_get os c hc'
  unfold cntV at this
  rw [this, cnt_append]
  simp [cnt, List.countP_cons]

theorem short2_eq (fz : List Nat) (os : List Out) (l : List (Nat × Nat)) :
    short2 fz (cntV os) l = short fz os l := by
  unfold short2 short
  cases h : (List.range 10).any (fun c => Nat.blt (cnt os c + leftC l c) (req fz c))
  · cases h2 : (List.range 10).any (fun c => Nat.blt ((cntV os).getD c 0 + leftC l c) (req fz c))
    · rfl
    · obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h2
      rw [cntV_get os c (List.mem_range.mp hc)] at hb
      have : (List.range 10).any (fun c => Nat.blt (cnt os c + leftC l c) (req fz c)) = true :=
        List.any_eq_true.mpr ⟨c, hc, hb⟩
      rw [h] at this; exact this.symm
  · obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
    apply List.any_eq_true.mpr
    exact ⟨c, hc, by rw [cntV_get os c (List.mem_range.mp hc)]; exact hb⟩

theorem need2_eq (fz : List Nat) (os : List Out) : need2 fz (cntV os) = need fz os := by
  unfold need2 need
  simp only [cntV_get os _ (by decide : (0:Nat) < 10), cntV_get os _ (by decide : (1:Nat) < 10),
    cntV_get os _ (by decide : (2:Nat) < 10), cntV_get os _ (by decide : (3:Nat) < 10),
    cntV_get os _ (by decide : (4:Nat) < 10), cntV_get os _ (by decide : (5:Nat) < 10),
    cntV_get os _ (by decide : (6:Nat) < 10), cntV_get os _ (by decide : (7:Nat) < 10),
    cntV_get os _ (by decide : (8:Nat) < 10), cntV_get os _ (by decide : (9:Nat) < 10)]

theorem bad2_eq (fz : List Nat) (dd : Nat) (os : List Out) (l : List (Nat × Nat)) :
    bad2 fz dd (cntV os) (vacs os) l = bad fz dd os l := by
  unfold bad2 bad; rw [short2_eq, need2_eq]

theorem final2_eq (fz : List Nat) (os : List Out) : final2 fz (cntV os) = finalOK fz os := by
  unfold final2 finalOK cellOK
  cases h : (List.range 10).all (fun c => if frc fz c then Nat.beq (cnt os c) 1 else Nat.ble 2 (cnt os c))
  · cases h2 : (List.range 10).all (fun c => if frc fz c then Nat.beq ((cntV os).getD c 0) 1 else Nat.ble 2 ((cntV os).getD c 0))
    · rfl
    · have : (List.range 10).all (fun c => if frc fz c then Nat.beq (cnt os c) 1 else Nat.ble 2 (cnt os c)) = true := by
        apply List.all_eq_true.mpr; intro c hc
        have := List.all_eq_true.mp h2 c hc
        rwa [cntV_get os c (List.mem_range.mp hc)] at this
      rw [h] at this; exact this.symm
  · apply List.all_eq_true.mpr; intro c hc
    have := List.all_eq_true.mp h c hc
    rwa [cntV_get os c (List.mem_range.mp hc)]

theorem vacs_snoc (os : List Out) (e : Out) : vacs (os ++ [e]) = vacs os + (if isVac e then 1 else 0) := by
  rw [vacs_append]; simp [vacs, List.countP_cons]

theorem dfs2_mem (fz : List Nat) (vp : List (Nat × Nat)) (dd : Nat) (o : Nat → Nat → Nat) :
    ∀ (l : List (Nat × Nat)) (os : List Out),
    (∀ e ∈ l, o e.1 e.2 ∈ opts fz vp e.1 e.2) →
    finalOK fz (os ++ outs o l) = true → vacs (os ++ outs o l) ≤ dd →
    (os ++ outs o l).reverse ∈ dfs2 fz vp dd l os.reverse (cntV os) (vacs os) := by
  intro l
  induction l with
  | nil =>
    intro os _ hf hv
    have hb := bad_false fz dd o os [] hf hv
    simp only [outs, List.map_nil, List.append_nil] at hf ⊢
    rw [dfs2, bad2_eq, hb, final2_eq]
    simp [hf]
  | cons e rest ih =>
    intro os hopt hf hv
    have hb := bad_false fz dd o os (e :: rest) hf hv
    rw [dfs2, bad2_eq, hb]
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
    refine ⟨o e.1 e.2, hopt e (List.mem_cons_self ..), ?_⟩
    have heq : os ++ outs o (e :: rest) = (os ++ [(e.1, e.2, o e.1 e.2)]) ++ outs o rest := by
      simp [outs]
    rw [heq] at hf hv ⊢
    have := ih _ (fun e' he' => hopt e' (List.mem_cons_of_mem _ he')) hf hv
    rw [cntV_snoc, vacs_snoc, List.reverse_append] at this
    simpa using this

end P20.E138

namespace P20.E138

/-! ## Roots: the letter `y` of the mark and its one or two cells -/

structure Root where
  fz : List Nat
  vp : List (Nat × Nat)
  dd : Nat

def mkFz (y : Nat) (ms : List Nat) : List Nat :=
  (List.range 10).map (fun c => if Nat.beq c 0 then 1 else if ms.contains c then y else 5)

def eligible (y : Nat) : List Nat :=
  [1, 2, 3, 4, 5, 6, 8, 9].filter (fun c => !(Nat.beq (c % 5) y))

def markSets (y : Nat) : List (List Nat) :=
  (eligible y).map (fun c => [c]) ++
  (eligible y).flatMap (fun c => (eligible y).filterMap (fun c' =>
    if Nat.blt c 5 && Nat.ble 5 c' && !(Nat.beq c (c' - 5)) then some [c, c'] else none))

def rootOf (y : Nat) (ms : List Nat) : Root :=
  ⟨mkFz y ms, (0, 7) :: (match ms with | [c, c'] => [(c, c')] | _ => []), ms.length + 1⟩

def roots : List Root :=
  [0, 2, 3, 4].flatMap (fun y => (markSets y).map (rootOf y))

def ordOf (fz : List Nat) : List (Nat × Nat) :=
  allC.filter (fun e => touchC fz e.1 e.2) ++ allC.filter (fun e => !(touchC fz e.1 e.2))

def runRoot (r : Root) : List (List Out) := dfs2 r.fz r.vp r.dd (ordOf r.fz) [] (cntV []) 0

end P20.E138
