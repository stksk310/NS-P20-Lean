module

public import P20.SingleCell.Pure123
public import P20.SingleCell.Sound123

@[expose] public section

/-! A real configuration of the E88 setting gives a valid realised selection of its table. -/
namespace P20.Chk
open P20 P20.NS
open Classical

theorem prod_mem : ∀ (os : List (List (List (List Nat)))) (sel : List (List (List Nat))),
    sel.length = os.length → (∀ r, r < os.length → sel.getD r [] ∈ os.getD r []) → sel ∈ prod os
  | [], sel, hl, _ => by
    simp at hl; subst hl; simp [prod]
  | o :: os, sel, hl, h => by
    cases sel with
    | nil => simp at hl
    | cons f rest =>
      simp only [prod, List.mem_flatMap, List.mem_map]
      exact ⟨f, by simpa using h 0 (by simp), rest, prod_mem os rest (by simpa using hl)
        (fun r hr => by simpa using h (r + 1) (by simp; omega)), rfl⟩

theorem dpShape (s : List Nat) (f : List (List Nat)) (hf : f ∈ options s) (hd : isDP f = true) :
    ∃ y z, s = [y, z] ∧ f = [[y], [z]] := by
  match s, hf with
  | [y], hf => simp [options] at hf; subst hf; simp [isDP] at hd
  | [y, z], hf =>
    simp only [options] at hf
    split at hf
    · simp at hf; subst hf; simp [isDP] at hd
    · simp at hf; rcases hf with rfl|rfl
      · simp [isDP] at hd
      · exact ⟨y, z, rfl, rfl⟩
  | [y, z, w], hf =>
    simp [options] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [isDP] at hd
  | [], hf => simp [options] at hf
  | _ :: _ :: _ :: _ :: _, hf => simp [options] at hf

theorem suppFacts : ∀ R ∈ allVecs, (supp R).Nodup ∧ ∀ e, (e ∈ supp R ↔ e < 5 ∧ bget R e = true) := by
  have h : allVecs.all (fun R => decide (supp R).Nodup && (supp R).all (fun e => decide (e < 5)) &&
      idx5.all (fun e => (supp R).contains e == bget R e)) = true := by decide +kernel
  intro R hR
  rw [List.all_eq_true] at h
  have h' := h R hR
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.all_eq_true] at h'
  obtain ⟨⟨nd, lt⟩, eq⟩ := h'
  have key : ∀ e, e < 5 → ((supp R).contains e = bget R e) := by
    intro e he; have := eq e (by simp [idx5]; omega); exact beq_iff_eq.mp this
  refine ⟨nd, fun e => ⟨fun m => ?_, fun ⟨he, hb⟩ => ?_⟩⟩
  · have l5 : e < 5 := by have := lt e m; simpa using this
    refine ⟨l5, ?_⟩
    rw [← key e l5]; exact List.contains_iff_mem.mpr m
  · rw [← key e he] at hb; exact List.contains_iff_mem.mp hb

theorem pairSupp (R : Row) (hR : R ∈ allVecs) (y z : Nat) (h : supp R = [y, z]) :
    y < 5 ∧ z < 5 ∧ y ≠ z ∧ ∀ e, e < 5 → (bget R e = true ↔ e = y ∨ e = z) := by
  obtain ⟨nd, fa⟩ := suppFacts R hR
  rw [h] at nd fa
  have hy := (fa y).mp (by simp)
  have hz := (fa z).mp (by simp)
  refine ⟨hy.1, hz.1, by simpa using nd, fun e he => ?_⟩
  have := fa e
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at this
  constructor
  · intro hb; exact this.mpr ⟨he, hb⟩
  · intro m; exact (this.mp m).2

variable (S : NS) {a x i j k : Int}

/-- What `rowFamily` gives for one row. -/
def RowSpec (a x i j k v : Int) (f : List (List Nat)) : Prop :=
  f ∈ options (supp (U5 S a x i j k v)) ∧ (∀ w ∈ f, RealW a x i j k v w) ∧
    (isDP f = true → ¬ RealW a x i j k v (supp (U5 S a x i j k v)))

theorem dpLetters (v : Int) (f : List (List Nat)) (h : RowSpec S a x i j k v f) (hd : isDP f = true) :
    ∃ y z, f = [[y], [z]] ∧ y < 5 ∧ z < 5 ∧ y ≠ z ∧ RealW a x i j k v [y] ∧ RealW a x i j k v [z] ∧
      (∀ e, e < 5 → (bget (U5 S a x i j k v) e = true ↔ e = y ∨ e = z)) ∧
      (∀ A X I J K, v = word5 a x i j k A X I J K → posRow A X I J K ≠ U5 S a x i j k v) ∧
      supp (U5 S a x i j k v) = [y, z] := by
  obtain ⟨hf, hw, hn⟩ := h
  obtain ⟨y, z, hs, rfl⟩ := dpShape _ _ hf hd
  obtain ⟨hy, hz, ne, hb⟩ := pairSupp _ (U5_mem S v) y z hs
  refine ⟨y, z, rfl, hy, hz, ne, hw _ (by simp), hw _ (by simp), hb, ?_, hs⟩
  intro A X I J K e hp
  exact hn hd ⟨A, X, I, J, K, e, by rw [hp]⟩

theorem dpSame (fr : S.Frame a x i j k) (v1 v2 : Int) (f1 f2 : List (List Nat))
    (h1 : RowSpec S a x i j k v1 f1) (h2 : RowSpec S a x i j k v2 f2)
    (d1 : isDP f1 = true) (d2 : isDP f2 = true)
    (sh : (letters f1).any (fun y => (letters f2).contains y) = true) :
    v1 = v2 ∧ letters f1 = letters f2 := by
  obtain ⟨y1, z1, rfl, hy1, hz1, n1, ry1, rz1, b1, nf1, s1⟩ := dpLetters S v1 f1 h1 d1
  obtain ⟨y2, z2, rfl, hy2, hz2, n2, ry2, rz2, b2, nf2, s2⟩ := dpLetters S v2 f2 h2 d2
  simp only [letters, List.flatten_cons, List.flatten_nil, List.singleton_append, List.cons_append,
    List.nil_append, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil,
    Bool.or_false, Bool.or_eq_true, beq_iff_eq] at sh
  have key : ∀ c d d', c < 5 → d < 5 → d' < 5 → c ≠ d → c ≠ d' →
      RealW a x i j k v1 [c] → RealW a x i j k v1 [d] → RealW a x i j k v2 [c] → RealW a x i j k v2 [d'] →
      (∀ e, e < 5 → (bget (U5 S a x i j k v1) e = true ↔ e = c ∨ e = d)) →
      (∀ e, e < 5 → (bget (U5 S a x i j k v2) e = true ↔ e = c ∨ e = d')) → v1 = v2 :=
    fun c d d' hc hd hd' ne ne' a1 a2 a3 a4 sv sv' =>
      dpEq S fr v1 v2 c d d' hc hd hd' ne ne' a1 a2 a3 a4 sv sv' nf1 nf2
  have e12 : v1 = v2 := by
    rcases sh with (h|h)|(h|h) <;> subst h
    · exact key y1 z1 z2 hy1 hz1 hz2 n1 n2 ry1 rz1 ry2 rz2 b1 b2
    · exact key y1 z1 y2 hy1 hz1 hy2 n1 (Ne.symm n2) ry1 rz1 rz2 ry2 b1
        (fun e he => by rw [b2 e he]; omega)
    · exact key z1 y1 z2 hz1 hy1 hz2 (Ne.symm n1) n2 rz1 ry1 ry2 rz2 (fun e he => by rw [b1 e he]; omega) b2
    · exact key z1 y1 y2 hz1 hy1 hy2 (Ne.symm n1) (Ne.symm n2) rz1 ry1 rz2 ry2
        (fun e he => by rw [b1 e he]; omega) (fun e he => by rw [b2 e he]; omega)
  refine ⟨e12, ?_⟩
  subst e12
  rw [s1] at s2
  simp only [List.cons.injEq, and_true] at s2
  obtain ⟨rfl, rfl⟩ := s2
  rfl

section
variable {S} {p : Int} (C : Cell88 S a x i j k p)
include C

theorem rv_inj (r1 r2 : Nat) (h1 : r1 < 10) (h2 : r2 < 10) (ne : r1 ≠ r2)
    (e : rv p (S.F - p) a x i j k r1 = rv p (S.F - p) a x i j k r2) :
    decide (5 ≤ r1) ≠ decide (5 ≤ r2) ∧ r1 % 5 ≠ r2 % 5 := by
  unfold rv sideVal at e
  have m1 : r1 % 5 < 5 := Nat.mod_lt _ (by omega)
  have m2 : r2 % 5 < 5 := Nat.mod_lt _ (by omega)
  by_cases l1 : 5 ≤ r1 <;> by_cases l2 : 5 ≤ r2 <;> simp only [l1, l2, decide_true, decide_false,
    ↓reduceIte, Bool.false_eq_true] at e
  · have := atomF_inj S C.fr _ _ m1 m2 (by omega); omega
  · refine ⟨by simp [l1, l2], fun hm => ?_⟩
    rw [hm] at e; exact C.mid (by omega)
  · refine ⟨by simp [l1, l2], fun hm => ?_⟩
    rw [hm] at e; exact C.mid (by omega)
  · have := atomF_inj S C.fr _ _ m1 m2 (by omega); omega

theorem dpPairSem (r1 r2 : Nat) (h1 : r1 < 10) (h2 : r2 < 10) (f1 f2 : List (List Nat))
    (s1 : RowSpec S a x i j k (rv p (S.F - p) a x i j k r1) f1)
    (s2 : RowSpec S a x i j k (rv p (S.F - p) a x i j k r2) f2) : dpPairOK r1 f1 r2 f2 = true := by
  unfold dpPairOK
  by_cases e : r1 = r2
  · simp [e]
  by_cases d1 : isDP f1 = true
  · by_cases d2 : isDP f2 = true
    · by_cases sh : (letters f1).any (fun y => (letters f2).contains y) = true
      · obtain ⟨ev, el⟩ := dpSame S C.fr _ _ f1 f2 s1 s2 d1 d2 sh
        obtain ⟨l, m⟩ := rv_inj C r1 r2 h1 h2 e ev
        have hl : (decide (r1 < 5) != decide (r2 < 5)) = true := by
          by_cases a1 : r1 < 5 <;> by_cases a2 : r2 < 5 <;> simp_all <;> omega
        simp [hl, m, el]
      · simp only [Bool.not_eq_true] at sh; simp only [sh, Bool.not_false, Bool.or_true, Bool.true_or]
    · simp only [Bool.not_eq_true] at d2; simp [d2]
  · simp only [Bool.not_eq_true] at d1; simp [d1]

end

section
variable {S} {p : Int} (C : Cell88 S a x i j k p)
include C

omit C in
theorem rowWordOf (r : Nat) (sw : List Nat) (h : RealW a x i j k (rv p (S.F - p) a x i j k r) sw) :
    ∃ cs, RowWord (atomF a x i j k) p (S.F - p) r sw cs := by
  obtain ⟨A, X, I, J, K, e, hs⟩ := h
  obtain ⟨hl, hp, hsum⟩ := wordSum a x i j k A X I J K
  rw [hs] at hl hp hsum
  refine ⟨coefs A X I J K sw, hl, hp, ?_⟩
  rw [← hsum, ← e]; rfl

theorem row0Coef (sw : List Nat) (hs : sw ∈ [[1]]) (_cs : List Int)
    (h : RealW a x i j k (p + a) sw) : ∃ cs', RowWord (atomF a x i j k) p (S.F - p) 0 sw cs' ∧
      ∀ c ∈ cs', 2 ≤ c := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; subst hs
  obtain ⟨A, X, I, J, K, e, hsupp⟩ := h
  obtain ⟨hl, hp, hsum⟩ := wordSum a x i j k A X I J K
  rw [hsupp] at hl hp hsum
  refine ⟨coefs A X I J K [1], ⟨hl, hp, ?_⟩, ?_⟩
  · rw [← hsum, ← e]; rfl
  · intro c hc
    simp only [coefs, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero,
      List.mem_cons, List.mem_nil_iff, or_false] at hc
    subst hc
    have h1 := hp (X : Int) (by simp [coefs])
    try simp only [coefs, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at h1
    apply Classical.byContradiction; intro hlt
    have X1 : X = 1 := by omega
    have only : ∀ d, d < 5 → bget (posRow A X I J K) d = true → d = 1 := by
      intro d hd hb
      have := (suppFacts _ (posRow_mem A X I J K)).2 d
      rw [hsupp] at this
      simpa using this.mpr ⟨hd, hb⟩
    have ev := pureBits e 1 (by omega) only
    simp only [List.getD_cons_succ, List.getD_cons_zero, X1, atomF] at ev
    apply C.no x a C.fr.hx C.fr.ha
    rw [show x - a = p by omega]; exact C.hp

theorem realSel (h3 : ∀ r, r < 10 → cntT (U5 S a x i j k (rv p (S.F - p) a x i j k r)) ≤ 3) :
    ∃ sel, sel ∈ selsOf (tabOf S a x i j k p (S.F - p)) ∧ validSel sel = true ∧
      ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i j k) p (S.F - p) r sw cs ∧
        (r = 0 → ∀ c ∈ cs, 2 ≤ c) := by
  have spec : ∀ r, r < 10 → ∃ f, RowSpec S a x i j k (rv p (S.F - p) a x i j k r) f := by
    intro r hr
    obtain ⟨hm, hpos⟩ := rv_mem C r
    exact rowFamily S C.fr _ (cnt_U5_pos C _ hm hpos) (h3 r hr) (xRule C _)
  let F : Nat → List (List Nat) := fun r => if h : r < 10 then Classical.choose (spec r h) else []
  have hF : ∀ r (h : r < 10), RowSpec S a x i j k (rv p (S.F - p) a x i j k r) (F r) := by
    intro r h; simp only [F, dif_pos h]; exact Classical.choose_spec (spec r h)
  let sel := [F 0, F 1, F 2, F 3, F 4, F 5, F 6, F 7, F 8, F 9]
  have gd : ∀ r, sel.getD r [] = F r := by
    intro r
    by_cases hr : r < 10
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 by omega)
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · have : F r = [] := by simp only [F, dif_neg hr]
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [sel]; omega)]; rfl
  refine ⟨sel, ?_, ?_, ?_⟩
  · apply prod_mem
    · simp [sel, tabOf]
    · intro r hr
      have hr' : r < 10 := by simpa [tabOf] using hr
      rw [gd r]
      have := (hF r hr').1
      rw [← tabOf_get S p (S.F - p) r hr'] at this
      have e : ((tabOf S a x i j k p (S.F - p)).map fun v => options (supp v)).getD r [] =
          options (supp ((tabOf S a x i j k p (S.F - p)).getD r [])) := by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 by omega)
          with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [e]; exact this
  · unfold validSel
    rw [List.all_eq_true]; intro r1 m1; rw [List.all_eq_true]; intro r2 m2
    have l1 : r1 < 10 := by simp [idx10] at m1; omega
    have l2 : r2 < 10 := by simp [idx10] at m2; omega
    rw [gd, gd]
    exact dpPairSem C r1 r2 l1 l2 _ _ (hF r1 l1) (hF r2 l2)
  · intro r sw hs
    rw [gd] at hs
    by_cases hr : r < 10
    · have rw' := (hF r hr).2.1 sw hs
      by_cases r0 : r = 0
      · subst r0
        have hf := (hF 0 hr).1
        have e0 : U5 S a x i j k (rv p (S.F - p) a x i j k 0) = [false, true, false, false, false] :=
          row0 C
        rw [e0] at hf
        have hm : F 0 = [[1]] := by simpa [supp, suppFrom, options] using hf
        rw [hm] at hs
        obtain ⟨cs, h1, h2⟩ := row0Coef C sw hs [] rw'
        exact ⟨cs, h1, fun _ => h2⟩
      · obtain ⟨cs, h1⟩ := rowWordOf (S := S) (p := p) r sw rw'
        exact ⟨cs, h1, fun h => absurd h r0⟩
    · simp only [F, dif_neg hr] at hs; simp at hs

omit C in
theorem tabForb : TabForb (atomF a x i j k) S.mem p (S.F - p) (tabOf S a x i j k p (S.F - p)) := by
  intro s t u ht hu hb
  have hr : (if s then 5 else 0) + t < 10 := by split <;> omega
  rw [tabOf_get S p (S.F - p) _ hr] at hb
  have hn : ¬ S.Uses (rv p (S.F - p) a x i j k ((if s then 5 else 0) + t)) (atomF a x i j k u) :=
    fun hu' => by rw [(bget_U5 S _ u hu).mpr hu'] at hb; exact Bool.noConfusion hb
  unfold Uses rv at hn
  have e1 : decide (5 ≤ (if s then 5 else 0) + t) = s := by cases s <;> simp <;> omega
  have e2 : ((if s then 5 else 0) + t) % 5 = t := by cases s <;> simp <;> omega
  rw [e1, e2] at hn
  exact hn

end

end P20.Chk
