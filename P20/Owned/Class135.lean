module

public import P20.Owned.Dbl120
public import P20.Owned.Shapes135

@[expose] public section

/-!
# E135C Class135: `rigidPair` from one classification

The same statement as `P20.NS.rigidPair` of `E120A/proofs/Class120.lean`.  The 216 cases are
replaced by `Shapes135.classify`; the four shape theorems of E120A are used unchanged.
-/
namespace P20.NS
noncomputable section
open Classical
open Shapes135
variable {S : NS}

theorem bitNat (A : Prop) : bit A = ((decide A).toNat : Int) := by
  by_cases h : A <;> simp [bit, h]

theorem natBeq (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

/-- Row `y` of the shape `s` has the targets `a,b` in the `p` layer. -/
def okP (s : List (Nat × Nat)) (y a b : Nat) : Bool :=
  !(Nat.beq a b) && (List.range 5).all fun c => target s y c == (Nat.beq c a || Nat.beq c b)

/-- Row `y` of the shape `s` has the targets `a,b` in the reflected layer. -/
def okQ (s : List (Nat × Nat)) (y a b : Nat) : Bool :=
  !(Nat.beq a b) && !(Nat.beq y a) && !(Nat.beq y b) &&
    (List.range 5).all fun c => (Nat.beq c y || target s c y) == !(Nat.beq c a || Nat.beq c b)

/-- **E119R-R**: a non-midpoint colour of a large AS configuration without crossings is never
a complementary Packed pair. -/
theorem rigidPair {l g : List Int} {p : Int} (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p)
    (nm : p + p ≠ S.F) (a : S.Packed g p) (b : S.Packed g (S.F - p)) : False := by
  have hq : S.P (S.F - p) := S.reflect t.asym hp
  have atomG := t.atoms
  have nd := t.nd
  obtain ⟨x0,x1,x2,x3,x4,rfl⟩ := len5 t.len
  obtain ⟨d01,d02,d03,d04,d12,d13,d14,d23,d24,d34⟩ := distinct5 nd
  let X : Nat → Int := fun i => [x0,x1,x2,x3,x4].getD i 0
  have mX : ∀ i, i < 5 → X i ∈ [x0,x1,x2,x3,x4] := by
    intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [X]
  have iX : ∀ i j, i < 5 → j < 5 → X i = X j → i = j := by
    intro i j hi hj e
    match i, hi, j, hj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => rfl
    | 0, _, 1, _ => exact absurd e d01
    | 0, _, 2, _ => exact absurd e d02
    | 0, _, 3, _ => exact absurd e d03
    | 0, _, 4, _ => exact absurd e d04
    | 1, _, 2, _ => exact absurd e d12
    | 1, _, 3, _ => exact absurd e d13
    | 1, _, 4, _ => exact absurd e d14
    | 2, _, 3, _ => exact absurd e d23
    | 2, _, 4, _ => exact absurd e d24
    | 3, _, 4, _ => exact absurd e d34
    | 1, _, 0, _ => exact absurd e.symm d01
    | 2, _, 0, _ => exact absurd e.symm d02
    | 3, _, 0, _ => exact absurd e.symm d03
    | 4, _, 0, _ => exact absurd e.symm d04
    | 2, _, 1, _ => exact absurd e.symm d12
    | 3, _, 1, _ => exact absurd e.symm d13
    | 4, _, 1, _ => exact absurd e.symm d14
    | 3, _, 2, _ => exact absurd e.symm d23
    | 4, _, 2, _ => exact absurd e.symm d24
    | 4, _, 3, _ => exact absurd e.symm d34
  have gX : ∀ z, S.Atom z → ∃ i, i < 5 ∧ z = X i := by
    intro z hz
    have h := (atomG z).mpr hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
    · exact ⟨4, by omega, h⟩
  -- the two layers are complementary off the diagonal
  have opp : ∀ i j, i < 5 → j < 5 →
      (S.Fill (S.F-p) (X j) (X i) ↔ i ≠ j ∧ ¬ S.Fill p (X i) (X j)) := by
    intro i j hi hj
    constructor
    · intro u
      refine ⟨?_, fun w => S.fillOpp t.asym nc hp ((atomG _).mp (mX i hi))
        ((atomG _).mp (mX j hj)) w u⟩
      rintro rfl
      exact S.fillDiag120 hq _ u
    · rintro ⟨n, w⟩
      exact (S.tour120 t nc hp a b (mX i hi) (mX j hj)
        (fun e => n (iX _ _ hj hi e).symm)).resolve_left w
  let B : Nat → Nat → Bool := fun i j => decide (S.Fill p (X i) (X j))
  have diag : ∀ i, i < 5 → B i i = false := fun i _ => decide_eq_false (S.fillDiag120 hp _)
  have row : ∀ i, i < 5 → five (B i) = 2 := by
    intro i hi
    have h := a _ (mX i hi)
    unfold num tot at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bitNat] at h
    show (decide (S.Fill p (X i) x0)).toNat + (decide (S.Fill p (X i) x1)).toNat +
      (decide (S.Fill p (X i) x2)).toNat + (decide (S.Fill p (X i) x3)).toNat +
      (decide (S.Fill p (X i) x4)).toNat = 2
    omega
  have col : ∀ j, j < 5 → five (fun i => B i j) = 2 := by
    intro j hj
    have h := b _ (mX j hj)
    unfold num tot at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bitNat] at h
    have c : ∀ i, i < 5 → (decide (S.Fill (S.F-p) (X j) (X i))).toNat + (B i j).toNat =
        if i = j then 0 else 1 := by
      intro i hi
      by_cases e : i = j
      · subst e
        rw [decide_eq_false (S.fillDiag120 hq _), diag i hi, if_pos rfl]; rfl
      · rw [if_neg e]
        by_cases w : S.Fill p (X i) (X j)
        · rw [decide_eq_false (fun u => ((opp i j hi hj).mp u).2 w), show B i j = true from
            decide_eq_true w]; rfl
        · rw [decide_eq_true ((opp i j hi hj).mpr ⟨e, w⟩), show B i j = false from
            decide_eq_false w]; rfl
    have c0 : (decide (S.Fill (S.F-p) (X j) x0)).toNat + _ = _ := c 0 (by omega)
    have c1 : (decide (S.Fill (S.F-p) (X j) x1)).toNat + _ = _ := c 1 (by omega)
    have c2 : (decide (S.Fill (S.F-p) (X j) x2)).toNat + _ = _ := c 2 (by omega)
    have c3 : (decide (S.Fill (S.F-p) (X j) x3)).toNat + _ = _ := c 3 (by omega)
    have c4 : (decide (S.Fill (S.F-p) (X j) x4)).toNat + _ = _ := c 4 (by omega)
    have sum : (if 0 = j then 0 else 1) + (if 1 = j then 0 else 1) + (if 2 = j then 0 else 1) +
        (if 3 = j then 0 else 1) + (if 4 = j then 0 else 1) = 4 := by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    show (B 0 j).toNat + (B 1 j).toNat + (B 2 j).toNat + (B 3 j).toNat + (B 4 j).toNat = 2
    omega
  obtain ⟨s, hs, v, hv, iso⟩ := classify B diag row col
  let Y : Nat → Int := fun y => X (v.getD y 0)
  have aY : ∀ y, y < 5 → S.Atom (Y y) := fun y hy => (atomG _).mp (mX _ (perm_lt hv hy))
  have iY : ∀ y z, y < 5 → z < 5 → Y y = Y z → y = z := fun y z hy hz e =>
    perm_inj hv hy hz (iX _ _ (perm_lt hv hy) (perm_lt hv hz) e)
  have gY : ∀ z, S.Atom z → ∃ y, y < 5 ∧ z = Y y := by
    intro z hz
    obtain ⟨i, hi, e⟩ := gX z hz
    obtain ⟨y, hy, f⟩ := perm_onto hv hi
    exact ⟨y, hy, by show z = X (v.getD y 0); rw [f, e]⟩
  have eP : ∀ y c, y < 5 → c < 5 → (S.Fill p (Y y) (Y c) ↔ target s y c = true) := by
    intro y c hy hc
    rw [← iso y c hy hc]
    exact (decide_eq_true_iff).symm
  have eQ : ∀ y c, y < 5 → c < 5 → (S.Fill (S.F-p) (Y y) (Y c) ↔ c ≠ y ∧ ¬ target s c y = true) := by
    intro y c hy hc
    rw [← eP c y hc hy]
    refine (opp _ _ (perm_lt hv hc) (perm_lt hv hy)).trans ?_
    exact ⟨fun h => ⟨fun e => h.1 (by rw [e]), h.2⟩, fun h => ⟨fun e => h.1 (perm_inj hv hc hy e), h.2⟩⟩
  have rP : ∀ y a b, y < 5 → a < 5 → b < 5 → okP s y a b = true → S.Row p (Y y) (Y a) (Y b) := by
    intro y a b hy ha hb ok
    simp only [okP, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
    obtain ⟨n, ok⟩ := ok
    have k : ∀ c, c < 5 → (S.Fill p (Y y) (Y c) ↔ c = a ∨ c = b) := by
      intro c hc
      rw [eP y c hy hc, ok c hc, Bool.or_eq_true, natBeq, natBeq]
    refine ⟨(k a ha).mpr (.inl rfl), (k b hb).mpr (.inr rfl), fun e => ?_, ?_⟩
    · rw [iY _ _ ha hb e] at n; simp at n
    · intro x hx u
      obtain ⟨c, hc, rfl⟩ := gY x hx
      exact ((k c hc).mp u).imp (fun e => by rw [e]) (fun e => by rw [e])
  have rQ : ∀ y a b, y < 5 → a < 5 → b < 5 → okQ s y a b = true →
      S.Row (S.F-p) (Y y) (Y a) (Y b) := by
    intro y a b hy ha hb ok
    simp only [okQ, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
    obtain ⟨⟨⟨n, _⟩, _⟩, ok⟩ := ok
    have k : ∀ c, c < 5 → (S.Fill (S.F-p) (Y y) (Y c) ↔ c = a ∨ c = b) := by
      intro c hc
      rw [eQ y c hy hc]
      have o := ok c hc
      rw [Ne, ← natBeq c y, ← natBeq c a, ← natBeq c b]
      revert o
      cases Nat.beq c y <;> cases target s c y <;> cases Nat.beq c a <;> cases Nat.beq c b <;>
        simp
    refine ⟨(k a ha).mpr (.inl rfl), (k b hb).mpr (.inr rfl), fun e => ?_, ?_⟩
    · rw [iY _ _ ha hb e] at n; simp at n
    · intro x hx u
      obtain ⟨c, hc, rfl⟩ := gY x hx
      exact ((k c hc).mp u).imp (fun e => by rw [e]) (fun e => by rw [e])
  have R : S.Rig p (S.F-p) (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) := by
    refine ⟨t.asym, nc, hp, hq, by omega, by omega, ⟨aY 0 (by omega), aY 1 (by omega),
      aY 2 (by omega), aY 3 (by omega), aY 4 (by omega), ?_, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := gY z hz
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4) with e|e|e|e|e <;> subst e <;> simp
    · have n : ∀ y z, y < 5 → z < 5 → y ≠ z → Y y ≠ Y z := fun y z hy hz n e => n (iY y z hy hz e)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨n _ _ (by decide) (by decide) (by decide), n _ _ (by decide) (by decide) (by decide),
        n _ _ (by decide) (by decide) (by decide), n _ _ (by decide) (by decide) (by decide)⟩,
        ⟨n _ _ (by decide) (by decide) (by decide), n _ _ (by decide) (by decide) (by decide),
        n _ _ (by decide) (by decide) (by decide)⟩,
        ⟨n _ _ (by decide) (by decide) (by decide), n _ _ (by decide) (by decide) (by decide)⟩,
        n _ _ (by decide) (by decide) (by decide)⟩
    · exact fun i j hi hj ne => S.tour120 t nc hp a b ((atomG _).mpr hi) ((atomG _).mpr hj)
        (fun e => ne e.symm)
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact R.shapeT
      (rP 0 1 2 (by decide) (by decide) (by decide) (by decide)) (rP 1 2 3 (by decide) (by decide) (by decide) (by decide))
      (rP 2 3 4 (by decide) (by decide) (by decide) (by decide)) (rP 3 4 0 (by decide) (by decide) (by decide) (by decide))
      (rP 4 0 1 (by decide) (by decide) (by decide) (by decide)) (rQ 0 1 2 (by decide) (by decide) (by decide) (by decide))
      (rQ 1 2 3 (by decide) (by decide) (by decide) (by decide)) (rQ 2 3 4 (by decide) (by decide) (by decide) (by decide))
      (rQ 3 4 0 (by decide) (by decide) (by decide) (by decide)) (rQ 4 0 1 (by decide) (by decide) (by decide) (by decide))
  · exact R.shapeC
      (rP 0 4 1 (by decide) (by decide) (by decide) (by decide)) (rP 1 0 2 (by decide) (by decide) (by decide) (by decide))
      (rP 2 1 3 (by decide) (by decide) (by decide) (by decide)) (rP 3 2 4 (by decide) (by decide) (by decide) (by decide))
      (rP 4 3 0 (by decide) (by decide) (by decide) (by decide)) (rQ 0 3 2 (by decide) (by decide) (by decide) (by decide))
      (rQ 1 4 3 (by decide) (by decide) (by decide) (by decide)) (rQ 2 0 4 (by decide) (by decide) (by decide) (by decide))
      (rQ 3 1 0 (by decide) (by decide) (by decide) (by decide)) (rQ 4 2 1 (by decide) (by decide) (by decide) (by decide))
  · exact R.shapeH
      (rP 1 0 2 (by decide) (by decide) (by decide) (by decide)) (rQ 2 0 3 (by decide) (by decide) (by decide) (by decide))
      (rP 3 0 4 (by decide) (by decide) (by decide) (by decide)) (rQ 4 0 1 (by decide) (by decide) (by decide) (by decide))
      (rQ 1 3 2 (by decide) (by decide) (by decide) (by decide)) (rP 2 4 3 (by decide) (by decide) (by decide) (by decide))
      (rQ 3 1 4 (by decide) (by decide) (by decide) (by decide)) (rP 4 2 1 (by decide) (by decide) (by decide) (by decide))
      (rP 0 1 3 (by decide) (by decide) (by decide) (by decide)) (rQ 0 2 4 (by decide) (by decide) (by decide) (by decide))
  · exact R.shapeD
      (rP 0 1 2 (by decide) (by decide) (by decide) (by decide)) (rP 1 0 2 (by decide) (by decide) (by decide) (by decide))
      (rQ 0 2 4 (by decide) (by decide) (by decide) (by decide)) (rQ 1 2 3 (by decide) (by decide) (by decide) (by decide))
      (rP 3 0 4 (by decide) (by decide) (by decide) (by decide)) (rP 4 1 3 (by decide) (by decide) (by decide) (by decide))
      (rP 2 3 4 (by decide) (by decide) (by decide) (by decide)) (rQ 2 3 4 (by decide) (by decide) (by decide) (by decide))
      (rQ 3 0 1 (by decide) (by decide) (by decide) (by decide)) (rQ 4 0 1 (by decide) (by decide) (by decide) (by decide))
  · exact R.swap.shapeD
      (rQ 0 1 2 (by decide) (by decide) (by decide) (by decide)) (rQ 1 0 2 (by decide) (by decide) (by decide) (by decide))
      (rP 0 2 4 (by decide) (by decide) (by decide) (by decide)) (rP 1 2 3 (by decide) (by decide) (by decide) (by decide))
      (rQ 3 0 4 (by decide) (by decide) (by decide) (by decide)) (rQ 4 1 3 (by decide) (by decide) (by decide) (by decide))
      (rQ 2 3 4 (by decide) (by decide) (by decide) (by decide)) (rP 2 3 4 (by decide) (by decide) (by decide) (by decide))
      (rP 3 0 1 (by decide) (by decide) (by decide) (by decide)) (rP 4 0 1 (by decide) (by decide) (by decide) (by decide))
end
end P20.NS
