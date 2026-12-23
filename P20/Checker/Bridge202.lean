module

public import P20.Checker.Builder202
public import P20.Checker.Sound202

@[expose] public section

/-!
# E202N Bridge202: Soundness of `Builder202.checkSingleCase` and `Builder202.checkPairCase`

Connects the pure-`Nat` executable case builders in `Builder202` to genuine minimally
5-generated almost symmetric numerical semigroups via `Sound202` and `Chk202.checkTrace_sound`.
-/

namespace P20.NS
noncomputable section
open Classical
open P20.Chk202
open P20.Builder202

/-! ## 5-bit Mask Algebra Lemmas -/

theorem hasBit_lt5_cases {z : Nat} (hz : z < 5) :
    z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega

private theorem hasBit_bits (b0 b1 b2 b3 b4 : Bool) {z : Nat} (hz : z < 5) :
    hasBit (Nat.add (if b0 then 1 else 0)
            (Nat.add (if b1 then 2 else 0)
            (Nat.add (if b2 then 4 else 0)
            (Nat.add (if b3 then 8 else 0)
                     (if b4 then 16 else 0))))) z =
    match z with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem bits_lt32 (b0 b1 b2 b3 b4 : Bool) :
    Nat.add (if b0 then 1 else 0)
    (Nat.add (if b1 then 2 else 0)
    (Nat.add (if b2 then 4 else 0)
    (Nat.add (if b3 then 8 else 0)
             (if b4 then 16 else 0)))) < 32 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem hasBit_bitOf {z w : Nat} (hz : z < 5) (hw : w < 5) :
    hasBit (bitOf z) w = true ↔ z = w := by
  rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;>
    rcases hasBit_lt5_cases hw with rfl | rfl | rfl | rfl | rfl <;> decide

theorem hasBit_maskOr {a b z : Nat} (hz : z < 5) :
    hasBit (maskOr a b) z = (hasBit a z || hasBit b z) := by
  unfold maskOr
  rw [hasBit_bits _ _ _ _ _ hz]
  rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem hasBit_maskAnd {a b z : Nat} (hz : z < 5) :
    hasBit (maskAnd a b) z = (hasBit a z && hasBit b z) := by
  unfold maskAnd
  rw [hasBit_bits _ _ _ _ _ hz]
  rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem hasBit_maskSub {a b z : Nat} (hz : z < 5) :
    hasBit (maskSub a b) z = (hasBit a z && !(hasBit b z)) := by
  unfold maskSub
  rw [hasBit_bits _ _ _ _ _ hz]
  rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem maskOr_lt32 (a b : Nat) : maskOr a b < 32 := bits_lt32 _ _ _ _ _
theorem maskAnd_lt32 (a b : Nat) : maskAnd a b < 32 := bits_lt32 _ _ _ _ _
theorem maskSub_lt32 (a b : Nat) : maskSub a b < 32 := bits_lt32 _ _ _ _ _

theorem maskSubEq_iff {a b : Nat} :
    maskSubEq a b = true ↔ ∀ z, z < 5 → hasBit a z = true → hasBit b z = true := by
  unfold maskSubEq
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ z hz ha
    rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl
    · simp [ha] at h0; exact h0
    · simp [ha] at h1; exact h1
    · simp [ha] at h2; exact h2
    · simp [ha] at h3; exact h3
    · simp [ha] at h4; exact h4
  · intro h
    have mk : ∀ z, z < 5 → hasBit a z = false ∨ hasBit b z = true := fun z hz => by
      cases ha : hasBit a z
      · exact .inl rfl
      · exact .inr (h z hz ha)
    exact ⟨⟨⟨⟨mk 0 (by omega), mk 1 (by omega)⟩, mk 2 (by omega)⟩, mk 3 (by omega)⟩, mk 4 (by omega)⟩

theorem maskSingle_some {m z : Nat} (h : maskSingle m = some z) :
    z < 5 ∧ m = bitOf z ∧ (∀ w, w < 5 → (hasBit m w = true ↔ w = z)) := by
  unfold maskSingle at h
  split at h <;> (try simp at h) <;>
    (subst h; refine ⟨by omega, rfl, fun w hw => ?_⟩;
     rcases hasBit_lt5_cases hw with rfl | rfl | rfl | rfl | rfl <;> decide)

theorem maskPair_some {m u v : Nat} (h : maskPair m = some (u, v)) :
    u < 5 ∧ v < 5 ∧ u ≠ v ∧ m = maskOr (bitOf u) (bitOf v) ∧
    (∀ w, w < 5 → (hasBit m w = true ↔ w = u ∨ w = v)) := by
  unfold maskPair at h
  split at h <;> (try simp at h) <;>
    (rcases h with ⟨rfl, rfl⟩;
     refine ⟨by omega, by omega, by omega, by decide, fun w hw => ?_⟩;
     rcases hasBit_lt5_cases hw with rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem lt32_all (P : Nat → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31) :
    ∀ n, n < 32 → P n := by
  intro n hn
  match n with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
  | 20 => exact h20 | 21 => exact h21 | 22 => exact h22 | 23 => exact h23
  | 24 => exact h24 | 25 => exact h25 | 26 => exact h26 | 27 => exact h27
  | 28 => exact h28 | 29 => exact h29 | 30 => exact h30 | 31 => exact h31
  | n + 32 => omega

theorem maskPop_eq_one_iff {m : Nat} (hm : m < 32) :
    maskPop m = 1 ↔ ∃ z, z < 5 ∧ maskSingle m = some z := by
  revert hm; revert m
  apply lt32_all <;> simp [maskPop, bNat, hasBit, maskSingle]

theorem maskPop_eq_two_iff {m : Nat} (hm : m < 32) :
    maskPop m = 2 ↔ ∃ u v, maskPair m = some (u, v) := by
  revert hm; revert m
  apply lt32_all <;> simp [maskPop, bNat, hasBit, maskPair]

theorem maskPop_eq_zero_iff {m : Nat} (hm : m < 32) :
    maskPop m = 0 ↔ m = 0 := by
  revert hm; revert m
  apply lt32_all <;> decide

theorem mask_lt32_reconstruct {m : Nat} (hm : m < 32) :
    m = Nat.add (if hasBit m 0 then 1 else 0)
        (Nat.add (if hasBit m 1 then 2 else 0)
        (Nat.add (if hasBit m 2 then 4 else 0)
        (Nat.add (if hasBit m 3 then 8 else 0)
                 (if hasBit m 4 then 16 else 0)))) := by
  revert hm; revert m
  apply lt32_all <;> decide

theorem mask_lt32_ext {a b : Nat} (ha : a < 32) (hb : b < 32)
    (heq : ∀ z, z < 5 → hasBit a z = hasBit b z) : a = b := by
  rw [mask_lt32_reconstruct ha, mask_lt32_reconstruct hb,
      heq 0 (by omega), heq 1 (by omega), heq 2 (by omega), heq 3 (by omega), heq 4 (by omega)]

/-! ## List Update Lemmas for `Builder202` -/

theorem getAt_setAt_self {α : Type} : ∀ (xs : List α) (i : Nat) (v : α),
    i < xs.length → getAt (setAt xs i v) i = some v
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, v, h => getAt_setAt_self xs i v (by simp at h; omega)

theorem getAt_setAt_ne {α : Type} : ∀ (xs : List α) (i j : Nat) (v : α),
    j ≠ i → getAt (setAt xs i v) j = getAt xs j
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, i + 1, j + 1, v, h => getAt_setAt_ne xs i j v (by omega)

theorem length_setAt {α : Type} : ∀ (xs : List α) (i : Nat) (v : α),
    (setAt xs i v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, v => by simp [setAt, length_setAt xs i v]

theorem length_updAt : ∀ (xs : List Nat) (i : Nat) (f : Nat → Nat),
    (updAt xs i f).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, f => by simp [updAt, length_updAt xs i f]

theorem getAtD_updAt_self : ∀ (xs : List Nat) (i : Nat) (f : Nat → Nat) (d : Nat),
    i < xs.length → getAtD (updAt xs i f) i d = f (getAtD xs i d)
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, i + 1, f, d, h => getAtD_updAt_self xs i f d (by simp at h; omega)

theorem getAtD_updAt_ne : ∀ (xs : List Nat) (i j : Nat) (f : Nat → Nat) (d : Nat),
    j ≠ i → getAtD (updAt xs i f) j d = getAtD xs j d
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, _, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _ => rfl
  | _ :: xs, i + 1, j + 1, f, d, h => getAtD_updAt_ne xs i j f d (by omega)

theorem getAt_append_left {α : Type} : ∀ (xs ys : List α) (i : Nat),
    i < xs.length → getAt (xs ++ ys) i = getAt xs i
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h => getAt_append_left xs ys i (by simp at h; omega)

theorem getAt_append_right {α : Type} : ∀ (xs ys : List α) (i : Nat),
    xs.length ≤ i → getAt (xs ++ ys) i = getAt ys (i - xs.length)
  | [], _, _, _ => by simp
  | _ :: _, _, 0, h => by simp at h
  | _ :: xs, ys, i + 1, h => by
    simp only [List.cons_append, getAt, List.length_cons] at h ⊢
    rw [show i + 1 - (xs.length + 1) = i - xs.length by omega]
    exact getAt_append_right xs ys i (by omega)

theorem getAtD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α) (h : i < xs.length) :
    getAtD (xs ++ ys) i d = getAtD xs i d := by
  simp [getAtD, getAt_append_left xs ys i h]

theorem getAtD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α) (h : xs.length ≤ i) :
    getAtD (xs ++ ys) i d = getAtD ys (i - xs.length) d := by
  simp [getAtD, getAt_append_right xs ys i h]

/-! ## Semantic Realization of 1-Colour Systems (`SingleRealized`) -/

def pfOf4 (p q r s : Int) : Nat → Int
  | 0 => p
  | 1 => q
  | 2 => r
  | _ => s

/-- A genuine numerical semigroup `S` realizing a 1-colour table + split + cover + stage. -/
structure SingleRealized (S : NS) (a x i j k p q r s : Int)
    (tab : List Nat) (splitMask : Nat) (words : List (List Nat))
    (stage : Nat) (isMid : Bool) : Prop where
  fr : S.Frame a x i j k
  hp : S.P p
  hq : S.P q
  hpq : p + q = S.F
  hmid : if isMid then p = q else p ≠ q
  hr : S.P r
  hs : S.P s
  hrs : r + s = S.F
  hpa : S.Entry p a x
  hri : S.Entry r i x
  hno : ∀ y w, S.Atom y → S.Atom w → ¬ S.P (y - w)
  htwo : ∀ z, z < 5 → ∀ u h1 v h2 w h3,
    S.Entry u h1 (atomOf a x i j k z) →
    S.Entry v h2 (atomOf a x i j k z) →
    S.Entry w h3 (atomOf a x i j k z) → h1 = h2 ∨ h1 = h3 ∨ h2 = h3
  hrNotPQ : r ≠ p ∧ r ≠ q
  hstageF : stage = 2 → r ≠ s
  htabLen : tab.length = 10
  htabLt : ∀ c, c < 10 → getAtD tab c 0 < 32
  htabExact : ∀ c, c < 10 → ∀ z, z < 5 →
    (hasBit (getAtD tab c 0) z = true ↔
      S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k z))
  hstamp : ∃ y, y < 5 ∧ y ≠ 1 ∧
    (∀ c, c < 10 → ∀ z, maskSingle (getAtD tab c 0) = some z → z = 1 ∨ z = y) ∧
    (∀ u h, S.Entry u h (atomOf a x i j k y) → u = p ∨ u = q)
  hfourCols : ∀ z1 z2, z1 < 5 → z2 < 5 → z1 ≠ z2 →
    (∃ g b, S.Entry g b (atomOf a x i j k z1)) ∨ (∃ g b, S.Entry g b (atomOf a x i j k z2))
  hwordsLen : words.length = 10
  hwordsReal : ∀ c, c < 10 → ∀ w ∈ getAtD words c [],
    w < 32 ∧ ∃ lst : List Int,
      S.Z (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) lst ∧
      (∀ z, z < 5 → (hasBit w z = true ↔ atomOf a x i j k z ∈ lst))
  hsplitReal : ∀ c, c < 10 → hasBit10 splitMask c = true →
    ∃ u v, maskPair (getAtD tab c 0) = some (u, v) ∧
      ∀ lst : List Int, S.Z (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) lst →
        (∀ t ∈ lst, t = atomOf a x i j k u) ∨ (∀ t ∈ lst, t = atomOf a x i j k v)
  hpureNoMix : ∀ c, c < 10 → ∀ w ∈ getAtD words c [],
    maskPop w = 1 → ¬ (stage = 0 ∧ maskPop (getAtD tab c 0) = 3) →
    ∀ z, z < 5 → w = bitOf z →
      ∀ lst : List Int, S.Z (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) lst →
        atomOf a x i j k z ∈ lst → ∀ t ∈ lst, t = atomOf a x i j k z

theorem SingleRealized.pfP {S : NS} {a x i j k p q r s : Int}
    {tab : List Nat} {splitMask : Nat} {words : List (List Nat)} {stage : Nat} {isMid : Bool}
    (R : SingleRealized S a x i j k p q r s tab splitMask words stage isMid)
    (t : Nat) : S.P (pfOf4 p q r s t) := by
  cases t with
  | zero => exact R.hp
  | succ t =>
    cases t with
    | zero => exact R.hq
    | succ t =>
      cases t with
      | zero => exact R.hr
      | succ _ => exact R.hs

theorem SingleRealized.edgeEq {S : NS} {a x i j k p q r s : Int}
    {tab : List Nat} {splitMask : Nat} {words : List (List Nat)} {stage : Nat} {isMid : Bool}
    (R : SingleRealized S a x i j k p q r s tab splitMask words stage isMid) :
    p + a = r + i ∧ q + i = s + a := by
  have h1 := S.sameColumn R.fr.hx R.hpa R.hri
  exact ⟨h1, by have := R.hpq; have := R.hrs; omega⟩

/-- Support bounds invariant for 20-cell `(lo, hi)` lists. -/
def Support20OK (S : NS) (a x i j k p q r s : Int) (lo hi : List Nat) : Prop :=
  lo.length = 20 ∧ hi.length = 20 ∧
  (∀ c, c < 20 → getAtD lo c 0 < 32 ∧ getAtD hi c 0 < 32) ∧
  (∀ c, c < 20 → ∀ z, z < 5 → hasBit (getAtD lo c 0) z = true →
    S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k z)) ∧
  (∀ c, c < 20 → ∀ z, z < 5 →
    S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k z) →
    hasBit (getAtD hi c 0) z = true)

theorem computeSupport20_sound {S : NS} {a x i j k p q r s : Int}
    {tab : List Nat} {splitMask : Nat} {words : List (List Nat)} {stage : Nat} {isMid : Bool}
    (R : SingleRealized S a x i j k p q r s tab splitMask words stage isMid) :
    let lh := computeSupport20 tab words (Nat.beq stage 0)
    Support20OK S a x i j k p q r s lh.1 lh.2 := by
  obtain ⟨hpar, hqis⟩ := R.edgeEq
  -- Helper: updating lo[idx] by ORing valid uses preserves Support20OK
  have updLo : ∀ lo hi idx addM, Support20OK S a x i j k p q r s lo hi → idx < 20 →
      (∀ z, z < 5 → hasBit addM z = true →
        S.Uses (pfOf4 p q r s (idx / 5) + atomOf a x i j k (idx % 5)) (atomOf a x i j k z)) →
      Support20OK S a x i j k p q r s (updAt lo idx (fun m => maskOr m addM)) hi := by
    intro lo hi idx addM ⟨hl, hh, hlt, hlo, hhi⟩ hidx hadd
    refine ⟨by rw [length_updAt, hl], hh, ?_, ?_, hhi⟩
    · intro c hc
      by_cases hci : c = idx
      · subst hci; rw [getAtD_updAt_self _ _ _ _ (by omega)]; exact ⟨maskOr_lt32 _ _, (hlt c hc).2⟩
      · rw [getAtD_updAt_ne _ _ _ _ _ hci]; exact hlt c hc
    · intro c hc z hz hb
      by_cases hci : c = idx
      · subst hci
        rw [getAtD_updAt_self _ _ _ _ (by omega), hasBit_maskOr hz, Bool.or_eq_true] at hb
        rcases hb with h1 | h2
        · exact hlo c hc z hz h1
        · exact hadd z hz h2
      · rw [getAtD_updAt_ne _ _ _ _ _ hci] at hb
        exact hlo c hc z hz hb
  -- Helper: updating hi[idx] by subtracting a non-used atom preserves Support20OK
  have updHiSub : ∀ lo hi idx subZ, Support20OK S a x i j k p q r s lo hi → idx < 20 → subZ < 5 →
      ¬ S.Uses (pfOf4 p q r s (idx / 5) + atomOf a x i j k (idx % 5)) (atomOf a x i j k subZ) →
      Support20OK S a x i j k p q r s lo (updAt hi idx (fun m => maskSub m (bitOf subZ))) := by
    intro lo hi idx subZ ⟨hl, hh, hlt, hlo, hhi⟩ hidx hsz hnot
    refine ⟨hl, by rw [length_updAt, hh], ?_, hlo, ?_⟩
    · intro c hc
      by_cases hci : c = idx
      · subst hci; rw [getAtD_updAt_self _ _ _ _ (by omega)]; exact ⟨(hlt c hc).1, maskSub_lt32 _ _⟩
      · rw [getAtD_updAt_ne _ _ _ _ _ hci]; exact hlt c hc
    · intro c hc z hz hu
      by_cases hci : c = idx
      · subst hci
        rw [getAtD_updAt_self _ _ _ _ (by omega), hasBit_maskSub hz, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨hhi c hc z hz hu, ?_⟩
        cases hb : hasBit (bitOf subZ) z
        · rfl
        · exfalso; have := (hasBit_bitOf hsz hz).mp hb; subst this; exact hnot hu
      · rw [getAtD_updAt_ne _ _ _ _ _ hci]
        exact hhi c hc z hz hu
  -- Helper: updating hi[idx] by ANDing a valid upper bound preserves Support20OK
  have updHiAnd : ∀ lo hi idx m2, Support20OK S a x i j k p q r s lo hi → idx < 20 →
      (∀ z, z < 5 → S.Uses (pfOf4 p q r s (idx / 5) + atomOf a x i j k (idx % 5)) (atomOf a x i j k z) →
        hasBit m2 z = true) →
      Support20OK S a x i j k p q r s lo (updAt hi idx (fun m => maskAnd m m2)) := by
    intro lo hi idx m2 ⟨hl, hh, hlt, hlo, hhi⟩ hidx hm2
    refine ⟨hl, by rw [length_updAt, hh], ?_, hlo, ?_⟩
    · intro c hc
      by_cases hci : c = idx
      · subst hci; rw [getAtD_updAt_self _ _ _ _ (by omega)]; exact ⟨(hlt c hc).1, maskAnd_lt32 _ _⟩
      · rw [getAtD_updAt_ne _ _ _ _ _ hci]; exact hlt c hc
    · intro c hc z hz hu
      by_cases hci : c = idx
      · subst hci
        rw [getAtD_updAt_self _ _ _ _ (by omega), hasBit_maskAnd hz, Bool.and_eq_true]
        exact ⟨hhi c hc z hz hu, hm2 z hz hu⟩
      · rw [getAtD_updAt_ne _ _ _ _ _ hci]
        exact hhi c hc z hz hu
  -- Step 0: Initial (lo0, hi0)
  have htabLen := R.htabLen
  have h0 : Support20OK S a x i j k p q r s
      (tab ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      (tab ++ [30, 29, 27, 23, 15, 30, 29, 27, 23, 15]) := by
    refine ⟨by simp [htabLen], by simp [htabLen], ?_, ?_, ?_⟩
    · intro c hc
      by_cases hlt10 : c < 10
      · rw [getAtD_append_left _ _ _ _ (by omega), getAtD_append_left _ _ _ _ (by omega)]
        exact ⟨R.htabLt c hlt10, R.htabLt c hlt10⟩
      · rw [getAtD_append_right _ _ _ _ (by omega), getAtD_append_right _ _ _ _ (by omega), htabLen]
        have : c - 10 = 0 ∨ c - 10 = 1 ∨ c - 10 = 2 ∨ c - 10 = 3 ∨ c - 10 = 4 ∨
               c - 10 = 5 ∨ c - 10 = 6 ∨ c - 10 = 7 ∨ c - 10 = 8 ∨ c - 10 = 9 := by omega
        rcases this with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    · intro c hc z hz hb
      by_cases hlt10 : c < 10
      · rw [getAtD_append_left _ _ _ _ (by omega)] at hb
        exact (R.htabExact c hlt10 z hz).mp hb
      · rw [getAtD_append_right _ _ _ _ (by omega), htabLen] at hb
        have : c - 10 = 0 ∨ c - 10 = 1 ∨ c - 10 = 2 ∨ c - 10 = 3 ∨ c - 10 = 4 ∨
               c - 10 = 5 ∨ c - 10 = 6 ∨ c - 10 = 7 ∨ c - 10 = 8 ∨ c - 10 = 9 := by omega
        rcases this with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hb <;>
          rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> simp [getAtD, getAt, hasBit] at hb
    · intro c hc z hz hu
      by_cases hlt10 : c < 10
      · rw [getAtD_append_left _ _ _ _ (by omega)]
        exact (R.htabExact c hlt10 z hz).mpr hu
      · rw [getAtD_append_right _ _ _ _ (by omega), htabLen]
        have hne : z ≠ c % 5 := fun heq => by
          subst heq; exact S.noLoop (R.pfP (c / 5)).1 _ hu
        have : c - 10 = 0 ∨ c - 10 = 1 ∨ c - 10 = 2 ∨ c - 10 = 3 ∨ c - 10 = 4 ∨
               c - 10 = 5 ∨ c - 10 = 6 ∨ c - 10 = 7 ∨ c - 10 = 8 ∨ c - 10 = 9 := by omega
        rcases this with h | h | h | h | h | h | h | h | h | h
        all_goals
          have hcmod : c % 5 = (c - 10) % 5 := by omega
          rw [h] at hcmod ⊢
          rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;>
            first | decide | omega
  -- Helper: foldl invariant
  have foldl_inv : ∀ {α β : Type} (P : β → Prop) (f : β → α → β) (xs : List α) (init : β),
      P init → (∀ b a, P b → a ∈ xs → P (f b a)) → P (xs.foldl f init) := by
    intro α β P f xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons a as ih =>
      intro init hi hstep
      exact ih (f init a) (hstep init a hi (by simp)) (fun b x hb hx => hstep b x hb (by simp [hx]))
  -- Unfold computeSupport20 and prove each of the 3 phases
  unfold computeSupport20
  dsimp only
  -- Phase 1: transfer foldl over List.range 10
  let step1 : (List Nat × List Nat) → Nat → (List Nat × List Nat) := fun st c =>
    let w := getAtD tab c 0
    let src := if Nat.ble c 4 then 2 else 0
    let dst := if Nat.ble c 4 then 0 else 2
    let dstIdx := Nat.add c 10
    let hi' := if !(hasBit w src) then updAt st.2 dstIdx (fun m => maskSub m (bitOf dst)) else st.2
    let lo' := (getAtD words c []).foldl (fun acc pos =>
      if hasBit pos src then
        let add1 := maskOr (bitOf dst) (maskSub pos (bitOf src))
        let add2 := if Nat.beq (maskPop pos) 1 && !(Nat.beq stage 0 && Nat.beq (maskPop w) 3)
                    then maskOr add1 (bitOf src) else add1
        updAt acc dstIdx (fun m => maskOr m add2)
      else acc) st.1
    (lo', hi')
  let res1 := (List.range 10).foldl step1
    (tab ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], tab ++ [30, 29, 27, 23, 15, 30, 29, 27, 23, 15])
  have h1 : Support20OK S a x i j k p q r s res1.1 res1.2 := by
    refine foldl_inv (fun st => Support20OK S a x i j k p q r s st.1 st.2) step1 (List.range 10)
      (tab ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], tab ++ [30, 29, 27, 23, 15, 30, 29, 27, 23, 15]) h0 ?_
    intro st c hst hcMem
    have hc10 : c < 10 := List.mem_range.mp hcMem
    simp only [step1]
    let w := getAtD tab c 0
    let src := if Nat.ble c 4 then 2 else 0
    let dst := if Nat.ble c 4 then 0 else 2
    have hsrcLt : src < 5 := by simp only [src]; split <;> omega
    have hdstLt : dst < 5 := by simp only [dst]; split <;> omega
    have heqTr : pfOf4 p q r s (c / 5) + atomOf a x i j k dst =
                 pfOf4 p q r s ((c + 10) / 5) + atomOf a x i j k src := by
      by_cases h4 : c ≤ 4
      · have hble : Nat.ble c 4 = true := Nat.ble_eq.mpr h4
        have hdiv1 : c / 5 = 0 := by omega
        have hdiv2 : (c + 10) / 5 = 2 := by omega
        simp only [src, dst, hble, ↓reduceIte, hdiv1, hdiv2, pfOf4, atomOf]; exact hpar
      · have hble : Nat.ble c 4 = false := by
          cases hb : Nat.ble c 4
          · rfl
          · have := Nat.le_of_ble_eq_true hb; omega
        have hdiv1 : c / 5 = 1 := by omega
        have hdiv2 : (c + 10) / 5 = 3 := by omega
        simp only [src, dst, hble, Bool.false_eq_true, ↓reduceIte, hdiv1, hdiv2, pfOf4, atomOf]; exact hqis
    have hmod : (c + 10) % 5 = c % 5 := by omega
    -- First update hi'
    have hst1 : Support20OK S a x i j k p q r s st.1
        (if !(hasBit w src) then updAt st.2 (Nat.add c 10) (fun m => maskSub m (bitOf dst)) else st.2) := by
      cases hbw : hasBit w src
      · simp only [Bool.not_false, ↓reduceIte]
        apply updHiSub st.1 st.2 (Nat.add c 10) dst hst (by simp [Nat.add_comm]; omega) hdstLt
        intro hu
        have htr : S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k src) := by
          rw [Nat.add_eq, hmod] at hu
          exact (transfer_uses_iff202 (S := S) (h := atomOf a x i j k (c % 5)) heqTr).mpr hu
        have hb := (R.htabExact c hc10 src hsrcLt).mpr htr
        simp [w, hbw] at hb
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hst
    -- Next foldl over words[c] updating lo'
    apply foldl_inv (fun acc => Support20OK S a x i j k p q r s acc _) _ (getAtD words c []) st.1 hst1
    intro acc pos hacc hposMem
    cases hps : hasBit pos src
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hacc
    · simp only [↓reduceIte]
      apply updLo acc _ (Nat.add c 10) _ hacc (by simp [Nat.add_comm]; omega)
      obtain ⟨hposLt, lst, hZ, hlstIff⟩ := R.hwordsReal c hc10 pos hposMem
      have hsrcIn : atomOf a x i j k src ∈ lst := (hlstIff src hsrcLt).mp hps
      obtain ⟨hcnn, hveq, _⟩ := word_to_vec202 R.fr hZ
      have permSum : ∀ {l1 l2 : List Int}, l1.Perm l2 → l1.sum = l2.sum := by
        intro l1 l2 hp
        induction hp with
        | nil => rfl
        | cons x _ ih => simp [List.sum_cons, ih]
        | swap x y l => simp [List.sum_cons]; omega
        | trans _ _ ih1 ih2 => omega
      have hdstUse : S.Uses (pfOf4 p q r s ((c + 10) / 5) + atomOf a x i j k ((c + 10) % 5))
          (atomOf a x i j k dst) := by
        rw [hmod]
        apply (transfer_uses_iff202 (S := S) (h := atomOf a x i j k (c % 5)) heqTr).mp
        unfold Uses
        have hmemE : S.mem (lst.erase (atomOf a x i j k src)).sum :=
          S.sumMem _ (fun u hu => hZ.1 u (List.mem_of_mem_erase hu))
        have hsm := permSum (List.perm_cons_erase hsrcIn)
        simp only [List.sum_cons] at hsm
        exact S.via hmemE (by have := hZ.2; omega)
      intro z hz haddB
      rw [Nat.add_eq]
      have hsubUse : ∀ t, t < 5 → hasBit (maskSub pos (bitOf src)) t = true →
          S.Uses (pfOf4 p q r s ((c + 10) / 5) + atomOf a x i j k ((c + 10) % 5)) (atomOf a x i j k t) := by
        intro t ht htb
        rw [hasBit_maskSub ht, Bool.and_eq_true, Bool.not_eq_true'] at htb
        have hne : t ≠ src := fun e => by subst e; rw [(hasBit_bitOf hsrcLt hsrcLt).mpr rfl] at htb; simp at htb
        have htIn : atomOf a x i j k t ∈ lst := (hlstIff t ht).mp htb.1
        have haNe : atomOf a x i j k t ≠ atomOf a x i j k src := fun e => hne (atomOf_inj R.fr ht hsrcLt e)
        have htInE : atomOf a x i j k t ∈ lst.erase (atomOf a x i j k src) :=
          (List.mem_erase_of_ne haNe).mpr htIn
        let lst2 := (lst.erase (atomOf a x i j k src)).erase (atomOf a x i j k t)
        have hmem2 : S.mem lst2.sum := S.sumMem lst2 (fun u hu => hZ.1 u (List.mem_of_mem_erase (List.mem_of_mem_erase hu)))
        have hsum2 : lst.sum = atomOf a x i j k src + atomOf a x i j k t + lst2.sum := by
          have p1 := permSum (List.perm_cons_erase hsrcIn)
          have p2 := permSum (List.perm_cons_erase htInE)
          simp only [List.sum_cons] at p1 p2
          change lst.sum = atomOf a x i j k src + atomOf a x i j k t +
            ((lst.erase (atomOf a x i j k src)).erase (atomOf a x i j k t)).sum
          omega
        have hadst := (atomOf_atom R.fr dst hdstLt).1
        rw [hmod]
        unfold Uses
        exact S.via (S.add hadst hmem2) (by have := hZ.2; omega)
      cases hcond : (Nat.beq (maskPop pos) 1 && !(Nat.beq stage 0 && Nat.beq (maskPop (getAtD tab c 0)) 3))
      · rw [hcond] at haddB
        simp only [Bool.false_eq_true, ↓reduceIte, hasBit_maskOr hz, Bool.or_eq_true] at haddB
        rcases haddB with hb1 | hb2
        · have := (hasBit_bitOf hdstLt hz).mp hb1; subst this; exact hdstUse
        · exact hsubUse z hz hb2
      · rw [hcond] at haddB
        simp only [↓reduceIte, hasBit_maskOr hz, Bool.or_eq_true] at haddB
        rcases haddB with (hb1 | hb2) | hb3
        · have := (hasBit_bitOf hdstLt hz).mp hb1; subst this; exact hdstUse
        · exact hsubUse z hz hb2
        · have := (hasBit_bitOf hsrcLt hz).mp hb3; subst this
          simp only [Bool.and_eq_true] at hcond
          have hpop1 : maskPop pos = 1 := Nat.eq_of_beq_eq_true hcond.1
          obtain ⟨z0, hz0, hsg0⟩ := (maskPop_eq_one_iff hposLt).mp hpop1
          obtain ⟨_, hposEq, hall0⟩ := maskSingle_some hsg0
          have hz0eq : z0 = src := ((hall0 src hsrcLt).mp hps).symm
          subst hz0eq
          have honly : ∀ t, t < 5 → t ≠ src → (lst.count (atomOf a x i j k t) : Int) = 0 := by
            intro t ht hne
            have hnotIn : atomOf a x i j k t ∉ lst := fun hin =>
              hne ((hall0 t ht).mp ((hlstIff t ht).mpr hin))
            have := List.count_eq_zero.mpr hnotIn; omega
          have hvalPure : pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5) =
              (lst.count (atomOf a x i j k src) : Int) * atomOf a x i j k src := by
            dsimp only at hveq
            have h0 := honly 0 (by omega); have h1 := honly 1 (by omega)
            have h2 := honly 2 (by omega); have h3 := honly 3 (by omega); have h4 := honly 4 (by omega)
            rcases hasBit_lt5_cases hsrcLt with hs0 | hs0 | hs0 | hs0 | hs0
            · rw [hs0] at h1 h2 h3 h4 ⊢; simp [atomOf] at h1 h2 h3 h4 hveq ⊢; rw [h1, h2, h3, h4] at hveq; simp at hveq; exact hveq
            · rw [hs0] at h0 h2 h3 h4 ⊢; simp [atomOf] at h0 h2 h3 h4 hveq ⊢; rw [h0, h2, h3, h4] at hveq; simp at hveq; exact hveq
            · rw [hs0] at h0 h1 h3 h4 ⊢; simp [atomOf] at h0 h1 h3 h4 hveq ⊢; rw [h0, h1, h3, h4] at hveq; simp at hveq; exact hveq
            · rw [hs0] at h0 h1 h2 h4 ⊢; simp [atomOf] at h0 h1 h2 h4 hveq ⊢; rw [h0, h1, h2, h4] at hveq; simp at hveq; exact hveq
            · rw [hs0] at h0 h1 h2 h3 ⊢; simp [atomOf] at h0 h1 h2 h3 hveq ⊢; rw [h0, h1, h2, h3] at hveq; simp at hveq; exact hveq
          have hge2 := pure_word_ge_two202 R.hno (R.pfP (c / 5)) (atomOf_atom R.fr (c % 5) (by omega))
            (atomOf_atom R.fr src hsrcLt) (hcnn src hsrcLt) hvalPure
          dsimp only at hge2
          have hrem : S.mem (((lst.count (atomOf a x i j k src) : Int) - 2) * atomOf a x i j k src) := by
            rw [show ((lst.count (atomOf a x i j k src) : Int) - 2) * atomOf a x i j k src =
                mult (atomOf a x i j k src) ((lst.count (atomOf a x i j k src) : Int) - 2).toNat by
              rw [multValue, show (((lst.count (atomOf a x i j k src) : Int) - 2).toNat : Int) =
                (lst.count (atomOf a x i j k src) : Int) - 2 by omega]]
            exact S.mult_mem (atomOf_atom R.fr src hsrcLt).1 _
          rw [hmod]; unfold Uses
          exact S.via (S.add (atomOf_atom R.fr dst hdstLt).1 hrem)
            (by simp only [Int.sub_mul] at *; omega)
  -- Phase 2: equalities c=12 == 0 (r+i = p+a) and c=15 == 7 (s+a = q+i)
  let lo2 := updAt (updAt res1.1 12 (fun m => maskOr m (getAtD res1.1 0 0))) 15 (fun m => maskOr m (getAtD res1.1 7 0))
  let hi2 := updAt (updAt res1.2 12 (fun m => maskAnd m (getAtD res1.2 0 0))) 15 (fun m => maskAnd m (getAtD res1.2 7 0))
  have h2 : Support20OK S a x i j k p q r s lo2 hi2 := by
    have h2a := updLo _ _ 12 _ h1 (by omega) (fun z hz hb => by
      have hu := h1.2.2.2.1 0 (by omega) z hz hb
      simp only [pfOf4, atomOf] at hu ⊢; rw [← hpar]; exact hu)
    have h2b := updLo _ _ 15 _ h2a (by omega) (fun z hz hb => by
      have hu := h1.2.2.2.1 7 (by omega) z hz hb
      simp only [pfOf4, atomOf] at hu ⊢; show S.Uses (s + a) _; rw [← hqis]; exact hu)
    have h2c := updHiAnd _ _ 12 _ h2b (by omega) (fun z hz hu => by
      apply h1.2.2.2.2 0 (by omega) z hz
      simp only [pfOf4, atomOf] at hu ⊢; rw [hpar]; exact hu)
    exact updHiAnd _ _ 15 _ h2c (by omega) (fun z hz hu => by
      apply h1.2.2.2.2 7 (by omega) z hz
      simp only [pfOf4, atomOf] at hu ⊢; rw [hqis]; exact hu)
  -- Phase 3: NoCross reflection across layers 2 <-> 3
  refine foldl_inv (fun hiAcc => Support20OK S a x i j k p q r s lo2 hiAcc) _ (List.range 10) hi2 h2 ?_
  intro hiAcc idx hhiAcc hidxMem
  have hidx10 : idx < 10 := List.mem_range.mp hidxMem
  let c := Nat.add 10 idx
  have hc20 : c < 20 := by simp only [c, Nat.add_eq]; omega
  let oppBase := if Nat.ble c 14 then 15 else 10
  have stepZ : ∀ (acc : List Nat) (z : Nat), Support20OK S a x i j k p q r s lo2 acc → z < 5 →
      Support20OK S a x i j k p q r s lo2
        (if hasBit (getAtD lo2 c 0) z then updAt acc (Nat.add oppBase z) (fun m => maskSub m (bitOf (Nat.mod c 5))) else acc) := by
    intro acc z hacc hz
    cases hbz : hasBit (getAtD lo2 c 0) z
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hacc
    · simp only [↓reduceIte]
      have hu := h2.2.2.2.1 c hc20 z hz hbz
      have hoppLt : Nat.add oppBase z < 20 := by simp only [oppBase]; split <;> simp [Nat.add_eq] <;> omega
      have hmod5 : Nat.mod c 5 < 5 := by change c % 5 < 5; omega
      apply updHiSub lo2 acc (Nat.add oppBase z) (Nat.mod c 5) hacc hoppLt hmod5
      have hpair : pfOf4 p q r s (c / 5) + pfOf4 p q r s ((Nat.add oppBase z) / 5) = S.F := by
        by_cases h14 : c ≤ 14
        · have hb : Nat.ble c 14 = true := Nat.ble_eq.mpr h14
          have d1 : c / 5 = 2 := by simp only [c, Nat.add_eq] at h14 ⊢; omega
          have d2 : (Nat.add oppBase z) / 5 = 3 := by simp only [oppBase, hb, ↓reduceIte, Nat.add_eq]; omega
          rw [d1, d2]; simp only [pfOf4]; exact R.hrs
        · have hb : Nat.ble c 14 = false := by
            cases b : Nat.ble c 14
            · rfl
            · have := Nat.le_of_ble_eq_true b; omega
          have d1 : c / 5 = 3 := by simp only [c, Nat.add_eq] at h14 ⊢; omega
          have d2 : (Nat.add oppBase z) / 5 = 2 := by simp only [oppBase, hb, Bool.false_eq_true, ↓reduceIte, Nat.add_eq]; omega
          rw [d1, d2]; simp only [pfOf4]; have := R.hrs; omega
      have hmodOpp : (Nat.add oppBase z) % 5 = z := by
        simp only [oppBase]; split <;> simp [Nat.add_eq] <;> omega
      rw [hmodOpp]
      exact nocross_uses202 hpair hu
  exact stepZ _ 4 (stepZ _ 3 (stepZ _ 2 (stepZ _ 1 (stepZ hiAcc 0 hhiAcc (by omega)) (by omega)) (by omega)) (by omega)) (by omega)

/-! ## Soundness of `supportBad` and `computeSupport20` prefix preservation -/

private theorem computeSupport20_hi_prefix (tab : List Nat) (words : List (List Nat)) (broad : Bool)
    (htabLen : tab.length = 10) :
    ∀ c, c < 10 → getAtD (computeSupport20 tab words broad).2 c 0 = getAtD tab c 0 := by
  intro c hc
  unfold computeSupport20
  dsimp only
  have foldl_pres : ∀ {α β : Type} (P : β → Prop) (f : β → α → β) (xs : List α) (init : β),
      P init → (∀ b a, P b → a ∈ xs → P (f b a)) → P (xs.foldl f init) := by
    intro α β P f xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons a as ih =>
      intro init hi hstep
      exact ih (f init a) (hstep init a hi (by simp)) (fun b x hb hx => hstep b x hb (by simp [hx]))
  have h0 : getAtD (tab ++ [30, 29, 27, 23, 15, 30, 29, 27, 23, 15]) c 0 = getAtD tab c 0 :=
    getAtD_append_left _ _ _ _ (by omega)
  let step1 : (List Nat × List Nat) → Nat → (List Nat × List Nat) := fun st k =>
    let w := getAtD tab k 0
    let src := if Nat.ble k 4 then 2 else 0
    let dst := if Nat.ble k 4 then 0 else 2
    let dstIdx := Nat.add k 10
    let hi' := if !(hasBit w src) then updAt st.2 dstIdx (fun m => maskSub m (bitOf dst)) else st.2
    let lo' := (getAtD words k []).foldl (fun acc pos =>
      if hasBit pos src then
        let add1 := maskOr (bitOf dst) (maskSub pos (bitOf src))
        let add2 := if Nat.beq (maskPop pos) 1 && !(broad && Nat.beq (maskPop w) 3)
                    then maskOr add1 (bitOf src) else add1
        updAt acc dstIdx (fun m => maskOr m add2)
      else acc) st.1
    (lo', hi')
  let res1 := (List.range 10).foldl step1
    (tab ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], tab ++ [30, 29, 27, 23, 15, 30, 29, 27, 23, 15])
  have h1 : getAtD res1.2 c 0 = getAtD tab c 0 := by
    refine foldl_pres (fun st => getAtD st.2 c 0 = getAtD tab c 0) step1 (List.range 10)
      (tab ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], tab ++ [30, 29, 27, 23, 15, 30, 29, 27, 23, 15]) h0 ?_
    intro st k hst _
    simp only [step1]
    by_cases hb : (!(hasBit (getAtD tab k 0) (if Nat.ble k 4 then 2 else 0))) = true
    · simp only [hb, ↓reduceIte]
      rw [getAtD_updAt_ne _ _ _ _ _ (by simp only [Nat.add_eq]; omega)]; exact hst
    · simp only [hb, ↓reduceIte]; exact hst
  let lo2 := updAt (updAt res1.1 12 (fun m => maskOr m (getAtD res1.1 0 0))) 15 (fun m => maskOr m (getAtD res1.1 7 0))
  let hi2 := updAt (updAt res1.2 12 (fun m => maskAnd m (getAtD res1.2 0 0))) 15 (fun m => maskAnd m (getAtD res1.2 7 0))
  have h2 : getAtD hi2 c 0 = getAtD tab c 0 := by
    simp only [hi2]
    rw [getAtD_updAt_ne _ _ _ _ _ (by omega), getAtD_updAt_ne _ _ _ _ _ (by omega)]; exact h1
  refine foldl_pres (fun acc => getAtD acc c 0 = getAtD tab c 0) _ (List.range 10) hi2 h2 ?_
  intro acc k hacc _
  have stepZ : ∀ (a : List Nat) (z : Nat), getAtD a c 0 = getAtD tab c 0 →
      getAtD (if hasBit (getAtD lo2 (Nat.add 10 k) 0) z
              then updAt a (Nat.add (if Nat.ble (Nat.add 10 k) 14 then 15 else 10) z)
                     (fun m => maskSub m (bitOf (Nat.mod (Nat.add 10 k) 5)))
              else a) c 0 = getAtD tab c 0 := by
    intro a z ha
    by_cases hbz : hasBit (getAtD lo2 (Nat.add 10 k) 0) z = true
    · simp only [hbz, ↓reduceIte]
      rw [getAtD_updAt_ne _ _ _ _ _ (by split <;> simp [Nat.add_eq] <;> omega)]; exact ha
    · simp only [hbz, ↓reduceIte]; exact ha
  exact stepZ _ 4 (stepZ _ 3 (stepZ _ 2 (stepZ _ 1 (stepZ acc 0 hacc))))

theorem exists_atom_uses202 {S : NS} {a x i j k p h : Int}
    (fr : S.Frame a x i j k) (hp : S.P p) (hh : S.Atom h) :
    ∃ z, z < 5 ∧ S.Uses (p + h) (atomOf a x i j k z) := by
  have hmem : S.mem (p + h) := hp.1.2 h hh.1 hh.2.1
  have hpos : 0 < p + h := by have := S.pfPositive hp.1; have := hh.2.1; omega
  obtain ⟨lst, hZ⟩ := S.factor hmem
  cases hlst : lst with
  | nil =>
    have := hZ.2; rw [hlst] at this; simp at this; omega
  | cons u us =>
    have huA : S.Atom u := hZ.1 u (by rw [hlst]; simp)
    obtain ⟨z, hz, hzeq⟩ := atomOf_surj fr huA
    have hus : S.mem us.sum := S.sumMem us (fun t ht => hZ.1 t (by rw [hlst]; simp [ht]))
    refine ⟨z, hz, ?_⟩
    unfold Uses
    have hsum := hZ.2; rw [hlst, List.sum_cons] at hsum
    exact S.via hus (by rw [hzeq]; omega)

private theorem uses_of_factor202 {S : NS} {v u : Int} {lst : List Int}
    (hZ : S.Z v lst) (hin : u ∈ lst) : S.Uses v u := by
  have permSum : ∀ {l1 l2 : List Int}, l1.Perm l2 → l1.sum = l2.sum := by
    intro l1 l2 hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [List.sum_cons, ih]
    | swap x y l => simp [List.sum_cons]; omega
    | trans _ _ ih1 ih2 => omega
  have hmem : S.mem (lst.erase u).sum := S.sumMem _ (fun t ht => hZ.1 t (List.mem_of_mem_erase ht))
  have hsm := permSum (List.perm_cons_erase hin)
  simp only [List.sum_cons] at hsm
  unfold Uses
  exact S.via hmem (by have := hZ.2; omega)

theorem supportBad_false {S : NS} {a x i j k p q r s : Int}
    {tab : List Nat} {splitMask : Nat} {words : List (List Nat)} {stage : Nat} {isMid : Bool}
    (R : SingleRealized S a x i j k p q r s tab splitMask words stage isMid)
    {lo hi : List Nat} (hsup : Support20OK S a x i j k p q r s lo hi)
    (hbad : supportBad lo hi = true) : False := by
  unfold supportBad at hbad
  rw [List.any_eq_true] at hbad
  obtain ⟨c, hcMem, hcond⟩ := hbad
  have hc20 : c < 20 := List.mem_range.mp hcMem
  rw [Bool.or_eq_true] at hcond
  rcases hcond with hzero | hnsub
  · have hu0 : getAtD hi c 0 = 0 := Nat.eq_of_beq_eq_true hzero
    obtain ⟨z, hz, huse⟩ := exists_atom_uses202 R.fr (R.pfP (c / 5)) (atomOf_atom R.fr (c % 5) (by omega))
    have hb := hsup.2.2.2.2 c hc20 z hz huse
    rw [hu0] at hb
    rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> simp [hasBit] at hb
  · rw [Bool.not_eq_true'] at hnsub
    have hsub : maskSubEq (getAtD lo c 0) (getAtD hi c 0) = true := by
      rw [maskSubEq_iff]
      intro z hz hblo
      exact hsup.2.2.2.2 c hc20 z hz (hsup.2.2.2.1 c hc20 z hz hblo)
    simp [hsub] at hnsub

/-! ## Soundness of `scanSingleAxis`, `scanSplitK`, and `buildSingleAxis` -/

private theorem single_of_maskSingle_hi {S : NS} {a x i j k p q r s : Int}
    {tab : List Nat} {splitMask : Nat} {words : List (List Nat)} {stage : Nat} {isMid : Bool}
    (R : SingleRealized S a x i j k p q r s tab splitMask words stage isMid)
    {lo hi : List Nat} (hsup : Support20OK S a x i j k p q r s lo hi)
    {c z : Nat} (hc : c < 20) (hsg : maskSingle (getAtD hi c 0) = some z) :
    z < 5 ∧ S.Entry (pfOf4 p q r s (c / 5)) (atomOf a x i j k (c % 5)) (atomOf a x i j k z) := by
  obtain ⟨hz, _, hall⟩ := maskSingle_some hsg
  refine ⟨hz, R.pfP (c / 5), atomOf_atom R.fr (c % 5) (by omega), ?_⟩
  intro t ht hut
  obtain ⟨w, hw, hweq⟩ := atomOf_surj R.fr ht
  subst hweq
  have hb := hsup.2.2.2.2 c hc w hw hut
  have hwz := (hall w hw).mp hb
  subst hwz; rfl

private structure ScanInv (S : NS) (a x i j k p q r s : Int) (fr : S.Frame a x i j k)
    (hi : List Nat) (z : Nat) (kP bL : Nat) (xy : Bool) (l0 l1 l2 l3 : Nat) : Prop where
  hkP : ∀ h, h < 5 → hasBit kP h = true →
    ∃ t, t < 4 ∧ S.Entry (pfOf4 p q r s t) (atomOf a x i j k h) (atomOf a x i j k z)
  hbL : ∀ t, t < 5 → hasBit bL t = true →
    S.Uses (((betaOf fr z : Int) + 1) * atomOf a x i j k z) (atomOf a x i j k t)
  hxy : xy = true → ∃ c, c < 10 ∧ maskSingle (getAtD hi c 0) = some z
  hl0 : ∀ h, h < 5 → hasBit l0 h = true → S.Entry (pfOf4 p q r s 0) (atomOf a x i j k h) (atomOf a x i j k z)
  hl1 : ∀ h, h < 5 → hasBit l1 h = true → S.Entry (pfOf4 p q r s 1) (atomOf a x i j k h) (atomOf a x i j k z)
  hl2 : ∀ h, h < 5 → hasBit l2 h = true → S.Entry (pfOf4 p q r s 2) (atomOf a x i j k h) (atomOf a x i j k z)
  hl3 : ∀ h, h < 5 → hasBit l3 h = true → S.Entry (pfOf4 p q r s 3) (atomOf a x i j k h) (atomOf a x i j k z)

private theorem scanSingleAxis_sound {S : NS} {a x i j k p q r s : Int}
    {tab : List Nat} {splitMask : Nat} {words : List (List Nat)} {stage : Nat} {isMid : Bool}
    (R : SingleRealized S a x i j k p q r s tab splitMask words stage isMid)
    {lo hi : List Nat} (hsup : Support20OK S a x i j k p q r s lo hi)
    {z : Nat} (hz : z < 5) :
    ∀ rem c kP bL xy l0 l1 l2 l3,
      (∀ idx, idx < rem.length → getAtD rem idx 0 = getAtD hi (c + idx) 0) →
      c + rem.length ≤ 20 →
      ScanInv S a x i j k p q r s R.fr hi z kP bL xy l0 l1 l2 l3 →
      let res := scanSingleAxis lo hi z rem c kP bL xy l0 l1 l2 l3
      ScanInv S a x i j k p q r s R.fr hi z res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2.1 res.2.2.2.2.2.2 := by
  intro rem
  induction rem with
  | nil =>
    intro c kP bL xy l0 l1 l2 l3 _ _ hinv
    exact hinv
  | cons hc rest ih =>
    intro c kP bL xy l0 l1 l2 l3 hrem hlen hinv
    have hc20 : c < 20 := by simp at hlen; omega
    have hce : hc = getAtD hi c 0 := by
      have := hrem 0 (by simp); simp [getAtD, getAt] at this; exact this
    have hrest : ∀ idx, idx < rest.length → getAtD rest idx 0 = getAtD hi (Nat.add c 1 + idx) 0 := by
      intro idx hidx
      have := hrem (idx + 1) (by simp; omega)
      simp only [getAtD, getAt] at this
      rw [show c + (idx + 1) = Nat.add c 1 + idx by simp only [Nat.add_eq]; omega] at this
      exact this
    have hlen' : Nat.add c 1 + rest.length ≤ 20 := by simp [Nat.add_eq] at hlen ⊢; omega
    unfold scanSingleAxis
    cases hsg : maskSingle hc with
    | none => exact ih (Nat.add c 1) kP bL xy l0 l1 l2 l3 hrest hlen' hinv
    | some z' =>
      by_cases heq : Nat.beq z' z = true
      · simp only [heq, ↓reduceIte]
        have hzz : z' = z := Nat.eq_of_beq_eq_true heq
        subst z'
        rw [hce] at hsg
        obtain ⟨_, hent⟩ := single_of_maskSingle_hi R hsup hc20 hsg
        have hmodLt : Nat.mod c 5 < 5 := by change c % 5 < 5; omega
        have hdivLt : Nat.div c 5 < 4 := by change c / 5 < 4; omega
        apply ih (Nat.add c 1) _ _ _ _ _ _ _ hrest hlen'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h hh hb
          rw [hasBit_maskOr hh, Bool.or_eq_true] at hb
          rcases hb with h1 | h2
          · exact hinv.hkP h hh h1
          · have heh := (hasBit_bitOf hmodLt hh).mp h2
            subst heh; exact ⟨c / 5, by omega, hent⟩
        · intro t ht hb
          rw [hasBit_maskOr ht, Bool.or_eq_true] at hb
          rcases hb with h1 | h2
          · exact hinv.hbL t ht h1
          · have hidx20 : Nat.add (Nat.mul (Nat.div c 5) 5) z < 20 := by
              change (c / 5) * 5 + z < 20; omega
            have huse := hsup.2.2.2.1 _ hidx20 t ht h2
            have hd : (Nat.add (Nat.mul (Nat.div c 5) 5) z) / 5 = c / 5 := by
              change ((c / 5) * 5 + z) / 5 = c / 5; omega
            have hm : (Nat.add (Nat.mul (Nat.div c 5) 5) z) % 5 = z := by
              change ((c / 5) * 5 + z) % 5 = z; omega
            rw [hd, hm] at huse
            exact (crit_uses_of_entry202 R.fr hz hent).2.2 _ huse
        · intro hxy'
          rw [Bool.or_eq_true] at hxy'
          rcases hxy' with h1 | h2
          · exact hinv.hxy h1
          · exact ⟨c, by have := Nat.le_of_ble_eq_true h2; omega, hsg⟩
        · intro h hh hb
          by_cases hl : Nat.beq (Nat.div c 5) 0 = true
          · simp only [hl, ↓reduceIte, hasBit_maskOr hh, Bool.or_eq_true] at hb
            rcases hb with h1 | h2
            · exact hinv.hl0 h hh h1
            · have heh := (hasBit_bitOf hmodLt hh).mp h2; subst heh
              have h0 : c / 5 = 0 := Nat.eq_of_beq_eq_true hl
              rwa [h0] at hent
          · simp only [hl, ↓reduceIte] at hb; exact hinv.hl0 h hh hb
        · intro h hh hb
          by_cases hl : Nat.beq (Nat.div c 5) 1 = true
          · simp only [hl, ↓reduceIte, hasBit_maskOr hh, Bool.or_eq_true] at hb
            rcases hb with h1 | h2
            · exact hinv.hl1 h hh h1
            · have heh := (hasBit_bitOf hmodLt hh).mp h2; subst heh
              have h1' : c / 5 = 1 := Nat.eq_of_beq_eq_true hl
              rwa [h1'] at hent
          · simp only [hl, ↓reduceIte] at hb; exact hinv.hl1 h hh hb
        · intro h hh hb
          by_cases hl : Nat.beq (Nat.div c 5) 2 = true
          · simp only [hl, ↓reduceIte, hasBit_maskOr hh, Bool.or_eq_true] at hb
            rcases hb with h1 | h2
            · exact hinv.hl2 h hh h1
            · have heh := (hasBit_bitOf hmodLt hh).mp h2; subst heh
              have h2' : c / 5 = 2 := Nat.eq_of_beq_eq_true hl
              rwa [h2'] at hent
          · simp only [hl, ↓reduceIte] at hb; exact hinv.hl2 h hh hb
        · intro h hh hb
          by_cases hl : Nat.beq (Nat.div c 5) 3 = true
          · simp only [hl, ↓reduceIte, hasBit_maskOr hh, Bool.or_eq_true] at hb
            rcases hb with h1 | h2
            · exact hinv.hl3 h hh h1
            · have heh := (hasBit_bitOf hmodLt hh).mp h2; subst heh
              have h3' : c / 5 = 3 := Nat.eq_of_beq_eq_true hl
              rwa [h3'] at hent
          · simp only [hl, ↓reduceIte] at hb; exact hinv.hl3 h hh hb
      · simp only [heq, ↓reduceIte]
        exact ih (Nat.add c 1) kP bL xy l0 l1 l2 l3 hrest hlen' hinv

private theorem split_gives_entries {S : NS} {a x i j k p q r s : Int}
    {tab : List Nat} {splitMask : Nat} {words : List (List Nat)} {stage : Nat} {isMid : Bool}
    (R : SingleRealized S a x i j k p q r s tab splitMask words stage isMid)
    {c u v : Nat} (hc : c < 10) (hsp : hasBit10 splitMask c = true)
    (hp : maskPair (getAtD tab c 0) = some (u, v)) :
    (∃ g, S.Entry g (atomOf a x i j k v) (atomOf a x i j k u)) ∧
    (∃ g, S.Entry g (atomOf a x i j k u) (atomOf a x i j k v)) := by
  obtain ⟨hu, hv, huv, _, hall⟩ := maskPair_some hp
  obtain ⟨u', v', hp', hsplit⟩ := R.hsplitReal c hc hsp
  rw [hp] at hp'; simp only [Option.some.injEq, Prod.mk.injEq] at hp'
  rcases hp' with ⟨rfl, rfl⟩
  let valC := pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)
  have hU : ∀ t, S.Atom t → S.Uses valC t → t = atomOf a x i j k u ∨ t = atomOf a x i j k v := by
    intro t ht hut
    obtain ⟨w, hw, rfl⟩ := atomOf_surj R.fr ht
    have hb := (R.htabExact c hc w hw).mpr hut
    rcases (hall w hw).mp hb with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  have getC : ∀ z w, z < 5 → w < 5 → z ≠ w →
      hasBit (getAtD tab c 0) z = true → hasBit (getAtD tab c 0) w = true →
      (∀ lst, S.Z valC lst → (∀ t ∈ lst, t = atomOf a x i j k z) ∨ (∀ t ∈ lst, t = atomOf a x i j k w)) →
      valC = ((betaOf R.fr z : Int) + 1) * atomOf a x i j k z := by
    intro z w hz hw hzw hbz hbw hsp'
    have huseZ := (R.htabExact c hc z hz).mp hbz
    have huseW := (R.htabExact c hc w hw).mp hbw
    have hns : ¬ S.Single valC (atomOf a x i j k z) := fun hsg =>
      hzw (atomOf_inj R.fr hw hz (hsg (atomOf a x i j k w) (atomOf_atom R.fr w hw) huseW)).symm
    obtain ⟨rem, hremZ⟩ := S.factor huseZ
    let lst := atomOf a x i j k z :: rem
    have hlstZ : S.Z valC lst := by
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases List.mem_cons.mp ht with rfl | hr
        · exact atomOf_atom R.fr z hz
        · exact hremZ.1 t hr
      · rw [List.sum_cons, hremZ.2]; omega
    have honlyZ : ∀ t ∈ lst, t = atomOf a x i j k z := by
      rcases hsp' lst hlstZ with h1 | h2
      · exact h1
      · exfalso
        have := h2 (atomOf a x i j k z) (by simp [lst])
        exact hzw (atomOf_inj R.fr hz hw this)
    have hsumZ : valC = (lst.length : Int) * atomOf a x i j k z := by
      have hlenSum : ∀ l : List Int, (∀ t ∈ l, t = atomOf a x i j k z) →
          l.sum = (l.length : Int) * atomOf a x i j k z := by
        intro l hl
        induction l with
        | nil => simp
        | cons b bs ih =>
          rw [List.sum_cons, List.length_cons, hl b (by simp), ih (fun t ht => hl t (by simp [ht]))]
          simp [Int.add_mul]; omega
      rw [← hlstZ.2]; exact hlenSum lst honlyZ
    have hnomix : ∀ l, S.Z valC l → atomOf a x i j k z ∈ l → ∀ t ∈ l, t = atomOf a x i j k z := by
      intro l hl hzin
      rcases hsp' l hl with h1 | h2
      · exact h1
      · exfalso; exact hzw (atomOf_inj R.fr hz hw (h2 _ hzin))
    have hcrit := pure_word_in_multi_eq_crit202 R.fr hz hns hnomix (by omega) hsumZ
    rw [hsumZ, hcrit]
  have hCu : valC = ((betaOf R.fr u : Int) + 1) * atomOf a x i j k u :=
    getC u v hu hv huv ((hall u hu).mpr (.inl rfl)) ((hall v hv).mpr (.inr rfl)) hsplit
  have hCv : valC = ((betaOf R.fr v : Int) + 1) * atomOf a x i j k v :=
    getC v u hv hu huv.symm ((hall v hv).mpr (.inr rfl)) ((hall u hu).mpr (.inl rfl))
      (fun lst hl => (hsplit lst hl).symm)
  rcases R.hfourCols u v hu hv huv with ⟨g, b, hent⟩ | ⟨g, b, hent⟩
  · obtain ⟨rfl, hent2⟩ := split_two_support_K202 R.fr hu hv huv hU hCu hent
    exact ⟨⟨g, hent⟩, ⟨g, hent2⟩⟩
  · have hU' : ∀ t, S.Atom t → S.Uses valC t → t = atomOf a x i j k v ∨ t = atomOf a x i j k u :=
      fun t ht ut => (hU t ht ut).symm
    obtain ⟨rfl, hent2⟩ := split_two_support_K202 R.fr hv hu huv.symm hU' hCv hent
    exact ⟨⟨g, hent2⟩, ⟨g, hent⟩⟩

private theorem scanSplitK_sound {S : NS} {a x i j k p q r s : Int}
    {tab : List Nat} {splitMask : Nat} {words : List (List Nat)} {stage : Nat} {isMid : Bool}
    (R : SingleRealized S a x i j k p q r s tab splitMask words stage isMid)
    {hi : List Nat} (hpref : ∀ c, c < 10 → getAtD hi c 0 = getAtD tab c 0)
    {z : Nat} (_hz : z < 5) :
    ∀ rem c kAcc,
      (∀ idx, idx < rem.length → getAtD rem idx 0 = getAtD hi (c + idx) 0) →
      (∀ h, h < 5 → hasBit kAcc h = true → ∃ g, S.Entry g (atomOf a x i j k h) (atomOf a x i j k z)) →
      ∀ h, h < 5 → hasBit (scanSplitK hi splitMask z rem c kAcc) h = true →
        ∃ g, S.Entry g (atomOf a x i j k h) (atomOf a x i j k z) := by
  intro rem
  induction rem with
  | nil => intro _ kAcc _ hk h hh hb; exact hk h hh hb
  | cons hc rest ih =>
    intro c kAcc hrem hk
    unfold scanSplitK
    by_cases h10 : Nat.ble 10 c = true
    · simp only [h10, ↓reduceIte]; exact hk
    · simp only [h10, ↓reduceIte]
      have hc10 : c < 10 := by
        apply Classical.byContradiction; intro hge
        have : Nat.ble 10 c = true := Nat.ble_eq.mpr (by omega)
        exact h10 this
      have hce : hc = getAtD tab c 0 := by
        have h0 : hc = getAtD hi c 0 := by simpa [getAtD, getAt] using hrem 0 (by simp)
        rw [h0, hpref c hc10]
      have hrest : ∀ idx, idx < rest.length → getAtD rest idx 0 = getAtD hi (Nat.add c 1 + idx) 0 := by
        intro idx hidx
        have := hrem (idx + 1) (by simp; omega)
        simp only [getAtD, getAt] at this
        rw [show c + (idx + 1) = Nat.add c 1 + idx by simp only [Nat.add_eq]; omega] at this
        exact this
      apply ih (Nat.add c 1) _ hrest
      intro h hh hb
      by_cases hsp : hasBit10 splitMask c = true
      · simp only [hsp, ↓reduceIte] at hb
        cases hp : maskPair hc with
        | none => simp only [hp] at hb; exact hk h hh hb
        | some uv =>
          rcases uv with ⟨u, v⟩
          simp only [hp] at hb
          rw [hce] at hp
          obtain ⟨hu, hv, _, _, _⟩ := maskPair_some hp
          obtain ⟨entU, entV⟩ := split_gives_entries R hc10 hsp hp
          cases euz : Nat.beq u z
          · simp only [euz, Bool.false_eq_true, ↓reduceIte] at hb
            cases evz : Nat.beq v z
            · simp only [evz, Bool.false_eq_true, ↓reduceIte] at hb; exact hk h hh hb
            · simp only [evz, ↓reduceIte, hasBit_maskOr hh, Bool.or_eq_true] at hb
              have hvz : v = z := Nat.eq_of_beq_eq_true evz
              rcases hb with h1 | h2
              · exact hk h hh h1
              · have huh := (hasBit_bitOf hu hh).mp h2; rw [← huh, ← hvz]; exact entV
          · simp only [euz, ↓reduceIte, hasBit_maskOr hh, Bool.or_eq_true] at hb
            have huz : u = z := Nat.eq_of_beq_eq_true euz
            rcases hb with h1 | h2
            · exact hk h hh h1
            · have hvh := (hasBit_bitOf hv hh).mp h2; rw [← hvh, ← huz]; exact entU
      · simp only [hsp, ↓reduceIte] at hb; exact hk h hh hb

private theorem buildSingleAxis_len (lo hi : List Nat) (splitMask stage : Nat)
    (rawRows : List (Nat × Nat)) (z : Nat) :
    (buildSingleAxis lo hi splitMask stage rawRows z).1.length = rawRows.length := by
  have hgo : ∀ (inXY : Bool) (l0 l1 l2 l3 kMask bMask kPop : Nat)
      (rs : List (Nat × Nat)) (nxt : Nat) (vRev : List Nat) (eRev : List Edge),
      (buildSingleAxis.go hi stage z inXY l0 l1 l2 l3 kMask bMask kPop rs nxt vRev eRev).1.length =
        rs.length + vRev.length := by
    intro inXY l0 l1 l2 l3 kMask bMask kPop rs
    induction rs with
    | nil => intro nxt vRev eRev; change vRev.reverse.length = 0 + vRev.length; rw [List.length_reverse, Nat.zero_add]
    | cons cr rest ih =>
      intro nxt vRev eRev
      rcases cr with ⟨c, req⟩
      unfold buildSingleAxis.go
      dsimp only
      cases h : !(hasBit (if Nat.ble 10 c || (Nat.beq stage 0 && Nat.beq (maskPop (getAtD hi c 0)) 3)
          then getAtD hi c 0 else req) z)
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih]; simp only [List.length_cons]; omega
      · simp only [↓reduceIte]; rw [ih]; simp only [List.length_cons]; omega
  unfold buildSingleAxis
  dsimp only
  rw [hgo, List.length_nil, Nat.add_zero]

/-- Helper: extract 1-atom remainder for `coeff_lt_beta_*` / `coeff_le_beta_*` from a 5-atom vector. -/
private theorem split_atom_rest {S : NS} {a x i j k v : Int} (fr : S.Frame a x i j k)
    (c : Nat → Int) (hnn : ∀ t, t < 5 → 0 ≤ c t)
    (hv : v = c 0 * a + c 1 * x + c 2 * i + c 3 * j + c 4 * k)
    {z : Nat} (hz : z < 5) :
    ∃ rest, S.mem rest ∧ v = c z * atomOf a x i j k z + rest := by
  let cr : Nat → Int := fun t => if t = z then 0 else c t
  refine ⟨cr 0 * a + cr 1 * x + cr 2 * i + cr 3 * j + cr 4 * k,
    cone_sound202 fr cr (fun t ht => by by_cases h : t = z <;> simp [cr, h]; exact hnn t ht), ?_⟩
  rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;>
    simp [cr, atomOf] at hv ⊢ <;> omega

private theorem split_two_atom_rest {S : NS} {a x i j k v : Int} (fr : S.Frame a x i j k)
    (c : Nat → Int) (hnn : ∀ t, t < 5 → 0 ≤ c t)
    (hv : v = c 0 * a + c 1 * x + c 2 * i + c 3 * j + c 4 * k)
    {z1 z2 : Nat} (hz1 : z1 < 5) (hz2 : z2 < 5) (hne : z1 ≠ z2) :
    ∃ rest, S.mem rest ∧ v = c z1 * atomOf a x i j k z1 + c z2 * atomOf a x i j k z2 + rest := by
  let cr : Nat → Int := fun t => if t = z1 ∨ t = z2 then 0 else c t
  refine ⟨cr 0 * a + cr 1 * x + cr 2 * i + cr 3 * j + cr 4 * k,
    cone_sound202 fr cr (fun t ht => by by_cases h : t = z1 ∨ t = z2 <;> simp [cr, h]; exact hnn t ht), ?_⟩
  rcases hasBit_lt5_cases hz1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases hasBit_lt5_cases hz2 with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | (simp [cr, atomOf] at hv ⊢; omega)

private theorem getAt_zipRows5 : ∀ (raw : List (Nat × Nat)) (v0 v1 v2 v3 v4 : List Nat) (r : Nat) (row : RowSpec),
    v0.length = raw.length → v1.length = raw.length → v2.length = raw.length →
    v3.length = raw.length → v4.length = raw.length →
    getAt (zipRows5 raw v0 v1 v2 v3 v4) r = some row →
    ∃ c req, getAt raw r = some (c, req) ∧
      row.layer = Nat.div c 5 ∧ row.inp = Nat.mod c 5 ∧
      getAt v0 r = some (row.vars.get 0) ∧
      getAt v1 r = some (row.vars.get 1) ∧
      getAt v2 r = some (row.vars.get 2) ∧
      getAt v3 r = some (row.vars.get 3) ∧
      getAt v4 r = some (row.vars.get 4) := by
  intro raw
  induction raw with
  | nil => intro v0 v1 v2 v3 v4 r row _ _ _ _ _ h; simp [zipRows5, getAt] at h
  | cons cr rest ih =>
    intro v0 v1 v2 v3 v4 r row l0 l1 l2 l3 l4 h
    cases v0 with | nil => simp at l0 | cons a0 t0 =>
    cases v1 with | nil => simp at l1 | cons a1 t1 =>
    cases v2 with | nil => simp at l2 | cons a2 t2 =>
    cases v3 with | nil => simp at l3 | cons a3 t3 =>
    cases v4 with | nil => simp at l4 | cons a4 t4 =>
    rcases cr with ⟨c, req⟩
    cases r with
    | zero =>
      simp only [zipRows5, getAt, Option.some.injEq] at h
      subst h
      exact ⟨c, req, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ r' =>
      simp only [zipRows5, getAt] at h
      exact ih t0 t1 t2 t3 t4 r' row (by simp at l0; omega) (by simp at l1; omega)
        (by simp at l2; omega) (by simp at l3; omega) (by simp at l4; omega) h

/-- Witnessing factorization for every raw row `(c, req)` in `singleRawRows`. -/
private theorem singleRawRows_witness {S : NS} {a x i j k p q r s : Int}
    {tab : List Nat} {splitMask : Nat} {words : List (List Nat)} {stage : Nat} {isMid : Bool}
    (R : SingleRealized S a x i j k p q r s tab splitMask words stage isMid) :
    ∀ cr ∈ singleRawRows words stage isMid,
      cr.1 < 20 ∧
      (cr.1 ≥ 10 → stage = 2 ∧ cr.1 ≠ 12 ∧ cr.1 ≠ 15 ∧ cr.2 = 0) ∧
      (cr.1 < 10 → cr.2 ∈ getAtD words cr.1 []) ∧
      ∃ cVec : Nat → Int,
        (∀ z, z < 5 → 0 ≤ cVec z) ∧
        pfOf4 p q r s (cr.1 / 5) + atomOf a x i j k (cr.1 % 5) =
          cVec 0 * a + cVec 1 * x + cVec 2 * i + cVec 3 * j + cVec 4 * k ∧
        (∀ z, z < 5 → 0 < cVec z → S.Uses (pfOf4 p q r s (cr.1 / 5) + atomOf a x i j k (cr.1 % 5)) (atomOf a x i j k z)) ∧
        (cr.1 < 10 → ∀ z, z < 5 → (0 < cVec z ↔ hasBit cr.2 z = true)) := by
  intro cr hmem
  -- Helper: membership in the foldr base
  have memBase : ∀ (xs : List Nat) (x : Nat × Nat),
      x ∈ xs.foldr (fun c acc => (getAtD words c []).map (fun w => (c, w)) ++ acc) [] →
      x.1 ∈ xs ∧ x.2 ∈ getAtD words x.1 [] := by
    intro xs
    induction xs with
    | nil => intro x hx; simp at hx
    | cons c cs ih =>
      intro x hx
      simp only [List.foldr_cons, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨w, hw, rfl⟩ | h2
      · exact ⟨by simp, hw⟩
      · obtain ⟨h1, h2'⟩ := ih x h2
        exact ⟨by simp [h1], h2'⟩
  have fromLow : cr.1 < 10 ∧ cr.2 ∈ getAtD words cr.1 [] →
      cr.1 < 20 ∧
      (cr.1 ≥ 10 → stage = 2 ∧ cr.1 ≠ 12 ∧ cr.1 ≠ 15 ∧ cr.2 = 0) ∧
      (cr.1 < 10 → cr.2 ∈ getAtD words cr.1 []) ∧
      ∃ cVec : Nat → Int,
        (∀ z, z < 5 → 0 ≤ cVec z) ∧
        pfOf4 p q r s (cr.1 / 5) + atomOf a x i j k (cr.1 % 5) =
          cVec 0 * a + cVec 1 * x + cVec 2 * i + cVec 3 * j + cVec 4 * k ∧
        (∀ z, z < 5 → 0 < cVec z → S.Uses (pfOf4 p q r s (cr.1 / 5) + atomOf a x i j k (cr.1 % 5)) (atomOf a x i j k z)) ∧
        (cr.1 < 10 → ∀ z, z < 5 → (0 < cVec z ↔ hasBit cr.2 z = true)) := by
    rintro ⟨hc10, hcr2⟩
    obtain ⟨_, lst, hZ, hlstIff⟩ := R.hwordsReal cr.1 hc10 cr.2 hcr2
    obtain ⟨hnn, hveq, hposIff⟩ := word_to_vec202 R.fr hZ
    refine ⟨by omega, fun h => absurd h (by omega), fun _ => hcr2,
      fun z => (lst.count (atomOf a x i j k z) : Int), hnn, hveq, ?_, ?_⟩
    · intro z hz hpos
      have hin := (hposIff z hz).mp hpos
      exact uses_of_factor202 hZ hin
    · intro _ z hz
      rw [hposIff z hz, ← hlstIff z hz]
  have fromHigh : stage = 2 ∧ cr ∈ [(10, 0), (11, 0), (13, 0), (14, 0), (16, 0), (17, 0), (18, 0), (19, 0)] →
      cr.1 < 20 ∧
      (cr.1 ≥ 10 → stage = 2 ∧ cr.1 ≠ 12 ∧ cr.1 ≠ 15 ∧ cr.2 = 0) ∧
      (cr.1 < 10 → cr.2 ∈ getAtD words cr.1 []) ∧
      ∃ cVec : Nat → Int,
        (∀ z, z < 5 → 0 ≤ cVec z) ∧
        pfOf4 p q r s (cr.1 / 5) + atomOf a x i j k (cr.1 % 5) =
          cVec 0 * a + cVec 1 * x + cVec 2 * i + cVec 3 * j + cVec 4 * k ∧
        (∀ z, z < 5 → 0 < cVec z → S.Uses (pfOf4 p q r s (cr.1 / 5) + atomOf a x i j k (cr.1 % 5)) (atomOf a x i j k z)) ∧
        (cr.1 < 10 → ∀ z, z < 5 → (0 < cVec z ↔ hasBit cr.2 z = true)) := by
    rintro ⟨hst, hlist⟩
    have hcProp : 10 ≤ cr.1 ∧ cr.1 < 20 ∧ cr.1 ≠ 12 ∧ cr.1 ≠ 15 ∧ cr.2 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
      rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hmemS : S.mem (pfOf4 p q r s (cr.1 / 5) + atomOf a x i j k (cr.1 % 5)) :=
      (R.pfP (cr.1 / 5)).1.2 _ (atomOf_atom R.fr (cr.1 % 5) (by omega)).1 (atomOf_atom R.fr (cr.1 % 5) (by omega)).2.1
    obtain ⟨lst, hZ⟩ := S.factor hmemS
    obtain ⟨hnn, hveq, hposIff⟩ := word_to_vec202 R.fr hZ
    refine ⟨hcProp.2.1, fun _ => ⟨hst, hcProp.2.2.1, hcProp.2.2.2.1, hcProp.2.2.2.2⟩,
      fun h => absurd h (by omega),
      fun z => (lst.count (atomOf a x i j k z) : Int), hnn, hveq, ?_, fun h => absurd h (by omega)⟩
    intro z hz hpos
    exact uses_of_factor202 hZ ((hposIff z hz).mp hpos)
  unfold singleRawRows at hmem
  dsimp only at hmem
  by_cases hst : Nat.beq stage 2 = true
  · simp only [hst, ↓reduceIte, List.mem_append] at hmem
    rcases hmem with hb | hh
    · obtain ⟨h1, h2⟩ := memBase _ cr hb
      have h1lt : cr.1 < 10 := by
        have := List.mem_range.mp h1; cases isMid <;> simp at this <;> omega
      exact fromLow ⟨h1lt, h2⟩
    · exact fromHigh ⟨Nat.eq_of_beq_eq_true hst, hh⟩
  · simp only [hst, ↓reduceIte] at hmem
    obtain ⟨h1, h2⟩ := memBase _ cr hmem
    have h1lt : cr.1 < 10 := by
      have := List.mem_range.mp h1; cases isMid <;> simp at this <;> omega
    exact fromLow ⟨h1lt, h2⟩

/-- Helper: in `buildSingleAxis`, assign each variable ID its real semigroup coordinate value
    and verify `EdgesOK` + variable value agreement for all rows. -/
private theorem buildSingleAxis_sound {S : NS} {a x i j k p q r s : Int}
    {tab : List Nat} {splitMask : Nat} {words : List (List Nat)} {stage : Nat} {isMid : Bool}
    (R : SingleRealized S a x i j k p q r s tab splitMask words stage isMid)
    {lo hi : List Nat} (hsup : Support20OK S a x i j k p q r s lo hi)
    (hpref : ∀ c, c < 10 → getAtD hi c 0 = getAtD tab c 0)
    (rowVec : Nat → Nat → Int)
    (hrowSpec : ∀ idx c req, getAt (singleRawRows words stage isMid) idx = some (c, req) →
      c < 20 ∧
      (c ≥ 10 → stage = 2 ∧ c ≠ 12 ∧ c ≠ 15 ∧ req = 0) ∧
      (c < 10 → req ∈ getAtD words c []) ∧
      (∀ z, z < 5 → 0 ≤ rowVec idx z) ∧
      pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5) =
        rowVec idx 0 * a + rowVec idx 1 * x + rowVec idx 2 * i + rowVec idx 3 * j + rowVec idx 4 * k ∧
      (∀ z, z < 5 → 0 < rowVec idx z → S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k z)) ∧
      (c < 10 → ∀ z, z < 5 → (0 < rowVec idx z ↔ hasBit req z = true)))
    {z : Nat} (hz : z < 5) :
    let res := buildSingleAxis lo hi splitMask stage (singleRawRows words stage isMid) z
    ∃ valZ : Nat → Int,
      valZ ZERO = 0 ∧
      valZ BETA = (betaOf R.fr z : Int) ∧
      (∀ idx v, idx < (singleRawRows words stage isMid).length →
        getAt res.1 idx = some v → valZ v = rowVec idx z) ∧
      (∀ e ∈ res.2, valZ e.u - valZ e.v ≥ (e.w : Int) - (OFF : Int)) := by
  unfold buildSingleAxis
  dsimp only
  -- Establish scan invariants
  have hscan0 : ScanInv S a x i j k p q r s R.fr hi z 0 0 false 0 0 0 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (intro h hh hb; rcases hasBit_lt5_cases hh with rfl | rfl | rfl | rfl | rfl <;> simp [hasBit] at hb)
    intro h; simp at h
  have hscan := scanSingleAxis_sound R hsup hz hi 0 0 0 false 0 0 0 0
    (fun idx _ => by simp) (by rw [hsup.2.1]; omega) hscan0
  let sc := scanSingleAxis lo hi z hi 0 0 0 false 0 0 0 0
  let kFromPure := sc.1
  let bLo := sc.2.1
  let inXY := sc.2.2.1
  let l0 := sc.2.2.2.1
  let l1 := sc.2.2.2.2.1
  let l2 := sc.2.2.2.2.2.1
  let l3 := sc.2.2.2.2.2.2
  let kMask := if Nat.beq splitMask 0 then kFromPure else scanSplitK hi splitMask z hi 0 kFromPure
  let bMask := maskOr (maskOr (bitOf z) kMask) bLo
  let kPop := maskPop kMask
  have hkMask : ∀ h, h < 5 → hasBit kMask h = true → ∃ g, S.Entry g (atomOf a x i j k h) (atomOf a x i j k z) := by
    intro h hh hb
    by_cases hsp0 : Nat.beq splitMask 0 = true
    · simp only [kMask, hsp0, ↓reduceIte] at hb
      obtain ⟨t, _, hent⟩ := hscan.hkP h hh hb
      exact ⟨pfOf4 p q r s t, hent⟩
    · simp only [kMask, hsp0, ↓reduceIte] at hb
      exact scanSplitK_sound R hpref hz hi 0 kFromPure (fun idx _ => by simp)
        (fun h' hh' hb' => let ⟨t, _, he⟩ := hscan.hkP h' hh' hb'; ⟨pfOf4 p q r s t, he⟩) h hh hb
  have hkMaskLt : kMask < 32 := by
    have hscanLt : ∀ rem c kP bL xy m0 m1 m2 m3, kP < 32 → (scanSingleAxis lo hi z rem c kP bL xy m0 m1 m2 m3).1 < 32 := by
      intro rem; induction rem with
      | nil => intro _ _ _ _ _ _ _ _ hk; exact hk
      | cons hc rest ih =>
        intro c kP bL xy m0 m1 m2 m3 hk
        unfold scanSingleAxis
        cases maskSingle hc with
        | none => exact ih _ _ _ _ _ _ _ _ hk
        | some z' =>
          by_cases h : Nat.beq z' z = true
          · simp only [h, ↓reduceIte]; exact ih _ _ _ _ _ _ _ _ (maskOr_lt32 _ _)
          · simp only [h, ↓reduceIte]; exact ih _ _ _ _ _ _ _ _ hk
    have hsplitLt : ∀ rem c kAcc, kAcc < 32 → scanSplitK hi splitMask z rem c kAcc < 32 := by
      intro rem; induction rem with
      | nil => intro _ _ hk; exact hk
      | cons hc rest ih =>
        intro c kAcc hk; unfold scanSplitK
        split
        · exact hk
        · apply ih; split
          · cases maskPair hc with
            | none => exact hk
            | some uv =>
              rcases uv with ⟨u, v⟩
              by_cases hu : Nat.beq u z = true
              · simp only [hu, ↓reduceIte]; exact maskOr_lt32 _ _
              · simp only [hu, ↓reduceIte]
                by_cases hv : Nat.beq v z = true
                · simp only [hv, ↓reduceIte]; exact maskOr_lt32 _ _
                · simp only [hv, ↓reduceIte]; exact hk
          · exact hk
    by_cases hsp0 : Nat.beq splitMask 0 = true
    · simp only [kMask, hsp0, ↓reduceIte]; exact hscanLt hi 0 0 0 false 0 0 0 0 (by omega)
    · simp only [kMask, hsp0, ↓reduceIte]; exact hsplitLt hi 0 kFromPure (hscanLt hi 0 0 0 false 0 0 0 0 (by omega))
  have hbMask : ∀ t, t < 5 → hasBit bMask t = true →
      S.Uses (((betaOf R.fr z : Int) + 1) * atomOf a x i j k z) (atomOf a x i j k t) := by
    intro t ht hb
    simp only [bMask, hasBit_maskOr ht, Bool.or_eq_true] at hb
    rcases hb with (h1 | h2) | h3
    · have := (hasBit_bitOf hz ht).mp h1; subst this
      unfold Uses
      have : ((betaOf R.fr z : Int) + 1) * atomOf a x i j k z - atomOf a x i j k z =
          mult (atomOf a x i j k z) (betaOf R.fr z) := by rw [multValue]; simp [Int.add_mul]
      rw [this]; exact S.mult_mem (atomOf_atom R.fr z hz).1 _
    · obtain ⟨g, hent⟩ := hkMask t ht h2
      exact (crit_uses_of_entry202 R.fr hz hent).2.1
    · exact hscan.hbL t ht h3
  have hinXY_crit : inXY = true → ∀ u v, ∃ t, S.Atom t ∧
      S.Uses (((betaOf R.fr z : Int) + 1) * atomOf a x i j k z) t ∧ t ≠ u ∧ t ≠ v := by
    intro hxy u v
    obtain ⟨c0, hc0, hsg0⟩ := hscan.hxy hxy
    rw [hpref c0 hc0] at hsg0
    obtain ⟨y, hy, hyNe1, hstOnly, hstOwn⟩ := R.hstamp
    rcases hstOnly c0 hc0 z hsg0 with hz1 | hzy
    · subst hz1
      exact crit_not_subset_two_edge202 R.fr (by omega) R.hpa R.hri
        (fun e => by have := atomOf_inj R.fr (by omega : 0 < 5) (by omega : 2 < 5) e; omega) u v
    · subst z
      rw [← hpref c0 hc0] at hsg0
      obtain ⟨_, hentY⟩ := single_of_maskSingle_hi R hsup (by omega) hsg0
      have honly : ∀ b, S.Atom b → S.Entry (pfOf4 p q r s (c0 / 5)) (atomOf a x i j k y) b → b = atomOf a x i j k 1 := by
        intro b hb hentB
        obtain ⟨w, hw, rfl⟩ := atomOf_surj R.fr hb
        have hcY : (c0 / 5) * 5 + y < 10 := by omega
        have htabY : getAtD tab ((c0 / 5) * 5 + y) 0 = bitOf w := by
          apply mask_lt32_ext (R.htabLt _ hcY) (by rcases hasBit_lt5_cases hw with rfl | rfl | rfl | rfl | rfl <;> decide)
          intro t ht
          have hd : ((c0 / 5) * 5 + y) / 5 = c0 / 5 := by omega
          have hm : ((c0 / 5) * 5 + y) % 5 = y := by omega
          cases hb' : hasBit (bitOf w) t
          · cases ha' : hasBit (getAtD tab ((c0 / 5) * 5 + y) 0) t
            · rfl
            · exfalso
              have hut := (R.htabExact _ hcY t ht).mp ha'
              rw [hd, hm] at hut
              have heq := hentB.2.2 (atomOf a x i j k t) (atomOf_atom R.fr t ht) hut
              have := atomOf_inj R.fr ht hw heq; subst this
              rw [(hasBit_bitOf hw hw).mpr rfl] at hb'; simp at hb'
          · have htw := (hasBit_bitOf hw ht).mp hb'; subst htw
            apply (R.htabExact _ hcY w hw).mpr
            rw [hd, hm]
            exact S.atSingle hentB.1.1 hentB.2.1 hentB.2.2
        have hsgW : maskSingle (getAtD tab ((c0 / 5) * 5 + y) 0) = some w := by
          rw [htabY]; rcases hasBit_lt5_cases hw with rfl | rfl | rfl | rfl | rfl <;> rfl
        rcases hstOnly _ hcY w hsgW with rfl | rfl
        · rfl
        · exfalso; exact S.noLoop hentB.1.1 _ (S.atSingle hentB.1.1 hentB.2.1 hentB.2.2)
      exact crit_not_subset_two_stamp202 R.fr hy (by omega : 1 < 5) hentY honly R.hpa R.hri
        (fun e => by have := atomOf_inj R.fr (by omega : 0 < 5) (by omega : 2 < 5) e; omega) u v
  -- Induct on suffix of rawRows to build valZ and prove all edges valid
  obtain ⟨hpar, hqis⟩ := R.edgeEq
  have hgo : ∀ (off : Nat) (rem : List (Nat × Nat)) (nxt : Nat) (varsRev : List Nat) (esRev : List Edge)
      (valZ : Nat → Int),
      (∀ j, j < rem.length → getAt (singleRawRows words stage isMid) (off + j) = getAt rem j) →
      varsRev.length = off →
      2 ≤ nxt →
      valZ ZERO = 0 →
      valZ BETA = (betaOf R.fr z : Int) →
      (∀ idx v, idx < off → getAt varsRev.reverse idx = some v → valZ v = rowVec idx z) →
      (∀ idx v, idx < off → getAt varsRev.reverse idx = some v → v < nxt) →
      (∀ e ∈ esRev, e.u < nxt ∧ e.v < nxt ∧ valZ e.u - valZ e.v ≥ (e.w : Int) - (OFF : Int)) →
      let out := buildSingleAxis.go hi stage z inXY l0 l1 l2 l3 kMask bMask kPop rem nxt varsRev esRev
      ∃ valZ' : Nat → Int,
        valZ' ZERO = 0 ∧
        valZ' BETA = (betaOf R.fr z : Int) ∧
        (∀ idx v, idx < off + rem.length → getAt out.1 idx = some v → valZ' v = rowVec idx z) ∧
        (∀ e ∈ out.2, valZ' e.u - valZ' e.v ≥ (e.w : Int) - (OFF : Int)) := by
    intro off rem
    induction rem generalizing off with
    | nil =>
      intro nxt varsRev esRev valZ _ _ _ hZ0 hZB hV _ hE
      refine ⟨valZ, hZ0, hZB, ?_, ?_⟩
      · intro idx v hidx hget; exact hV idx v (by simpa using hidx) hget
      · intro e he; exact (hE e (List.mem_reverse.mp he)).2.2
    | cons cr rest ih =>
      intro nxt varsRev esRev valZ hrem hlen hnxt2 hZ0 hZB hV hVlt hE
      rcases cr with ⟨c, req⟩
      have hgetOff : getAt (singleRawRows words stage isMid) off = some (c, req) := by
        have := hrem 0 (by simp); simpa [getAt] using this
      obtain ⟨hc20, hhiSpec, hloSpec, hnn, hveq, hposUse, hloPos⟩ := hrowSpec off c req hgetOff
      have hrem' : ∀ j, j < rest.length → getAt (singleRawRows words stage isMid) (off + 1 + j) = getAt rest j := by
        intro j hj
        have := hrem (j + 1) (by simp; omega)
        rw [show off + (j + 1) = off + 1 + j by omega] at this
        simpa [getAt] using this
      let hc := getAtD hi c 0
      let relaxed := Nat.ble 10 c || (Nat.beq stage 0 && Nat.beq (maskPop hc) 3)
      let avail := if relaxed then hc else req
      have hrevCons : ∀ (u : Nat), (u :: varsRev).reverse = varsRev.reverse ++ [u] := fun u => by simp
      have havailZ_zero : hasBit avail z = false → rowVec off z = 0 := by
        intro hfalse
        have hnnZ := hnn z hz
        apply Classical.byContradiction
        intro hne0
        have hpos : 0 < rowVec off z := by omega
        cases hrel : relaxed
        · have hc10 : c < 10 := by
            apply Classical.byContradiction; intro hge
            have : relaxed = true := by simp [relaxed, Nat.ble_eq.mpr (by omega : 10 ≤ c)]
            rw [this] at hrel; simp at hrel
          have hb := (hloPos hc10 z hz).mp hpos
          simp only [avail, hrel, Bool.false_eq_true, ↓reduceIte] at hfalse
          rw [hb] at hfalse; simp at hfalse
        · have huse := hposUse z hz hpos
          have hb := hsup.2.2.2.2 c hc20 z hz huse
          simp only [avail, hrel, ↓reduceIte, hc] at hfalse
          rw [hb] at hfalse; simp at hfalse
      rw [show off + ((c, req) :: rest).length = off + 1 + rest.length by simp; omega]
      unfold buildSingleAxis.go
      dsimp only
      by_cases havZ : hasBit (if Nat.ble 10 c || (Nat.beq stage 0 && Nat.beq (maskPop (getAtD hi c 0)) 3)
          then getAtD hi c 0 else req) z = true
      · simp only [havZ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        -- Allocate fresh variable `u = nxt` with `valZ' nxt = rowVec off z`
        let valZ' : Nat → Int := fun v => if v = nxt then rowVec off z else valZ v
        have hvalOld : ∀ v, v < nxt → valZ' v = valZ v := fun v hv => by simp [valZ', show v ≠ nxt by omega]
        have hvalNxt : valZ' nxt = rowVec off z := by simp [valZ']
        have hZ0' : valZ' ZERO = 0 := by rw [hvalOld ZERO (by simp [ZERO]; omega)]; exact hZ0
        have hZB' : valZ' BETA = (betaOf R.fr z : Int) := by rw [hvalOld BETA (by simp [BETA]; omega)]; exact hZB
        -- Verify each of the 4 edge groups added for `u = nxt`
        have hE0 : ∀ e ∈ esRev, e.u < Nat.add nxt 1 ∧ e.v < Nat.add nxt 1 ∧
            valZ' e.u - valZ' e.v ≥ (e.w : Int) - (OFF : Int) := by
          intro e he
          obtain ⟨hu, hv, hw⟩ := hE e he
          refine ⟨by simp only [Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
          rw [hvalOld _ hu, hvalOld _ hv]; exact hw
        -- Helper: when avail has pop 1, rowVec off is pure in atom z
        have hpureRow : maskPop avail = 1 →
            pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5) = rowVec off z * atomOf a x i j k z := by
          intro hpop1
          have havLt : avail < 32 := by
            by_cases hrel : relaxed = true
            · simp only [avail, hrel, ↓reduceIte]; exact (hsup.2.2.1 c hc20).2
            · simp only [avail, hrel, ↓reduceIte]
              have hc10 : c < 10 := by
                apply Classical.byContradiction; intro hge
                exact hrel (by simp [relaxed, Nat.ble_eq.mpr (by omega : 10 ≤ c)])
              exact (R.hwordsReal c hc10 req (hloSpec hc10)).1
          obtain ⟨z0, hz0, hsg0⟩ := (maskPop_eq_one_iff havLt).mp hpop1
          obtain ⟨_, _, hall0⟩ := maskSingle_some hsg0
          have hz0eq : z0 = z := ((hall0 z hz).mp havZ).symm
          subst z0
          have hother0 : ∀ t, t < 5 → t ≠ z → rowVec off t = 0 := by
            intro t ht hne
            have hnt := hnn t ht
            apply Classical.byContradiction; intro hne0
            have hpos : 0 < rowVec off t := by omega
            have hbt : hasBit avail t = true := by
              by_cases hrel : relaxed = true
              · simp only [avail, hrel, ↓reduceIte]; exact hsup.2.2.2.2 c hc20 t ht (hposUse t ht hpos)
              · simp only [avail, hrel, ↓reduceIte]
                have hc10 : c < 10 := by
                  apply Classical.byContradiction; intro hge
                  exact hrel (by simp [relaxed, Nat.ble_eq.mpr (by omega : 10 ≤ c)])
                exact (hloPos hc10 t ht).mp hpos
            exact hne ((hall0 t ht).mp hbt)
          have h0 := hother0 0 (by omega); have h1 := hother0 1 (by omega)
          have h2 := hother0 2 (by omega); have h3 := hother0 3 (by omega); have h4 := hother0 4 (by omega)
          rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl
          · rw [h1 (by omega), h2 (by omega), h3 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
          · rw [h0 (by omega), h2 (by omega), h3 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
          · rw [h0 (by omega), h1 (by omega), h3 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
          · rw [h0 (by omega), h1 (by omega), h2 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
          · rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
        -- e1: u - ZERO >= minV
        let isAvailOne := Nat.beq (maskPop avail) 1
        let minV := if isAvailOne then 2 else if hasBit req z then 1 else 0
        have hE1 : valZ' nxt - valZ' ZERO ≥ (Nat.add OFF minV : Int) - (OFF : Int) := by
          rw [hvalNxt, hZ0']
          simp only [minV]
          by_cases h1 : isAvailOne = true
          · simp only [h1, ↓reduceIte]
            have hge2 := pure_word_ge_two202 R.hno (R.pfP (c / 5)) (atomOf_atom R.fr (c % 5) (by omega))
              (atomOf_atom R.fr z hz) (hnn z hz) (hpureRow (Nat.eq_of_beq_eq_true h1))
            change rowVec off z - 0 ≥ (66 : Int) - 64; omega
          · simp only [h1, ↓reduceIte]
            by_cases h2 : hasBit req z = true
            · simp only [h2, ↓reduceIte]
              have hc10 : c < 10 := by
                apply Classical.byContradiction; intro hge
                have hreq0 := (hhiSpec (by omega)).2.2.2
                rw [hreq0] at h2
                rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> simp [hasBit] at h2
              have hpos := (hloPos hc10 z hz).mpr h2
              change rowVec off z - 0 ≥ (65 : Int) - 64; omega
            · simp only [h2, ↓reduceIte]
              have := hnn z hz; change rowVec off z - 0 ≥ (64 : Int) - 64; omega
        -- e2: pure word exact value
        let isSingleC := match maskSingle hc with | some _ => true | none => false
        have hE2 : ∀ e ∈ (if isAvailOne then
            if isSingleC then ⟨BETA, nxt, OFF⟩ :: ⟨nxt, BETA, OFF⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
            else ⟨BETA, nxt, Nat.sub OFF 1⟩ :: ⟨nxt, BETA, Nat.add OFF 1⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
          else (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)),
            e.u < Nat.add nxt 1 ∧ e.v < Nat.add nxt 1 ∧ valZ' e.u - valZ' e.v ≥ (e.w : Int) - (OFF : Int) := by
          have hE1all : ∀ e ∈ (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev),
              e.u < Nat.add nxt 1 ∧ e.v < Nat.add nxt 1 ∧ valZ' e.u - valZ' e.v ≥ (e.w : Int) - (OFF : Int) := by
            intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨by simp only [Nat.add_eq]; omega, by simp only [ZERO, Nat.add_eq]; omega, hE1⟩
            · exact hE0 e he'
          by_cases h1 : isAvailOne = true
          · simp only [h1, ↓reduceIte]
            have hpop1 : maskPop avail = 1 := Nat.eq_of_beq_eq_true h1
            have hpure := hpureRow hpop1
            by_cases hsc : isSingleC = true
            · simp only [hsc, ↓reduceIte]
              have hsgC : maskSingle hc = some z := by
                cases hms : maskSingle hc with
                | none => simp [isSingleC, hms] at hsc
                | some z0 =>
                  obtain ⟨hz0, _, hall0⟩ := maskSingle_some hms
                  have hge2 := pure_word_ge_two202 R.hno (R.pfP (c / 5)) (atomOf_atom R.fr (c % 5) (by omega))
                    (atomOf_atom R.fr z hz) (hnn z hz) hpure
                  have hbz := hsup.2.2.2.2 c hc20 z hz (hposUse z hz (by omega))
                  have hzz0 : z = z0 := (hall0 z hz).mp hbz
                  exact congrArg some hzz0.symm
              obtain ⟨_, hent⟩ := single_of_maskSingle_hi R hsup hc20 hsgC
              have heqB := ((pure_return_eq202 R.fr hz).mp hent).2.2
              have hczEq : rowVec off z = (betaOf R.fr z : Int) := by
                have hpos := (atomOf_atom R.fr z hz).2.1
                have hmul : (rowVec off z - betaOf R.fr z) * atomOf a x i j k z = 0 := by
                  simp only [Int.sub_mul]; omega
                rcases Int.mul_eq_zero.mp hmul with h0 | h0 <;> omega
              intro e he
              rcases List.mem_cons.mp he with rfl | he1
              · refine ⟨by simp only [BETA, Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
                rw [hZB', hvalNxt, hczEq]; simp [OFF]
              · rcases List.mem_cons.mp he1 with rfl | he2
                · refine ⟨by simp only [Nat.add_eq]; omega, by simp only [BETA, Nat.add_eq]; omega, ?_⟩
                  rw [hZB', hvalNxt, hczEq]; simp [OFF]
                · exact hE1all e he2
            · simp only [hsc, ↓reduceIte]
              -- Not singleC -> relaxed must be false (if relaxed=true then avail=hc so maskPop hc=1 -> isSingleC=true!)
              have hrelF : relaxed = false := by
                cases hr : relaxed
                · rfl
                · exfalso
                  have hpopHc : maskPop hc = 1 := by simpa [avail, hr] using hpop1
                  obtain ⟨z0, _, hsg0⟩ := (maskPop_eq_one_iff (hsup.2.2.1 c hc20).2).mp hpopHc
                  exact hsc (by change (match maskSingle hc with | some _ => true | none => false) = true; rw [hsg0])
              have hc10 : c < 10 := by
                apply Classical.byContradiction; intro hge
                have : relaxed = true := by simp [relaxed, Nat.ble_eq.mpr (by omega : 10 ≤ c)]
                rw [this] at hrelF; simp at hrelF
              have hnotSt03 : ¬ (stage = 0 ∧ maskPop (getAtD tab c 0) = 3) := by
                rintro ⟨hst0, hmp3⟩
                have : relaxed = true := by
                  simp [relaxed, hc, hpref c hc10, hst0, hmp3, Nat.beq_refl]
                rw [this] at hrelF; simp at hrelF
              have hreqEq : req = bitOf z := by
                have hpopR : maskPop req = 1 := by simpa [avail, hrelF] using hpop1
                have hreqLt := (R.hwordsReal c hc10 req (hloSpec hc10)).1
                obtain ⟨z0, hz0, hsg0⟩ := (maskPop_eq_one_iff hreqLt).mp hpopR
                obtain ⟨_, hreqB, hall0⟩ := maskSingle_some hsg0
                have hbz : hasBit req z = true := by
                  have h1 : hasBit avail z = true := havZ
                  simpa [avail, hrelF] using h1
                have hz0eq : z = z0 := (hall0 z hz).mp hbz; subst z0; exact hreqB
              have hns : ¬ S.Single (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k z) := by
                intro hsg
                have hhcEq : hc = bitOf z := by
                  apply mask_lt32_ext (hsup.2.2.1 c hc20).2
                    (by rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> decide)
                  intro t ht
                  rw [hpref c hc10]
                  cases hbt : hasBit (bitOf z) t
                  · cases hat : hasBit (getAtD tab c 0) t
                    · rfl
                    · exfalso
                      have hut := (R.htabExact c hc10 t ht).mp hat
                      have := atomOf_inj R.fr ht hz (hsg _ (atomOf_atom R.fr t ht) hut)
                      subst this; rw [(hasBit_bitOf hz hz).mpr rfl] at hbt; simp at hbt
                  · have := (hasBit_bitOf hz ht).mp hbt; subst this
                    exact (R.htabExact c hc10 z hz).mpr (S.atSingle (R.pfP (c / 5)).1 (atomOf_atom R.fr (c % 5) (by omega)) hsg)
                have hms : maskSingle hc = some z := by
                  rw [hhcEq]; rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> rfl
                exact hsc (by simp [isSingleC, hms])
              have hnomix := R.hpureNoMix c hc10 req (hloSpec hc10) (by simpa [avail, hrelF] using hpop1) hnotSt03 z hz hreqEq
              have hczEq := pure_word_in_multi_eq_crit202 R.fr hz hns hnomix (hnn z hz) hpure
              intro e he
              rcases List.mem_cons.mp he with rfl | he1
              · refine ⟨by simp only [BETA, Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
                rw [hZB', hvalNxt, hczEq]; change (betaOf R.fr z : Int) - (betaOf R.fr z + 1) ≥ (63 : Int) - 64; omega
              · rcases List.mem_cons.mp he1 with rfl | he2
                · refine ⟨by simp only [Nat.add_eq]; omega, by simp only [BETA, Nat.add_eq]; omega, ?_⟩
                  rw [hZB', hvalNxt, hczEq]; change ((betaOf R.fr z : Int) + 1) - betaOf R.fr z ≥ (65 : Int) - 64; omega
                · exact hE1all e he2
          · simp only [h1, ↓reduceIte]; exact hE1all
        -- e3: upper bounds from sameLayerSingle, missK, missB
        let layer := Nat.div c 5
        let inp := Nat.mod c 5
        let lsM := match layer with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3
        let sameLayerSingle := !(Nat.beq (maskSub lsM (bitOf inp)) 0)
        let missK := !(maskSubEq kMask hc)
        let distinct :=
          (Nat.ble c 9 && !isSingleC) ||
          (Nat.ble 10 c && inXY) ||
          (Nat.beq kPop 2 && !(hasBit kMask inp))
        let missB := !(maskSubEq bMask hc) || (inXY && Nat.beq (maskPop hc) 2)
        have hltBeta : sameLayerSingle = true ∨ (missK = true ∧ distinct = true) →
            rowVec off z ≤ (betaOf R.fr z : Int) - 1 := by
          obtain ⟨restM, hrestM, hfac⟩ := split_atom_rest R.fr (rowVec off) hnn hveq hz
          rintro (hsls | ⟨hmk, hdis⟩)
          · -- sameLayerSingle = true
            have hne0 : maskSub lsM (bitOf inp) ≠ 0 := by
              intro h0; simp [sameLayerSingle, h0] at hsls
            have hexB : ∃ b, b < 5 ∧ hasBit (maskSub lsM (bitOf inp)) b = true := by
              apply Classical.byContradiction; intro hno
              apply hne0
              apply mask_lt32_ext (maskSub_lt32 _ _) (by omega)
              intro t ht
              cases hb : hasBit (maskSub lsM (bitOf inp)) t
              · rcases hasBit_lt5_cases ht with rfl | rfl | rfl | rfl | rfl <;> rfl
              · exact absurd ⟨t, ht, hb⟩ hno
            obtain ⟨b, hbLt, hbb⟩ := hexB
            rw [hasBit_maskSub hbLt, Bool.and_eq_true, Bool.not_eq_true'] at hbb
            have hneBI : b ≠ inp := fun e => by
              subst e; rw [(hasBit_bitOf hbLt hbLt).mpr rfl] at hbb; simp at hbb
            have hentB : S.Entry (pfOf4 p q r s (c / 5)) (atomOf a x i j k b) (atomOf a x i j k z) := by
              have hl : c / 5 = 0 ∨ c / 5 = 1 ∨ c / 5 = 2 ∨ c / 5 = 3 := by omega
              rcases hl with hl | hl | hl | hl
              · have hl' : layer = 0 := hl
                have := hscan.hl0 b hbLt (by simpa [lsM, hl'] using hbb.1); rwa [hl]
              · have hl' : layer = 1 := hl
                have := hscan.hl1 b hbLt (by simpa [lsM, hl'] using hbb.1); rwa [hl]
              · have hl' : layer = 2 := hl
                have := hscan.hl2 b hbLt (by simpa [lsM, hl'] using hbb.1); rwa [hl]
              · have hl' : layer = 3 := hl
                have := hscan.hl3 b hbLt (by simpa [lsM, hl'] using hbb.1); rwa [hl]
            have hneAt : atomOf a x i j k (c % 5) ≠ atomOf a x i j k b := fun e =>
              hneBI (atomOf_inj R.fr (by omega) hbLt e).symm
            exact coeff_lt_beta_same_layer202 R.fr hz (atomOf_atom R.fr (c % 5) (by omega))
              (atomOf_atom R.fr b hbLt) hneAt hentB hrestM hfac
          · -- missK ∧ distinct
            have hsubF : maskSubEq kMask hc = false := by simp [missK] at hmk; exact hmk
            have hexK : ∃ b, b < 5 ∧ hasBit kMask b = true ∧ hasBit hc b = false := by
              apply Classical.byContradiction; intro hno
              have ht : maskSubEq kMask hc = true := maskSubEq_iff.mpr (fun b hb hbk => by
                cases hbh : hasBit hc b
                · exact absurd ⟨b, hb, hbk, hbh⟩ hno
                · rfl)
              rw [ht] at hsubF; simp at hsubF
            obtain ⟨b, hbLt, hbk, hbhF⟩ := hexK
            obtain ⟨g, hentK⟩ := hkMask b hbLt hbk
            have hnotUse : ¬ S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k b) := fun hu => by
              have := hsup.2.2.2.2 c hc20 b hbLt hu; simp [hc, hbhF] at this
            have hnd : pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5) ≠ (betaOf R.fr z : Int) * atomOf a x i j k z := by
              intro hEqD
              have hentC : S.Entry (pfOf4 p q r s (c / 5)) (atomOf a x i j k (c % 5)) (atomOf a x i j k z) :=
                (pure_return_eq202 R.fr hz).mpr ⟨R.pfP (c / 5), atomOf_atom R.fr (c % 5) (by omega), hEqD⟩
              simp only [distinct, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hdis
              rcases hdis with (⟨hle9, hnsC⟩ | ⟨hge10, hxy⟩) | ⟨hkp2, hni⟩
              · have hc10 : c < 10 := by have := Nat.le_of_ble_eq_true hle9; omega
                have hhcEq : hc = bitOf z := by
                  apply mask_lt32_ext (hsup.2.2.1 c hc20).2
                    (by rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> decide)
                  intro t ht; rw [hpref c hc10]
                  cases hbt : hasBit (bitOf z) t
                  · cases hat : hasBit (getAtD tab c 0) t
                    · rfl
                    · exfalso
                      have hut := (R.htabExact c hc10 t ht).mp hat
                      have := atomOf_inj R.fr ht hz (hentC.2.2 _ (atomOf_atom R.fr t ht) hut)
                      subst this; rw [(hasBit_bitOf hz hz).mpr rfl] at hbt; simp at hbt
                  · have := (hasBit_bitOf hz ht).mp hbt; subst this
                    exact (R.htabExact c hc10 z hz).mpr (S.atSingle hentC.1.1 hentC.2.1 hentC.2.2)
                have hms : maskSingle hc = some z := by
                  rw [hhcEq]; rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> rfl
                simp [isSingleC, hms] at hnsC
              · have hcge10 : 10 ≤ c := Nat.le_of_ble_eq_true hge10
                obtain ⟨hst2, hne12, hne15, _⟩ := hhiSpec hcge10
                obtain ⟨c0, hc0, hsg0⟩ := hscan.hxy hxy
                rw [hpref c0 hc0] at hsg0
                obtain ⟨y, hy, _, hstOnly, hstOwn⟩ := R.hstamp
                rcases hstOnly c0 hc0 z hsg0 with rfl | rfl
                · -- z = 1 (x): by R.htwo, atom (c%5) = a or i
                  rcases R.htwo 1 (by omega) p a r i (pfOf4 p q r s (c / 5)) (atomOf a x i j k (c % 5))
                      R.hpa R.hri hentC with e1 | e2 | e3
                  · exact absurd (atomOf_inj R.fr (by omega : 0 < 5) (by omega : 2 < 5) e1) (by omega)
                  · have hc0' : c % 5 = 0 := (atomOf_inj R.fr (by omega : 0 < 5) (by omega) e2).symm
                    have hd23 : c / 5 = 2 ∨ c / 5 = 3 := by omega
                    rcases hd23 with hd2 | hd3
                    · -- r + a = D_x = r + i -> a = i, impossible
                      have hr1 := ((pure_return_eq202 R.fr (by omega : 1 < 5)).mp R.hri).2.2
                      rw [hd2, hc0'] at hEqD; simp only [pfOf4, atomOf] at hEqD hr1
                      exact absurd (atomOf_inj R.fr (by omega : 0 < 5) (by omega : 2 < 5) (by simp only [atomOf]; omega)) (by omega)
                    · omega
                  · have hc2' : c % 5 = 2 := (atomOf_inj R.fr (by omega : 2 < 5) (by omega) e3).symm
                    have hd23 : c / 5 = 2 ∨ c / 5 = 3 := by omega
                    rcases hd23 with hd2 | hd3
                    · omega
                    · -- s + i = D_x = r + i -> s = r, contradicts hstageF
                      have hr1 := ((pure_return_eq202 R.fr (by omega : 1 < 5)).mp R.hri).2.2
                      rw [hd3, hc2'] at hEqD; simp only [pfOf4, atomOf] at hEqD hr1
                      exact R.hstageF hst2 (by omega)
                · -- z = y: hstOwn says pfOf4 (c/5) = p ∨ q, contradicts hrNotPQ
                  have hpq' := hstOwn _ _ hentC
                  have hd23 : c / 5 = 2 ∨ c / 5 = 3 := by omega
                  rcases hd23 with hd2 | hd3
                  · rw [hd2] at hpq'; simp only [pfOf4] at hpq'
                    rcases hpq' with h1 | h2
                    · exact R.hrNotPQ.1 h1
                    · exact R.hrNotPQ.2 h2
                  · rw [hd3] at hpq'; simp only [pfOf4] at hpq'
                    have hpqE := R.hpq; have hrsE := R.hrs
                    rcases hpq' with h1 | h2
                    · exact R.hrNotPQ.2 (by omega)
                    · exact R.hrNotPQ.1 (by omega)
              · -- kPop = 2 ∧ !hasBit kMask inp
                obtain ⟨u1, u2, hmp⟩ := (maskPop_eq_two_iff hkMaskLt).mp (Nat.eq_of_beq_eq_true hkp2)
                obtain ⟨hu1, hu2, h12, _, hallP⟩ := maskPair_some hmp
                obtain ⟨g1, hent1⟩ := hkMask u1 hu1 ((hallP u1 hu1).mpr (.inl rfl))
                obtain ⟨g2, hent2⟩ := hkMask u2 hu2 ((hallP u2 hu2).mpr (.inr rfl))
                rcases R.htwo z hz g1 _ g2 _ _ _ hent1 hent2 hentC with e1 | e2 | e3
                · exact h12 (atomOf_inj R.fr hu1 hu2 e1)
                · have hiu1 : c % 5 = u1 := (atomOf_inj R.fr hu1 (by omega) e2).symm
                  have := (hallP u1 hu1).mpr (.inl rfl)
                  simp only [inp] at hni; change hasBit kMask (c % 5) = false at hni
                  rw [hiu1, this] at hni; simp at hni
                · have hiu2 : c % 5 = u2 := (atomOf_inj R.fr hu2 (by omega) e3).symm
                  have := (hallP u2 hu2).mpr (.inr rfl)
                  simp only [inp] at hni; change hasBit kMask (c % 5) = false at hni
                  rw [hiu2, this] at hni; simp at hni
            exact coeff_lt_beta_missing_K202 R.fr hz hentK hnd hnotUse hrestM hfac
        have hleBeta : missK = true ∨ missB = true → rowVec off z ≤ (betaOf R.fr z : Int) := by
          obtain ⟨restM, hrestM, hfac⟩ := split_atom_rest R.fr (rowVec off) hnn hveq hz
          rintro (hmk | hmb)
          · have hsubF : maskSubEq kMask hc = false := by simp [missK] at hmk; exact hmk
            have hexK : ∃ b, b < 5 ∧ hasBit kMask b = true ∧ hasBit hc b = false := by
              apply Classical.byContradiction; intro hno
              have ht : maskSubEq kMask hc = true := maskSubEq_iff.mpr (fun b hb hbk => by
                cases hbh : hasBit hc b
                · exact absurd ⟨b, hb, hbk, hbh⟩ hno
                · rfl)
              rw [ht] at hsubF; simp at hsubF
            obtain ⟨b, hbLt, hbk, hbhF⟩ := hexK
            obtain ⟨g, hentK⟩ := hkMask b hbLt hbk
            have hnotUse : ¬ S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k b) := fun hu => by
              have := hsup.2.2.2.2 c hc20 b hbLt hu; simp [hc, hbhF] at this
            exact coeff_le_beta_missing_K202 R.fr hz hentK hnotUse hrestM hfac
          · simp only [missB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hmb
            rcases hmb with hsubF | ⟨hxy, hmp2⟩
            · have hexB : ∃ t, t < 5 ∧ hasBit bMask t = true ∧ hasBit hc t = false := by
                apply Classical.byContradiction; intro hno
                have ht : maskSubEq bMask hc = true := maskSubEq_iff.mpr (fun t ht hbt => by
                  cases hbh : hasBit hc t
                  · exact absurd ⟨t, ht, hbt, hbh⟩ hno
                  · rfl)
                rw [ht] at hsubF; simp at hsubF
              obtain ⟨t, htLt, hbt, hbhF⟩ := hexB
              have hct := hbMask t htLt hbt
              have hnotUse : ¬ S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k t) := fun hu => by
                have := hsup.2.2.2.2 c hc20 t htLt hu; simp [hc, hbhF] at this
              exact coeff_le_beta_missing_C202 R.fr hz hct hnotUse hrestM hfac
            · obtain ⟨u1, u2, hmp⟩ := (maskPop_eq_two_iff (hsup.2.2.1 c hc20).2).mp (Nat.eq_of_beq_eq_true hmp2)
              obtain ⟨hu1, hu2, _, _, hallP⟩ := maskPair_some hmp
              obtain ⟨t, htA, hct, hne1, hne2⟩ := hinXY_crit hxy (atomOf a x i j k u1) (atomOf a x i j k u2)
              obtain ⟨w, hw, rfl⟩ := atomOf_surj R.fr htA
              have hnotUse : ¬ S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k w) := fun hu => by
                have hb := hsup.2.2.2.2 c hc20 w hw hu
                rcases (hallP w hw).mp hb with rfl | rfl
                · exact hne1 rfl
                · exact hne2 rfl
              exact coeff_le_beta_missing_C202 R.fr hz hct hnotUse hrestM hfac
        -- Combine e3
        have hE3 : ∀ e ∈ (if sameLayerSingle || (missK && distinct) then
            ⟨BETA, nxt, Nat.add OFF 1⟩ :: (if isAvailOne then
              if isSingleC then ⟨BETA, nxt, OFF⟩ :: ⟨nxt, BETA, OFF⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
              else ⟨BETA, nxt, Nat.sub OFF 1⟩ :: ⟨nxt, BETA, Nat.add OFF 1⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
            else (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev))
          else if missK || missB then
            ⟨BETA, nxt, OFF⟩ :: (if isAvailOne then
              if isSingleC then ⟨BETA, nxt, OFF⟩ :: ⟨nxt, BETA, OFF⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
              else ⟨BETA, nxt, Nat.sub OFF 1⟩ :: ⟨nxt, BETA, Nat.add OFF 1⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
            else (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev))
          else (if isAvailOne then
              if isSingleC then ⟨BETA, nxt, OFF⟩ :: ⟨nxt, BETA, OFF⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
              else ⟨BETA, nxt, Nat.sub OFF 1⟩ :: ⟨nxt, BETA, Nat.add OFF 1⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
            else (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev))),
            e.u < Nat.add nxt 1 ∧ e.v < Nat.add nxt 1 ∧ valZ' e.u - valZ' e.v ≥ (e.w : Int) - (OFF : Int) := by
          by_cases hA : (sameLayerSingle || (missK && distinct)) = true
          · simp only [hA, ↓reduceIte]
            intro e he; rcases List.mem_cons.mp he with rfl | he'
            · refine ⟨by simp only [BETA, Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
              rw [hZB', hvalNxt]
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hA
              have := hltBeta hA; simp [OFF, Nat.add_eq]; omega
            · exact hE2 e he'
          · simp only [hA, ↓reduceIte]
            by_cases hB : (missK || missB) = true
            · simp only [hB, ↓reduceIte]
              intro e he; rcases List.mem_cons.mp he with rfl | he'
              · refine ⟨by simp only [BETA, Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
                rw [hZB', hvalNxt]
                simp only [Bool.or_eq_true] at hB
                have := hleBeta hB; simp [OFF]; omega
              · exact hE2 e he'
            · simp only [hB, ↓reduceIte]; exact hE2
        -- e4: transfer edges
        let moving := if Nat.beq layer 0 || Nat.beq layer 3 then 2 else 0
        let targetIdx := if Nat.ble c 9 then Nat.add c 10 else Nat.sub c 10
        let target := getAtD hi targetIdx 0
        let singleIsMoving := match maskSingle hc with | some z' => Nat.beq z' moving | none => false
        have htrInfo : moving < 5 ∧ targetIdx < 20 ∧ targetIdx % 5 = c % 5 ∧
            ∃ other, other < 5 ∧
              pfOf4 p q r s (c / 5) + atomOf a x i j k other =
                pfOf4 p q r s (targetIdx / 5) + atomOf a x i j k moving := by
          have hl : c / 5 = 0 ∨ c / 5 = 1 ∨ c / 5 = 2 ∨ c / 5 = 3 := by omega
          rcases hl with hl | hl | hl | hl
          · have hble : Nat.ble c 9 = true := Nat.ble_eq.mpr (by omega)
            have hl' : layer = 0 := hl
            have hm : moving = 2 := by simp [moving, hl']
            have ht : targetIdx = c + 10 := by simp [targetIdx, hble, Nat.add_eq]
            refine ⟨by omega, by omega, by omega, 0, by omega, ?_⟩
            rw [hl, hm, ht, show (c + 10) / 5 = 2 by omega]; simp only [pfOf4, atomOf]; exact hpar
          · have hble : Nat.ble c 9 = true := Nat.ble_eq.mpr (by omega)
            have hl' : layer = 1 := hl
            have hm : moving = 0 := by simp [moving, hl']
            have ht : targetIdx = c + 10 := by simp [targetIdx, hble, Nat.add_eq]
            refine ⟨by omega, by omega, by omega, 2, by omega, ?_⟩
            rw [hl, hm, ht, show (c + 10) / 5 = 3 by omega]; simp only [pfOf4, atomOf]; exact hqis
          · have hble : Nat.ble c 9 = false := by
              cases hb : Nat.ble c 9; rfl; have := Nat.le_of_ble_eq_true hb; omega
            have hl' : layer = 2 := hl
            have hm : moving = 0 := by simp [moving, hl']
            have ht : targetIdx = c - 10 := by simp [targetIdx, hble, Nat.sub_eq]
            refine ⟨by omega, by omega, by omega, 2, by omega, ?_⟩
            rw [hl, hm, ht, show (c - 10) / 5 = 0 by omega]; simp only [pfOf4, atomOf]; exact hpar.symm
          · have hble : Nat.ble c 9 = false := by
              cases hb : Nat.ble c 9; rfl; have := Nat.le_of_ble_eq_true hb; omega
            have hl' : layer = 3 := hl
            have hm : moving = 2 := by simp [moving, hl']
            have ht : targetIdx = c - 10 := by simp [targetIdx, hble, Nat.sub_eq]
            refine ⟨by omega, by omega, by omega, 0, by omega, ?_⟩
            rw [hl, hm, ht, show (c - 10) / 5 = 1 by omega]; simp only [pfOf4, atomOf]; exact hqis.symm
        obtain ⟨hmovLt, htgt20, htgtMod, other, hothLt, htrEq⟩ := htrInfo
        let e2List := if isAvailOne then
            if isSingleC then ⟨BETA, nxt, OFF⟩ :: ⟨nxt, BETA, OFF⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
            else ⟨BETA, nxt, Nat.sub OFF 1⟩ :: ⟨nxt, BETA, Nat.add OFF 1⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
          else (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
        let e3List := if sameLayerSingle || (missK && distinct) then ⟨BETA, nxt, Nat.add OFF 1⟩ :: e2List
          else if missK || missB then ⟨BETA, nxt, OFF⟩ :: e2List
          else e2List
        have hE4_all : ∀ e ∈ (if !(Nat.beq z moving) && !(hasBit target z) && (hasBit req moving || singleIsMoving) then
            ⟨ZERO, nxt, OFF⟩ :: e3List
          else if Nat.beq z moving && !(hasBit target z) then
            ⟨ZERO, nxt, Nat.sub OFF 1⟩ :: e3List
          else e3List),
            e.u < Nat.add nxt 1 ∧ e.v < Nat.add nxt 1 ∧ valZ' e.u - valZ' e.v ≥ (e.w : Int) - (OFF : Int) := by
          by_cases hC1 : (!(Nat.beq z moving) && !(hasBit target z) && (hasBit req moving || singleIsMoving)) = true
          · simp only [hC1, ↓reduceIte]
            intro e he; rcases List.mem_cons.mp he with rfl | he'
            · refine ⟨by simp only [ZERO, Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
              rw [hZ0', hvalNxt]
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hC1
              obtain ⟨⟨hneM, hntZ⟩, hreqOrS⟩ := hC1
              have hneZM : z ≠ moving := fun eq => by subst eq; simp [Nat.beq_refl] at hneM
              have hnotTgt : ¬ S.Uses (pfOf4 p q r s (targetIdx / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k z) := fun hu => by
                rw [← htgtMod] at hu
                have := hsup.2.2.2.2 targetIdx htgt20 z hz hu; simp [target, hntZ] at this
              have hcmov : 1 ≤ rowVec off moving := by
                rcases hreqOrS with hrm | hsm
                · have hc10 : c < 10 := by
                    apply Classical.byContradiction; intro hge
                    have hreq0 := (hhiSpec (by omega)).2.2.2
                    rw [hreq0] at hrm
                    rcases hasBit_lt5_cases hmovLt with hm0 | hm0 | hm0 | hm0 | hm0 <;> rw [hm0] at hrm <;> simp [hasBit] at hrm
                  have := (hloPos hc10 moving hmovLt).mpr hrm; omega
                · cases hms : maskSingle hc with
                  | none =>
                    change (match maskSingle hc with | some z' => Nat.beq z' moving | none => false) = true at hsm
                    rw [hms] at hsm; simp at hsm
                  | some z' =>
                    change (match maskSingle hc with | some z' => Nat.beq z' moving | none => false) = true at hsm
                    rw [hms] at hsm
                    have hzeq : z' = moving := Nat.eq_of_beq_eq_true hsm; subst z'
                    obtain ⟨_, _, hall0⟩ := maskSingle_some hms
                    obtain ⟨z1, hz1, hu1⟩ := exists_atom_uses202 R.fr (R.pfP (c / 5)) (atomOf_atom R.fr (c % 5) (by omega))
                    -- Any nonzero coordinate must be moving, and sum > 0 so rowVec off moving >= 1
                    have hother0 : ∀ t, t < 5 → t ≠ moving → rowVec off t = 0 := fun t ht hne => by
                      have := hnn t ht; apply Classical.byContradiction; intro hne0
                      exact hne ((hall0 t ht).mp (hsup.2.2.2.2 c hc20 t ht (hposUse t ht (by omega))))
                    have hposV : 0 < pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5) := by
                      have := S.pfPositive (R.pfP (c / 5)).1; have := (atomOf_atom R.fr (c % 5) (by omega)).2.1; omega
                    have hnnM := hnn moving hmovLt
                    apply Classical.byContradiction; intro hlt1
                    have hzm : rowVec off moving = 0 := by omega
                    have hallZ : ∀ t, t < 5 → rowVec off t = 0 := fun t ht =>
                      if heq : t = moving then heq ▸ hzm else hother0 t ht heq
                    rw [hallZ 0 (by omega), hallZ 1 (by omega), hallZ 2 (by omega),
                        hallZ 3 (by omega), hallZ 4 (by omega)] at hveq
                    simp only [Int.zero_mul, Int.add_zero] at hveq
                    omega
              obtain ⟨restM, hrestM, hfac⟩ := split_two_atom_rest R.fr (rowVec off) hnn hveq hmovLt hz hneZM.symm
              have hcz0 := transfer_other_eq_zero202 htrEq (atomOf_atom R.fr other hothLt)
                (atomOf_atom R.fr moving hmovLt) (atomOf_atom R.fr z hz) hnotTgt hcmov (hnn z hz) hrestM hfac
              simp [OFF, hcz0]
            · exact hE3 e he'
          · simp only [hC1, ↓reduceIte]
            by_cases hC2 : (Nat.beq z moving && !(hasBit target z)) = true
            · simp only [hC2, ↓reduceIte]
              intro e he; rcases List.mem_cons.mp he with rfl | he'
              · refine ⟨by simp only [ZERO, Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
                rw [hZ0', hvalNxt]
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC2
                have hzm : z = moving := Nat.eq_of_beq_eq_true hC2.1
                have hnotTgt : ¬ S.Uses (pfOf4 p q r s (targetIdx / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k moving) := fun hu => by
                  rw [← htgtMod, ← hzm] at hu
                  have := hsup.2.2.2.2 targetIdx htgt20 z hz hu; simp [target, hC2.2] at this
                obtain ⟨restM, hrestM, hfac⟩ := split_atom_rest R.fr (rowVec off) hnn hveq hmovLt
                have hle1 := transfer_moving_le_one202 htrEq (atomOf_atom R.fr other hothLt)
                  (atomOf_atom R.fr moving hmovLt) hnotTgt hrestM hfac
                rw [hzm]; simp [OFF]; omega
              · exact hE3 e he'
            · simp only [hC2, ↓reduceIte]; exact hE3
        -- Recurse via ih
        apply ih (off + 1) (Nat.add nxt 1) (nxt :: varsRev) _ valZ' hrem'
          (by simp; omega) (by simp only [Nat.add_eq]; omega) hZ0' hZB'
        · intro idx v hidx hget
          rw [hrevCons] at hget
          by_cases hlt : idx < off
          · rw [getAt_append_left _ _ _ (by simp [hlen]; omega)] at hget
            rw [hvalOld v (hVlt idx v hlt hget)]
            exact hV idx v hlt hget
          · have heq : idx = off := by omega
            subst heq
            rw [getAt_append_right _ _ _ (by simp [hlen])] at hget
            simp [hlen, getAt] at hget; subst hget; exact hvalNxt
        · intro idx v hidx hget
          rw [hrevCons] at hget
          by_cases hlt : idx < off
          · rw [getAt_append_left _ _ _ (by simp [hlen]; omega)] at hget
            have := hVlt idx v hlt hget; simp [Nat.add_eq]; omega
          · have heq : idx = off := by omega
            subst heq
            rw [getAt_append_right _ _ _ (by simp [hlen])] at hget
            simp [hlen, getAt] at hget; subst hget; simp [Nat.add_eq]
        · exact hE4_all
      · -- !(hasBit avail z) = true: assign ZERO
        have hhavF : hasBit (if Nat.ble 10 c || (Nat.beq stage 0 && Nat.beq (maskPop (getAtD hi c 0)) 3)
            then getAtD hi c 0 else req) z = false := Bool.eq_false_iff.mpr havZ
        simp only [hhavF, Bool.not_false, ↓reduceIte]
        have hzeroOff := havailZ_zero hhavF
        apply ih (off + 1) nxt (ZERO :: varsRev) esRev valZ hrem'
          (by simp; omega) hnxt2 hZ0 hZB
        · intro idx v hidx hget
          rw [hrevCons] at hget
          by_cases hlt : idx < off
          · rw [getAt_append_left _ _ _ (by simp [hlen]; omega)] at hget
            exact hV idx v hlt hget
          · have heq : idx = off := by omega
            subst heq
            rw [getAt_append_right _ _ _ (by simp [hlen])] at hget
            simp [hlen, getAt] at hget; subst hget; rw [hZ0, hzeroOff]
        · intro idx v hidx hget
          rw [hrevCons] at hget
          by_cases hlt : idx < off
          · rw [getAt_append_left _ _ _ (by simp [hlen]; omega)] at hget
            exact hVlt idx v hlt hget
          · have heq : idx = off := by omega
            subst heq
            rw [getAt_append_right _ _ _ (by simp [hlen])] at hget
            simp [hlen, getAt] at hget; subst hget; simp [ZERO]; omega
        · exact hE
  -- Apply hgo with initial valZ0
  let valZ0 : Nat → Int := fun v => if v = BETA then (betaOf R.fr z : Int) else 0
  have hinitE : ∀ e ∈ ([⟨BETA, ZERO, Nat.add OFF 1⟩] : List Edge),
      e.u < 2 ∧ e.v < 2 ∧ valZ0 e.u - valZ0 e.v ≥ (e.w : Int) - (OFF : Int) := by
    intro e he; simp at he; subst he
    refine ⟨by simp [BETA], by simp [ZERO], ?_⟩
    simp only [valZ0, BETA, ZERO, ↓reduceIte, Nat.one_ne_zero, OFF, Nat.add_eq]
    have := betaOf_pos R.fr z hz; omega
  have hres := hgo 0 (singleRawRows words stage isMid) 2 [] [⟨BETA, ZERO, Nat.add OFF 1⟩] valZ0
    (fun j _ => by simp) rfl (by omega) (by simp [valZ0, ZERO, BETA]) (by simp [valZ0, BETA])
    (fun idx _ h => by omega) (fun idx _ h => by omega) hinitE
  simpa only [Nat.zero_add] using hres

/-- **Master 1-Colour Soundness Theorem**:
    If `S` realizes a 1-colour case (`SingleRealized`) and `checkSingleCase` returns `true`,
    then `False`. Covers `U3-Mid`, `U3-Thin`, `E102`, and `E99-M`. -/
theorem checkSingleCase_sound {S : NS} {a x i j k p q r s : Int}
    {tab : List Nat} {splitMask : Nat} {words : List (List Nat)}
    {stage : Nat} {isMid : Bool} {trace : List Step}
    (R : SingleRealized S a x i j k p q r s tab splitMask words stage isMid)
    (hchk : checkSingleCase tab splitMask words stage isMid trace = true) : False := by
  unfold checkSingleCase buildSingle at hchk
  dsimp only at hchk
  have hsup := computeSupport20_sound R
  have hpref := computeSupport20_hi_prefix tab words (Nat.beq stage 0) R.htabLen
  let lh := computeSupport20 tab words (Nat.beq stage 0)
  let lo := lh.1
  let hi := lh.2
  by_cases hbad : supportBad lo hi = true
  · exact supportBad_false R hsup hbad
  · have hbadF : supportBad lo hi = false := Bool.eq_false_iff.mpr hbad
    have hchk' : checkTrace
        ⟨layersSingle isMid, fVecSingle isMid, hi,
         zipRows5 (singleRawRows words stage isMid)
           (buildSingleAxis lo hi splitMask stage (singleRawRows words stage isMid) 0).1
           (buildSingleAxis lo hi splitMask stage (singleRawRows words stage isMid) 1).1
           (buildSingleAxis lo hi splitMask stage (singleRawRows words stage isMid) 2).1
           (buildSingleAxis lo hi splitMask stage (singleRawRows words stage isMid) 3).1
           (buildSingleAxis lo hi splitMask stage (singleRawRows words stage isMid) 4).1⟩
        ⟨(buildSingleAxis lo hi splitMask stage (singleRawRows words stage isMid) 0).2,
         (buildSingleAxis lo hi splitMask stage (singleRawRows words stage isMid) 1).2,
         (buildSingleAxis lo hi splitMask stage (singleRawRows words stage isMid) 2).2,
         (buildSingleAxis lo hi splitMask stage (singleRawRows words stage isMid) 3).2,
         (buildSingleAxis lo hi splitMask stage (singleRawRows words stage isMid) 4).2⟩
        trace = true := by
      change (match (if supportBad lo hi then _ else _) with | (true, _, _) => true | (false, cfg, edges) => checkTrace cfg edges trace) = true at hchk
      rw [hbadF] at hchk
      exact hchk
    -- Extract a uniform rowVec function for all rows in singleRawRows
    let raw := singleRawRows words stage isMid
    have hrawEx : ∀ idx, ∃ v : Nat → Int,
        ∀ c req, getAt raw idx = some (c, req) →
          c < 20 ∧
          (c ≥ 10 → stage = 2 ∧ c ≠ 12 ∧ c ≠ 15 ∧ req = 0) ∧
          (c < 10 → req ∈ getAtD words c []) ∧
          (∀ z, z < 5 → 0 ≤ v z) ∧
          pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5) =
            v 0 * a + v 1 * x + v 2 * i + v 3 * j + v 4 * k ∧
          (∀ z, z < 5 → 0 < v z → S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k z)) ∧
          (c < 10 → ∀ z, z < 5 → (0 < v z ↔ hasBit req z = true)) := by
      intro idx
      cases hget : getAt raw idx with
      | none => exact ⟨fun _ => 0, fun _ _ h => by simp [hget] at h⟩
      | some cr =>
        obtain ⟨h1, h2, h3, v, hv1, hv2, hv3, hv4⟩ := singleRawRows_witness R cr (getAt_mem raw idx cr hget)
        refine ⟨v, fun c req h => ?_⟩
        have heq : cr = (c, req) := Option.some.inj h
        subst heq
        exact ⟨h1, h2, h3, hv1, hv2, hv3, hv4⟩
    let rowVec : Nat → Nat → Int := fun idx => Classical.choose (hrawEx idx)
    have hrowSpec : ∀ idx c req, getAt raw idx = some (c, req) →
        c < 20 ∧
        (c ≥ 10 → stage = 2 ∧ c ≠ 12 ∧ c ≠ 15 ∧ req = 0) ∧
        (c < 10 → req ∈ getAtD words c []) ∧
        (∀ z, z < 5 → 0 ≤ rowVec idx z) ∧
        pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5) =
          rowVec idx 0 * a + rowVec idx 1 * x + rowVec idx 2 * i + rowVec idx 3 * j + rowVec idx 4 * k ∧
        (∀ z, z < 5 → 0 < rowVec idx z → S.Uses (pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k z)) ∧
        (c < 10 → ∀ z, z < 5 → (0 < rowVec idx z ↔ hasBit req z = true)) :=
      fun idx => Classical.choose_spec (hrawEx idx)
    obtain ⟨v0Val, h0Z, h0B, h0R, h0E⟩ := buildSingleAxis_sound R hsup hpref rowVec hrowSpec (z := 0) (by omega)
    obtain ⟨v1Val, h1Z, h1B, h1R, h1E⟩ := buildSingleAxis_sound R hsup hpref rowVec hrowSpec (z := 1) (by omega)
    obtain ⟨v2Val, h2Z, h2B, h2R, h2E⟩ := buildSingleAxis_sound R hsup hpref rowVec hrowSpec (z := 2) (by omega)
    obtain ⟨v3Val, h3Z, h3B, h3R, h3E⟩ := buildSingleAxis_sound R hsup hpref rowVec hrowSpec (z := 3) (by omega)
    obtain ⟨v4Val, h4Z, h4B, h4R, h4E⟩ := buildSingleAxis_sound R hsup hpref rowVec hrowSpec (z := 4) (by omega)
    let val : Nat → Nat → Int := fun z =>
      match z with | 0 => v0Val | 1 => v1Val | 2 => v2Val | 3 => v3Val | _ => v4Val
    let B0 : Int := if isMid then p else S.F
    let B1 : Int := if isMid then 0 else p
    let B2 : Int := 0
    obtain ⟨hpar, hqis⟩ := R.edgeEq
    have hM : Model (atomOf a x i j k) (fun z => (betaOf R.fr z : Int)) val S.mem S.F B0 B1 B2 (pfOf4 p q r s)
        ⟨layersSingle isMid, fVecSingle isMid, hi,
         zipRows5 raw
           (buildSingleAxis lo hi splitMask stage raw 0).1
           (buildSingleAxis lo hi splitMask stage raw 1).1
           (buildSingleAxis lo hi splitMask stage raw 2).1
           (buildSingleAxis lo hi splitMask stage raw 3).1
           (buildSingleAxis lo hi splitMask stage raw 4).1⟩ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz; rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro z hz; rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro z hz; exact betaOf_pos R.fr z hz
      · intro t L hL
        have hmid := R.hmid; have hpq := R.hpq
        cases isMid
        · simp only [layersSingle, Bool.false_eq_true, ↓reduceIte, B0, B1, B2] at hL ⊢
          rcases t with _ | _ | _ | _ | t <;> simp only [getAt, Option.some.injEq] at hL
          · subst hL; simp [pfOf4, atomOf, OFF]
          · subst hL; simp [pfOf4, atomOf, OFF]; omega
          · subst hL; simp [pfOf4, atomOf, OFF]; omega
          · subst hL; simp [pfOf4, atomOf, OFF]; omega
          · simp at hL
        · simp only [layersSingle, ↓reduceIte, B0, B1, B2] at hL hmid ⊢
          rcases t with _ | _ | _ | _ | t <;> simp only [getAt, Option.some.injEq] at hL
          · subst hL; simp [pfOf4, atomOf, OFF]
          · subst hL; simp [pfOf4, atomOf, OFF]; omega
          · subst hL; simp [pfOf4, atomOf, OFF]; omega
          · subst hL; simp [pfOf4, atomOf, OFF]; omega
          · simp at hL
      · have hmid := R.hmid; have hpq := R.hpq
        cases isMid
        · simp [fVecSingle, B0, B1, B2, OFF]
        · simp only [↓reduceIte] at hmid; simp [fVecSingle, B0, B1, B2, OFF]; omega
      · intro idx row hrow
        obtain ⟨c, req, hget, hlay, hinp, hv0, hv1, hv2, hv3, hv4⟩ :=
          getAt_zipRows5 raw _ _ _ _ _ idx row
            (buildSingleAxis_len lo hi splitMask stage raw 0)
            (buildSingleAxis_len lo hi splitMask stage raw 1)
            (buildSingleAxis_len lo hi splitMask stage raw 2)
            (buildSingleAxis_len lo hi splitMask stage raw 3)
            (buildSingleAxis_len lo hi splitMask stage raw 4) hrow
        have hidxLt := getAt_lt_length raw idx (c, req) hget
        obtain ⟨_, _, _, _, hveq, _, _⟩ := hrowSpec idx c req hget
        rw [hlay, hinp]
        refine ⟨by change c % 5 < 5; omega, ?_⟩
        dsimp only [val]
        show pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5) =
          v0Val _ * _ + v1Val _ * _ + v2Val _ * _ + v3Val _ * _ + v4Val _ * _
        rw [h0R idx _ hidxLt hv0, h1R idx _ hidxLt hv1, h2R idx _ hidxLt hv2,
            h3R idx _ hidxLt hv3, h4R idx _ hidxLt hv4]
        simpa [atomOf] using hveq
      · intro c hnn; simpa [atomOf] using cone_sound202 R.fr c hnn
      · exact S.gap
      · intro t L hL; exact (R.pfP t).1.1
      · intro t L h zForb hL hh hzF hne hbitF
        have ht4 : t < 4 := by
          have := getAt_lt_length _ t L hL; cases isMid <;> simp [layersSingle] at this <;> omega
        have hc20 : Nat.add (Nat.mul 5 t) h < 20 := by change 5 * t + h < 20; omega
        intro hmem
        have huse : S.Uses (pfOf4 p q r s t + atomOf a x i j k h) (atomOf a x i j k zForb) := hmem
        have hd : (Nat.add (Nat.mul 5 t) h) / 5 = t := by change (5 * t + h) / 5 = t; omega
        have hm : (Nat.add (Nat.mul 5 t) h) % 5 = h := by change (5 * t + h) % 5 = h; omega
        have hb := hsup.2.2.2.2 (Nat.add (Nat.mul 5 t) h) hc20 zForb hzF (by rw [hd, hm]; exact huse)
        have hgetHi : getAtD hi (Nat.add (Nat.mul 5 t) h) 31 = getAtD hi (Nat.add (Nat.mul 5 t) h) 0 := by
          have hex : ∃ v, getAt hi (Nat.add (Nat.mul 5 t) h) = some v := by
            have aux : ∀ (xs : List Nat) (n : Nat), n < xs.length → ∃ v, getAt xs n = some v := by
              intro xs; induction xs with
              | nil => intro _ h; simp at h
              | cons a as ih => intro n hn; cases n with | zero => exact ⟨a, rfl⟩ | succ n => exact ih n (by simp at hn; omega)
            exact aux hi _ (by change 5 * t + h < hi.length; rw [show hi.length = 20 from hsup.2.1]; omega)
          obtain ⟨v, hv⟩ := hex; unfold getAtD; rw [hv]
        have hbitF' : hasBit (getAtD hi (Nat.add (Nat.mul 5 t) h) 31) zForb = false := hbitF
        rw [hgetHi, hb] at hbitF'; simp at hbitF'
      · intro D hsum hne; exact cancelC_sound202 R.fr D (by simpa [atomOf] using hsum) hne
    have hallE : AllEdgesOK val ⟨(buildSingleAxis lo hi splitMask stage raw 0).2,
        (buildSingleAxis lo hi splitMask stage raw 1).2,
        (buildSingleAxis lo hi splitMask stage raw 2).2,
        (buildSingleAxis lo hi splitMask stage raw 3).2,
        (buildSingleAxis lo hi splitMask stage raw 4).2⟩ := by
      intro z hz
      rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    exact checkTrace_sound (atomOf a x i j k) (fun z => (betaOf R.fr z : Int)) val S.mem S.F
      B0 B1 B2 (pfOf4 p q r s) hM trace _ hallE hchk'

/-! ## Semantic Realization & Soundness of 2-Colour Pairs and Tails (`PairRealized`, `checkPairCase_sound`) -/

def pfOf6 (p q r s u v : Int) : Nat → Int
  | 0 => p
  | 1 => q
  | 2 => r
  | 3 => s
  | 4 => u
  | _ => v

/-- A genuine numerical semigroup `S` realizing a 2-colour pair (or 2-colour + 3rd-colour tail). -/
structure PairRealized (S : NS) (a x i j k p q r s u v : Int)
    (wordsA wordsB : List (List Nat)) (perm : List Nat)
    (isMid sameEdge : Bool) (extra : Option (Nat × Nat)) : Prop where
  fr : S.Frame a x i j k
  hp : S.P p
  hq : S.P q
  hpq : p + q = S.F
  hmid : if isMid then p = q else p ≠ q
  hr : S.P r
  hs : S.P s
  hrs : r + s = S.F
  hu : S.P u
  hv : S.P v
  huv : u + v = S.F
  hsameEdge : sameEdge = true → p + a = r + i
  hno : ∀ y w, S.Atom y → S.Atom w → ¬ S.P (y - w)
  hwordsALen : wordsA.length = 10
  hwordsBLen : wordsB.length = 10
  hwords20Exact : ∀ c, c < 20 → ∀ z, z < 5 →
    (hasBit (wordsUnion (getAtD (wordsA ++ translateWords10 wordsB perm) c [])) z = true ↔
      S.Uses (pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k z))
  hwords20Real : ∀ c, c < 20 → ∀ w ∈ getAtD (wordsA ++ translateWords10 wordsB perm) c [],
    w < 32 ∧ ∃ lst : List Int,
      S.Z (pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5)) lst ∧
      (∀ z, z < 5 → (hasBit w z = true ↔ atomOf a x i j k z ∈ lst))
  hpureNoMix20 : ∀ c, c < 20 → ∀ w ∈ getAtD (wordsA ++ translateWords10 wordsB perm) c [],
    maskPop w = 1 → ∀ z, z < 5 → w = bitOf z →
      ∀ lst : List Int, S.Z (pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5)) lst →
        atomOf a x i j k z ∈ lst → ∀ t ∈ lst, t = atomOf a x i j k z
  hsplit20 : ∀ c, c < 20 →
    let ws := getAtD (wordsA ++ translateWords10 wordsB perm) c []
    2 ≤ ws.length → maskPop (wordsUnion ws) = 2 →
    ∀ z, z < 5 → hasBit (wordsUnion ws) z = true →
      bitOf z ∈ ws
  hactiveCrit : ∀ z, z < 5 →
    (∃ j, j < 20 ∧ maskSingle (wordsUnion (getAtD (wordsA ++ translateWords10 wordsB perm) j [])) = some z) →
    ∀ t1 t2, ∃ t, S.Atom t ∧ S.Uses (((betaOf fr z : Int) + 1) * atomOf a x i j k z) t ∧ t ≠ t1 ∧ t ≠ t2
  hextra : ∀ cEx tEx, extra = some (cEx, tEx) →
    sameEdge = true ∧ cEx < 5 ∧ tEx < 5 ∧ cEx ≠ tEx ∧
    S.Entry u (atomOf a x i j k tEx) (atomOf a x i j k cEx)

theorem PairRealized.pfP {S : NS} {a x i j k p q r s u v : Int}
    {wordsA wordsB : List (List Nat)} {perm : List Nat}
    {isMid sameEdge : Bool} {extra : Option (Nat × Nat)}
    (R : PairRealized S a x i j k p q r s u v wordsA wordsB perm isMid sameEdge extra)
    (t : Nat) : S.P (pfOf6 p q r s u v t) := by
  rcases t with _ | _ | _ | _ | _ | t
  · exact R.hp
  · exact R.hq
  · exact R.hr
  · exact R.hs
  · exact R.hu
  · exact R.hv

private theorem wordsUnion_lt32 : ∀ ws : List Nat, wordsUnion ws < 32
  | [] => by simp [wordsUnion]
  | w :: ws => by simp [wordsUnion]; exact maskOr_lt32 _ _

private theorem getAtD_map_lt {α β : Type} (f : α → β) (xs : List α) (i : Nat) (da : α) (db : β)
    (hi : i < xs.length) : getAtD (xs.map f) i db = f (getAtD xs i da) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simp at hi; omega)

private theorem length_translateWords10 (wordsB : List (List Nat)) (perm : List Nat) :
    (translateWords10 wordsB perm).length = 10 := rfl

private theorem pairHiMask_lt20 (words20 : List (List Nat)) (extra : Option (Nat × Nat))
    (hlen : words20.length = 20) (c : Nat) (hc : c < 20) :
    getAtD (pairHiMask words20 extra) c 0 = wordsUnion (getAtD words20 c []) := by
  unfold pairHiMask
  cases extra with
  | none => exact getAtD_map_lt wordsUnion words20 c [] 0 (by omega)
  | some p =>
    rcases p with ⟨cEx, tEx⟩
    dsimp only
    rw [List.append_assoc, getAtD_append_left _ _ _ _ (by simp [hlen]; omega)]
    exact getAtD_map_lt wordsUnion words20 c [] 0 (by omega)

private theorem buildPairAxis_len (words20 : List (List Nat)) (hi : List Nat) (extra : Option (Nat × Nat))
    (rawRows : List (Nat × Nat)) (z : Nat) :
    (buildPairAxis words20 hi extra rawRows z).1.length = rawRows.length := by
  have hgo : ∀ (kMask bMask : Nat) (active : Bool)
      (rs : List (Nat × Nat)) (nxt : Nat) (vRev : List Nat) (eRev : List Edge),
      (buildPairAxis.go hi z kMask bMask active rs nxt vRev eRev).1.length = rs.length + vRev.length := by
    intro kMask bMask active rs
    induction rs with
    | nil => intro _ vRev _; change vRev.reverse.length = 0 + vRev.length; rw [List.length_reverse, Nat.zero_add]
    | cons cr rest ih =>
      intro nxt vRev eRev; rcases cr with ⟨c, w⟩
      unfold buildPairAxis.go; dsimp only
      split
      · rw [ih]; simp; omega
      · split <;> (rw [ih]; simp; omega)
  unfold buildPairAxis
  dsimp only
  simpa using hgo _ _ _ rawRows 2 [] [⟨BETA, ZERO, Nat.add OFF 1⟩]

private theorem pairRawRows_witness {S : NS} {a x i j k p q r s u v : Int}
    {wordsA wordsB : List (List Nat)} {perm : List Nat}
    {isMid sameEdge : Bool} {extra : Option (Nat × Nat)}
    (R : PairRealized S a x i j k p q r s u v wordsA wordsB perm isMid sameEdge extra) :
    let words20 := wordsA ++ translateWords10 wordsB perm
    ∀ cr ∈ pairRawRows words20 extra,
      (cr.1 < 20 ∧ cr.2 ∈ getAtD words20 cr.1 [] ∧
        ∃ cVec : Nat → Int,
          (∀ z, z < 5 → 0 ≤ cVec z) ∧
          pfOf6 p q r s u v (cr.1 / 5) + atomOf a x i j k (cr.1 % 5) =
            cVec 0 * a + cVec 1 * x + cVec 2 * i + cVec 3 * j + cVec 4 * k ∧
          (∀ z, z < 5 → (0 < cVec z ↔ hasBit cr.2 z = true))) ∨
      (∃ cEx tEx, extra = some (cEx, tEx) ∧ cr = (Nat.add 20 tEx, bitOf cEx) ∧
        sameEdge = true ∧ cEx < 5 ∧ tEx < 5 ∧ cEx ≠ tEx ∧
        ∃ cVec : Nat → Int,
          (∀ z, z < 5 → 0 ≤ cVec z) ∧
          pfOf6 p q r s u v (cr.1 / 5) + atomOf a x i j k (cr.1 % 5) =
            cVec 0 * a + cVec 1 * x + cVec 2 * i + cVec 3 * j + cVec 4 * k ∧
          (∀ z, z < 5 → cVec z = if z = cEx then (betaOf R.fr cEx : Int) else 0)) := by
  intro words20 cr hmem
  have memBase : ∀ (xs : List Nat) (x : Nat × Nat),
      x ∈ xs.foldr (fun c acc => (getAtD words20 c []).map (fun w => (c, w)) ++ acc) [] →
      x.1 ∈ xs ∧ x.2 ∈ getAtD words20 x.1 [] := by
    intro xs
    induction xs with
    | nil => intro x hx; simp at hx
    | cons c cs ih =>
      intro x hx
      simp only [List.foldr_cons, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨w, hw, rfl⟩ | h2
      · exact ⟨by simp, hw⟩
      · obtain ⟨h1, h2'⟩ := ih x h2; exact ⟨by simp [h1], h2'⟩
  have fromBase : cr.1 < 20 → cr.2 ∈ getAtD words20 cr.1 [] →
      cr.1 < 20 ∧ cr.2 ∈ getAtD words20 cr.1 [] ∧
        ∃ cVec : Nat → Int,
          (∀ z, z < 5 → 0 ≤ cVec z) ∧
          pfOf6 p q r s u v (cr.1 / 5) + atomOf a x i j k (cr.1 % 5) =
            cVec 0 * a + cVec 1 * x + cVec 2 * i + cVec 3 * j + cVec 4 * k ∧
          (∀ z, z < 5 → (0 < cVec z ↔ hasBit cr.2 z = true)) := by
    intro hc20 hwMem
    obtain ⟨_, lst, hZ, hlstIff⟩ := R.hwords20Real cr.1 hc20 cr.2 hwMem
    obtain ⟨hnn, hveq, hposIff⟩ := word_to_vec202 R.fr hZ
    refine ⟨hc20, hwMem, fun z => (lst.count (atomOf a x i j k z) : Int), hnn, hveq, ?_⟩
    intro z hz; rw [hposIff z hz, ← hlstIff z hz]
  unfold pairRawRows at hmem
  by_cases hnone : extra = none
  · rw [hnone] at hmem
    dsimp only at hmem
    obtain ⟨h1, h2⟩ := memBase _ cr hmem
    exact .inl (fromBase (List.mem_range.mp h1) h2)
  · obtain ⟨⟨cEx, tEx⟩, hex⟩ := Option.ne_none_iff_exists'.mp hnone
    rw [hex] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hb | rfl
    · obtain ⟨h1, h2⟩ := memBase _ cr hb
      exact .inl (fromBase (List.mem_range.mp h1) h2)
    · obtain ⟨hse, hcEx, htEx, hne, hent⟩ := R.hextra cEx tEx hex
      have hval := ((pure_return_eq202 R.fr hcEx).mp hent).2.2
      refine .inr ⟨cEx, tEx, hex, rfl, hse, hcEx, htEx, hne,
        fun z => if z = cEx then (betaOf R.fr cEx : Int) else 0, ?_, ?_, fun _ _ => rfl⟩
      · intro z hz; by_cases hzc : z = cEx
        · simp only [hzc, ↓reduceIte]; have := betaOf_pos R.fr cEx hcEx; omega
        · simp only [hzc, ↓reduceIte]; omega
      · have hd : (Nat.add 20 tEx) / 5 = 4 := by change (20 + tEx) / 5 = 4; omega
        have hm : (Nat.add 20 tEx) % 5 = tEx := by change (20 + tEx) % 5 = tEx; omega
        rw [hd, hm]; simp only [pfOf6]
        rcases hasBit_lt5_cases hcEx with rfl | rfl | rfl | rfl | rfl <;>
          simp [atomOf] at hval ⊢ <;> omega

private theorem buildPairAxis_sound {S : NS} {a x i j k p q r s u v : Int}
    {wordsA wordsB : List (List Nat)} {perm : List Nat}
    {isMid sameEdge : Bool} {extra : Option (Nat × Nat)}
    (R : PairRealized S a x i j k p q r s u v wordsA wordsB perm isMid sameEdge extra)
    (rowVec : Nat → Nat → Int)
    (hrowSpec : ∀ idx c w, getAt (pairRawRows (wordsA ++ translateWords10 wordsB perm) extra) idx = some (c, w) →
      (c < 20 ∧ w ∈ getAtD (wordsA ++ translateWords10 wordsB perm) c [] ∧
        (∀ z, z < 5 → 0 ≤ rowVec idx z) ∧
        pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5) =
          rowVec idx 0 * a + rowVec idx 1 * x + rowVec idx 2 * i + rowVec idx 3 * j + rowVec idx 4 * k ∧
        (∀ z, z < 5 → (0 < rowVec idx z ↔ hasBit w z = true))) ∨
      (∃ cEx tEx, extra = some (cEx, tEx) ∧ c = Nat.add 20 tEx ∧ w = bitOf cEx ∧
        sameEdge = true ∧ cEx < 5 ∧ tEx < 5 ∧ cEx ≠ tEx ∧
        (∀ z, z < 5 → 0 ≤ rowVec idx z) ∧
        pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5) =
          rowVec idx 0 * a + rowVec idx 1 * x + rowVec idx 2 * i + rowVec idx 3 * j + rowVec idx 4 * k ∧
        (∀ z, z < 5 → rowVec idx z = if z = cEx then (betaOf R.fr cEx : Int) else 0)))
    {z : Nat} (hz : z < 5) :
    let words20 := wordsA ++ translateWords10 wordsB perm
    let hi := pairHiMask words20 extra
    let raw := pairRawRows words20 extra
    let res := buildPairAxis words20 hi extra raw z
    ∃ valZ : Nat → Int,
      valZ ZERO = 0 ∧
      valZ BETA = (betaOf R.fr z : Int) ∧
      (∀ idx varId, idx < raw.length → getAt res.1 idx = some varId → valZ varId = rowVec idx z) ∧
      (∀ e ∈ res.2, valZ e.u - valZ e.v ≥ (e.w : Int) - (OFF : Int)) := by
  let words20 := wordsA ++ translateWords10 wordsB perm
  have hw20Len : words20.length = 20 := by
    simp [words20, R.hwordsALen, length_translateWords10]
  let hi := pairHiMask words20 extra
  let raw := pairRawRows words20 extra
  have hhi20 : ∀ c, c < 20 → getAtD hi c 0 = wordsUnion (getAtD words20 c []) :=
    pairHiMask_lt20 words20 extra hw20Len
  have hentOfSingle : ∀ idx, idx < 20 → maskSingle (getAtD hi idx 0) = some z →
      S.Entry (pfOf6 p q r s u v (idx / 5)) (atomOf a x i j k (idx % 5)) (atomOf a x i j k z) := by
    intro idx hidx hsg
    rw [hhi20 idx hidx] at hsg
    obtain ⟨_, _, hall⟩ := maskSingle_some hsg
    refine ⟨R.pfP (idx / 5), atomOf_atom R.fr (idx % 5) (by omega), ?_⟩
    intro t ht hut
    obtain ⟨w, hw, rfl⟩ := atomOf_surj R.fr ht
    have hb := (R.hwords20Exact idx hidx w hw).mpr hut
    have := (hall w hw).mp hb; subst this; rfl
  have foldl_inv : ∀ {α β : Type} (P : β → Prop) (f : β → α → β) (xs : List α) (init : β),
      P init → (∀ b a, P b → a ∈ xs → P (f b a)) → P (xs.foldl f init) := by
    intro α β P f xs
    induction xs with
    | nil => intro init hi' _; exact hi'
    | cons a as ih =>
      intro init hi' hstep
      exact ih (f init a) (hstep init a hi' (by simp)) (fun b x hb hx => hstep b x hb (by simp [hx]))
  unfold buildPairAxis
  dsimp only
  -- Soundness of kPure, kMask, bFromPure, bMask, active
  let kPure := (List.range 20).foldl (fun acc j =>
    match maskSingle (getAtD hi j 0) with
    | some z' => if Nat.beq z' z then maskOr acc (bitOf (Nat.mod j 5)) else acc
    | none => acc) 0
  let kMask := match extra with
    | some (cEx, tEx) => if Nat.beq cEx z then maskOr kPure (bitOf tEx) else kPure
    | none => kPure
  let bFromPure := (List.range 20).foldl (fun acc j =>
    match maskSingle (getAtD hi j 0) with
    | some z' =>
      if Nat.beq z' z then maskOr acc (getAtD hi (Nat.add (Nat.mul (Nat.div j 5) 5) z) 0) else acc
    | none => acc) (maskOr (bitOf z) kPure)
  let bMask := (List.range 20).foldl (fun acc j =>
    let hj := getAtD hi j 0
    if Nat.ble 2 (getAtD words20 j []).length && Nat.beq (maskPop hj) 2 && hasBit hj z then
      maskOr acc hj
    else acc) bFromPure
  let active := (List.range 20).any fun j =>
    match maskSingle (getAtD hi j 0) with
    | some z' => Nat.beq z' z
    | none => false
  have hkPure : ∀ h, h < 5 → hasBit kPure h = true → ∃ g, S.Entry g (atomOf a x i j k h) (atomOf a x i j k z) := by
    refine foldl_inv (fun acc => ∀ h, h < 5 → hasBit acc h = true → ∃ g, S.Entry g (atomOf a x i j k h) (atomOf a x i j k z))
      _ (List.range 20) 0 (fun h hh hb => by rcases hasBit_lt5_cases hh with rfl | rfl | rfl | rfl | rfl <;> simp [hasBit] at hb) ?_
    intro acc idx hacc hjMem h hh hb
    have hj20 := List.mem_range.mp hjMem
    cases hsg : maskSingle (getAtD hi idx 0) with
    | none => simp only [hsg] at hb; exact hacc h hh hb
    | some z' =>
      simp only [hsg] at hb
      by_cases ez : Nat.beq z' z = true
      · simp only [ez, ↓reduceIte, hasBit_maskOr hh, Bool.or_eq_true] at hb
        have hzz : z' = z := Nat.eq_of_beq_eq_true ez; subst z'
        rcases hb with h1 | h2
        · exact hacc h hh h1
        · have hmh := (hasBit_bitOf (by change idx % 5 < 5; omega) hh).mp h2
          rw [← hmh]
          exact ⟨pfOf6 p q r s u v (idx / 5), hentOfSingle idx hj20 hsg⟩
      · simp only [ez, ↓reduceIte] at hb; exact hacc h hh hb
  have hkMask : ∀ h, h < 5 → hasBit kMask h = true → ∃ g, S.Entry g (atomOf a x i j k h) (atomOf a x i j k z) := by
    intro h hh hb
    cases hex : extra with
    | none => simp only [kMask, hex] at hb; exact hkPure h hh hb
    | some pEx =>
      rcases pEx with ⟨cEx, tEx⟩
      simp only [kMask, hex] at hb
      by_cases ec : Nat.beq cEx z = true
      · simp only [ec, ↓reduceIte, hasBit_maskOr hh, Bool.or_eq_true] at hb
        have := Nat.eq_of_beq_eq_true ec; subst this
        obtain ⟨_, _, htEx, _, hent⟩ := R.hextra cEx tEx hex
        rcases hb with h1 | h2
        · exact hkPure h hh h1
        · have := (hasBit_bitOf htEx hh).mp h2; subst this; exact ⟨u, hent⟩
      · simp only [ec, ↓reduceIte] at hb; exact hkPure h hh hb
  have hbFromPure : ∀ t, t < 5 → hasBit bFromPure t = true →
      S.Uses (((betaOf R.fr z : Int) + 1) * atomOf a x i j k z) (atomOf a x i j k t) := by
    refine foldl_inv (fun acc => ∀ t, t < 5 → hasBit acc t = true →
        S.Uses (((betaOf R.fr z : Int) + 1) * atomOf a x i j k z) (atomOf a x i j k t))
      _ (List.range 20) (maskOr (bitOf z) kPure) ?_ ?_
    · intro t ht hb
      rw [hasBit_maskOr ht, Bool.or_eq_true] at hb
      rcases hb with h1 | h2
      · have := (hasBit_bitOf hz ht).mp h1; subst this
        unfold Uses
        have : ((betaOf R.fr z : Int) + 1) * atomOf a x i j k z - atomOf a x i j k z =
            mult (atomOf a x i j k z) (betaOf R.fr z) := by rw [multValue]; simp [Int.add_mul]
        rw [this]; exact S.mult_mem (atomOf_atom R.fr z hz).1 _
      · obtain ⟨g, hent⟩ := hkPure t ht h2
        exact (crit_uses_of_entry202 R.fr hz hent).2.1
    · intro acc idx hacc hjMem t ht hb
      have hj20 := List.mem_range.mp hjMem
      cases hsg : maskSingle (getAtD hi idx 0) with
      | none => simp only [hsg] at hb; exact hacc t ht hb
      | some z' =>
        simp only [hsg] at hb
        by_cases ez : Nat.beq z' z = true
        · simp only [ez, ↓reduceIte, hasBit_maskOr ht, Bool.or_eq_true] at hb
          have hzz : z' = z := Nat.eq_of_beq_eq_true ez; subst z'
          rcases hb with h1 | h2
          · exact hacc t ht h1
          · have hidx20 : Nat.add (Nat.mul (Nat.div idx 5) 5) z < 20 := by change (idx / 5) * 5 + z < 20; omega
            rw [hhi20 _ hidx20] at h2
            have huse := (R.hwords20Exact _ hidx20 t ht).mp h2
            have hd : (Nat.add (Nat.mul (Nat.div idx 5) 5) z) / 5 = idx / 5 := by change ((idx / 5) * 5 + z) / 5 = idx / 5; omega
            have hm : (Nat.add (Nat.mul (Nat.div idx 5) 5) z) % 5 = z := by change ((idx / 5) * 5 + z) % 5 = z; omega
            rw [hd, hm] at huse
            exact (crit_uses_of_entry202 R.fr hz (hentOfSingle idx hj20 hsg)).2.2 _ huse
        · simp only [ez, ↓reduceIte] at hb; exact hacc t ht hb
  have hbMask : ∀ t, t < 5 → hasBit bMask t = true →
      S.Uses (((betaOf R.fr z : Int) + 1) * atomOf a x i j k z) (atomOf a x i j k t) := by
    refine foldl_inv (fun acc => ∀ t, t < 5 → hasBit acc t = true →
        S.Uses (((betaOf R.fr z : Int) + 1) * atomOf a x i j k z) (atomOf a x i j k t))
      _ (List.range 20) bFromPure hbFromPure ?_
    intro acc idx hacc hjMem t ht hb
    have hj20 := List.mem_range.mp hjMem
    by_cases hcond : (Nat.ble 2 (getAtD words20 idx []).length && Nat.beq (maskPop (getAtD hi idx 0)) 2 && hasBit (getAtD hi idx 0) z) = true
    · simp only [hcond, ↓reduceIte, hasBit_maskOr ht, Bool.or_eq_true] at hb
      rcases hb with h1 | h2
      · exact hacc t ht h1
      · simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨hlen2, hmp2⟩, hbz⟩ := hcond
        rw [hhi20 idx hj20] at hmp2 hbz h2
        have hbzIn : bitOf z ∈ getAtD words20 idx [] :=
          R.hsplit20 idx hj20 (Nat.le_of_ble_eq_true hlen2) (Nat.eq_of_beq_eq_true hmp2) z hz hbz
        obtain ⟨_, lst, hZ, hlstIff⟩ := R.hwords20Real idx hj20 (bitOf z) hbzIn
        obtain ⟨hnnL, hveqL, hposL⟩ := word_to_vec202 R.fr hZ
        have honlyZ : ∀ w', w' < 5 → w' ≠ z → (lst.count (atomOf a x i j k w') : Int) = 0 := by
          intro w' hw' hne
          have hnotIn : atomOf a x i j k w' ∉ lst := fun hin =>
            hne ((hasBit_bitOf hz hw').mp ((hlstIff w' hw').mpr hin)).symm
          have := List.count_eq_zero.mpr hnotIn; omega
        have hvalPure : pfOf6 p q r s u v (idx / 5) + atomOf a x i j k (idx % 5) =
            (lst.count (atomOf a x i j k z) : Int) * atomOf a x i j k z := by
          dsimp only at hveqL
          have h0 := honlyZ 0 (by omega); have h1 := honlyZ 1 (by omega)
          have h2' := honlyZ 2 (by omega); have h3 := honlyZ 3 (by omega); have h4 := honlyZ 4 (by omega)
          rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl
          · simp [atomOf] at h1 h2' h3 h4 hveqL ⊢; rw [h1, h2', h3, h4] at hveqL; simp at hveqL; exact hveqL
          · simp [atomOf] at h0 h2' h3 h4 hveqL ⊢; rw [h0, h2', h3, h4] at hveqL; simp at hveqL; exact hveqL
          · simp [atomOf] at h0 h1 h3 h4 hveqL ⊢; rw [h0, h1, h3, h4] at hveqL; simp at hveqL; exact hveqL
          · simp [atomOf] at h0 h1 h2' h4 hveqL ⊢; rw [h0, h1, h2', h4] at hveqL; simp at hveqL; exact hveqL
          · simp [atomOf] at h0 h1 h2' h3 hveqL ⊢; rw [h0, h1, h2', h3] at hveqL; simp at hveqL; exact hveqL
        have hns : ¬ S.Single (pfOf6 p q r s u v (idx / 5) + atomOf a x i j k (idx % 5)) (atomOf a x i j k z) := by
          intro hsg
          obtain ⟨u1, u2, hmp⟩ := (maskPop_eq_two_iff (wordsUnion_lt32 _)).mp (Nat.eq_of_beq_eq_true hmp2)
          obtain ⟨hu1, hu2, h12, _, hallP⟩ := maskPair_some hmp
          have h1u := (R.hwords20Exact idx hj20 u1 hu1).mp ((hallP u1 hu1).mpr (.inl rfl))
          have h2u := (R.hwords20Exact idx hj20 u2 hu2).mp ((hallP u2 hu2).mpr (.inr rfl))
          have e1 := atomOf_inj R.fr hu1 hz (hsg _ (atomOf_atom R.fr u1 hu1) h1u)
          have e2 := atomOf_inj R.fr hu2 hz (hsg _ (atomOf_atom R.fr u2 hu2) h2u)
          exact h12 (e1.trans e2.symm)
        have hpopBit : maskPop (bitOf z) = 1 := by
          rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> decide
        have hnomix := R.hpureNoMix20 idx hj20 (bitOf z) hbzIn hpopBit z hz rfl
        have hceq := pure_word_in_multi_eq_crit202 R.fr hz hns hnomix (hnnL z hz) hvalPure
        dsimp only at hceq
        rw [hceq] at hvalPure
        rw [← hvalPure]
        exact (R.hwords20Exact idx hj20 t ht).mp h2
    · simp only [hcond, ↓reduceIte] at hb; exact hacc t ht hb
  have hactiveCrit : active = true → ∀ t1 t2, ∃ t, S.Atom t ∧
      S.Uses (((betaOf R.fr z : Int) + 1) * atomOf a x i j k z) t ∧ t ≠ t1 ∧ t ≠ t2 := by
    intro hact
    simp only [active, List.any_eq_true] at hact
    obtain ⟨idx, hjMem, hcond⟩ := hact
    have hj20 := List.mem_range.mp hjMem
    cases hsg : maskSingle (getAtD hi idx 0) with
    | none => simp [hsg] at hcond
    | some z' =>
      simp only [hsg] at hcond
      have hzz : z' = z := Nat.eq_of_beq_eq_true hcond; subst z'
      rw [hhi20 idx hj20] at hsg
      exact R.hactiveCrit z hz ⟨idx, hj20, hsg⟩
  -- Induct on suffix of raw
  have hgo : ∀ (off : Nat) (rem : List (Nat × Nat)) (nxt : Nat) (varsRev : List Nat) (esRev : List Edge)
      (valZ : Nat → Int),
      (∀ j, j < rem.length → getAt raw (off + j) = getAt rem j) →
      varsRev.length = off →
      2 ≤ nxt →
      valZ ZERO = 0 →
      valZ BETA = (betaOf R.fr z : Int) →
      (∀ idx vId, idx < off → getAt varsRev.reverse idx = some vId → valZ vId = rowVec idx z) →
      (∀ idx vId, idx < off → getAt varsRev.reverse idx = some vId → vId < nxt) →
      (∀ e ∈ esRev, e.u < nxt ∧ e.v < nxt ∧ valZ e.u - valZ e.v ≥ (e.w : Int) - (OFF : Int)) →
      let out := buildPairAxis.go hi z kMask bMask active rem nxt varsRev esRev
      ∃ valZ' : Nat → Int,
        valZ' ZERO = 0 ∧
        valZ' BETA = (betaOf R.fr z : Int) ∧
        (∀ idx vId, idx < off + rem.length → getAt out.1 idx = some vId → valZ' vId = rowVec idx z) ∧
        (∀ e ∈ out.2, valZ' e.u - valZ' e.v ≥ (e.w : Int) - (OFF : Int)) := by
    intro off rem
    induction rem generalizing off with
    | nil =>
      intro nxt varsRev esRev valZ _ _ _ hZ0 hZB hV _ hE
      refine ⟨valZ, hZ0, hZB, ?_, ?_⟩
      · intro idx vId hidx hget; exact hV idx vId (by simpa using hidx) hget
      · intro e he; exact (hE e (List.mem_reverse.mp he)).2.2
    | cons cr rest ih =>
      intro nxt varsRev esRev valZ hrem hlen hnxt2 hZ0 hZB hV hVlt hE
      rcases cr with ⟨c, w⟩
      have hgetOff : getAt raw off = some (c, w) := by
        have := hrem 0 (by simp); simpa [getAt] using this
      have hspec := hrowSpec off c w hgetOff
      have hrem' : ∀ j, j < rest.length → getAt raw (off + 1 + j) = getAt rest j := by
        intro j hj
        have := hrem (j + 1) (by simp; omega)
        rw [show off + (j + 1) = off + 1 + j by omega] at this
        simpa [getAt] using this
      have hrevCons : ∀ (id : Nat), (id :: varsRev).reverse = varsRev.reverse ++ [id] := fun id => by simp
      rw [show off + ((c, w) :: rest).length = off + 1 + rest.length by simp; omega]
      unfold buildPairAxis.go
      dsimp only
      by_cases hwZ : hasBit w z = true
      · simp only [hwZ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        let valZ' : Nat → Int := fun id => if id = nxt then rowVec off z else valZ id
        have hvalOld : ∀ id, id < nxt → valZ' id = valZ id := fun id hid => by simp [valZ', show id ≠ nxt by omega]
        have hvalNxt : valZ' nxt = rowVec off z := by simp [valZ']
        have hZ0' : valZ' ZERO = 0 := by rw [hvalOld ZERO (by simp [ZERO]; omega)]; exact hZ0
        have hZB' : valZ' BETA = (betaOf R.fr z : Int) := by rw [hvalOld BETA (by simp [BETA]; omega)]; exact hZB
        have hE0 : ∀ e ∈ esRev, e.u < Nat.add nxt 1 ∧ e.v < Nat.add nxt 1 ∧
            valZ' e.u - valZ' e.v ≥ (e.w : Int) - (OFF : Int) := by
          intro e he
          obtain ⟨hu, hv, hw⟩ := hE e he
          refine ⟨by simp only [Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
          rw [hvalOld _ hu, hvalOld _ hv]; exact hw
        let hc := getAtD hi c 0
        by_cases hmpHc1 : Nat.beq (maskPop (getAtD hi c 0)) 1 = true
        · simp only [hmpHc1, ↓reduceIte]
          have hczEq : rowVec off z = (betaOf R.fr z : Int) ∧ 2 ≤ rowVec off z := by
            rcases hspec with ⟨hc20, hwMem, hnn, hveq, hposIff⟩ | ⟨cEx, tEx, hex, hcEq, hwEq, _, hcEx, htEx, _, hnn, hveq, hrowEx⟩
            · rw [hhi20 c hc20] at hmpHc1
              obtain ⟨z0, hz0, hsg0⟩ := (maskPop_eq_one_iff (wordsUnion_lt32 _)).mp (Nat.eq_of_beq_eq_true hmpHc1)
              obtain ⟨_, _, hall0⟩ := maskSingle_some hsg0
              have huseZ := (R.hwords20Exact c hc20 z hz).mpr (by
                obtain ⟨_, lst, hZ, hlstIff⟩ := R.hwords20Real c hc20 w hwMem
                exact uses_of_factor202 hZ ((hlstIff z hz).mp hwZ))
              have hz0eq : z0 = z := ((hall0 z hz).mp huseZ).symm; subst z0
              have hent := hentOfSingle c hc20 (by rwa [hhi20 c hc20])
              have heqB := ((pure_return_eq202 R.fr hz).mp hent).2.2
              have hother0 : ∀ t, t < 5 → t ≠ z → rowVec off t = 0 := fun t ht hne => by
                have := hnn t ht; apply Classical.byContradiction; intro hne0
                have hpos : 0 < rowVec off t := by omega
                have hbt := (hposIff t ht).mp hpos
                obtain ⟨_, lst, hZ, hlstIff⟩ := R.hwords20Real c hc20 w hwMem
                have hut := uses_of_factor202 hZ ((hlstIff t ht).mp hbt)
                exact hne ((hall0 t ht).mp ((R.hwords20Exact c hc20 t ht).mpr hut))
              have hpure : pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5) = rowVec off z * atomOf a x i j k z := by
                have h0 := hother0 0 (by omega); have h1 := hother0 1 (by omega)
                have h2 := hother0 2 (by omega); have h3 := hother0 3 (by omega); have h4 := hother0 4 (by omega)
                rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl
                · rw [h1 (by omega), h2 (by omega), h3 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
                · rw [h0 (by omega), h2 (by omega), h3 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
                · rw [h0 (by omega), h1 (by omega), h3 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
                · rw [h0 (by omega), h1 (by omega), h2 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
                · rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
              have hge2 := pure_word_ge_two202 R.hno (R.pfP (c / 5)) (atomOf_atom R.fr (c % 5) (by omega))
                (atomOf_atom R.fr z hz) (hnn z hz) hpure
              have hcz : rowVec off z = (betaOf R.fr z : Int) := by
                have hpos := (atomOf_atom R.fr z hz).2.1
                have hmul : (rowVec off z - betaOf R.fr z) * atomOf a x i j k z = 0 := by
                  simp only [Int.sub_mul]; omega
                rcases Int.mul_eq_zero.mp hmul with h0 | h0 <;> omega
              exact ⟨hcz, hge2⟩
            · rw [hwEq] at hwZ
              have hcz' : cEx = z := (hasBit_bitOf hcEx hz).mp hwZ; subst hcz'
              have hval := hrowEx cEx hcEx; simp only [↓reduceIte] at hval
              have hge2 : 2 ≤ rowVec off cEx := by
                obtain ⟨_, _, _, _, hent⟩ := R.hextra cEx tEx hex
                have heqB := ((pure_return_eq202 R.fr hcEx).mp hent).2.2
                have := pure_word_ge_two202 R.hno R.hu (atomOf_atom R.fr tEx htEx)
                  (atomOf_atom R.fr cEx hcEx) (by have := betaOf_pos R.fr cEx hcEx; omega) heqB
                omega
              exact ⟨hval, hge2⟩
          apply ih (off + 1) (Nat.add nxt 1) (nxt :: varsRev) _ valZ' hrem'
            (by simp; omega) (by simp only [Nat.add_eq]; omega) hZ0' hZB'
          · intro idx vId hidx hget
            rw [hrevCons] at hget
            by_cases hlt : idx < off
            · rw [getAt_append_left _ _ _ (by simp [hlen]; omega)] at hget
              rw [hvalOld vId (hVlt idx vId hlt hget)]; exact hV idx vId hlt hget
            · have heq : idx = off := by omega
              subst heq
              rw [getAt_append_right _ _ _ (by simp [hlen])] at hget
              simp [hlen, getAt] at hget; subst hget; exact hvalNxt
          · intro idx vId hidx hget
            rw [hrevCons] at hget
            by_cases hlt : idx < off
            · rw [getAt_append_left _ _ _ (by simp [hlen]; omega)] at hget
              have := hVlt idx vId hlt hget; simp [Nat.add_eq]; omega
            · have heq : idx = off := by omega
              subst heq
              rw [getAt_append_right _ _ _ (by simp [hlen])] at hget
              simp [hlen, getAt] at hget; subst hget; simp [Nat.add_eq]
          · intro e he
            rcases List.mem_cons.mp he with rfl | he1
            · refine ⟨by simp only [BETA, Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
              rw [hZB', hvalNxt, hczEq.1]; simp [OFF]
            · rcases List.mem_cons.mp he1 with rfl | he2
              · refine ⟨by simp only [Nat.add_eq]; omega, by simp only [BETA, Nat.add_eq]; omega, ?_⟩
                rw [hZB', hvalNxt, hczEq.1]; simp [OFF]
              · rcases List.mem_cons.mp he2 with rfl | he3
                · refine ⟨by simp only [Nat.add_eq]; omega, by simp only [ZERO, Nat.add_eq]; omega, ?_⟩
                  rw [hvalNxt, hZ0']; simp [OFF, Nat.add_eq]; omega
                · exact hE0 e he3
        · -- maskPop hc ≠ 1 -> must be in the c < 20 branch!
          have hmpHc1F : Nat.beq (maskPop (getAtD hi c 0)) 1 = false := Bool.eq_false_iff.mpr hmpHc1
          simp only [hmpHc1F, Bool.false_eq_true, ↓reduceIte]
          have hcLow : c < 20 ∧ w ∈ getAtD words20 c [] ∧
              (∀ t, t < 5 → 0 ≤ rowVec off t) ∧
              pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5) =
                rowVec off 0 * a + rowVec off 1 * x + rowVec off 2 * i + rowVec off 3 * j + rowVec off 4 * k ∧
              (∀ t, t < 5 → (0 < rowVec off t ↔ hasBit w t = true)) := by
            rcases hspec with h1 | ⟨cEx, tEx, hex, hcEq, _, _, hcEx, htEx, _, _, _, _⟩
            · exact h1
            · exfalso
              have hhcEq : hc = bitOf cEx := by
                simp only [hc, hi, pairHiMask, hex, hcEq]
                rw [List.append_assoc, getAtD_append_right _ _ _ _ (by simp [hw20Len, Nat.add_eq])]
                rw [show Nat.add 20 tEx - (words20.map wordsUnion).length = tEx by simp [hw20Len, Nat.add_eq] <;> omega]
                rw [getAtD_append_left _ _ _ _ (by rw [length_setAt]; simp; omega)]
                simp [getAtD, getAt_setAt_self [30, 29, 27, 23, 15] tEx (bitOf cEx) (by simp; omega)]
              have hpop1 : maskPop hc = 1 := by
                rw [hhcEq]; rcases hasBit_lt5_cases hcEx with rfl | rfl | rfl | rfl | rfl <;> decide
              exact hmpHc1 (by change Nat.beq (maskPop hc) 1 = true; simp [hpop1])
          obtain ⟨hc20, hwMem, hnn, hveq, hposIff⟩ := hcLow
          have hhcEq : hc = wordsUnion (getAtD words20 c []) := hhi20 c hc20
          have hns : ¬ S.Single (pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k z) := by
            intro hsg
            have hhcBit : hc = bitOf z := by
              rw [hhcEq]
              apply mask_lt32_ext (wordsUnion_lt32 _)
                (by rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> decide)
              intro t ht
              cases hbt : hasBit (bitOf z) t
              · cases hat : hasBit (wordsUnion (getAtD words20 c [])) t
                · rfl
                · exfalso
                  have hut := (R.hwords20Exact c hc20 t ht).mp hat
                  have := atomOf_inj R.fr ht hz (hsg _ (atomOf_atom R.fr t ht) hut)
                  subst this; rw [(hasBit_bitOf hz hz).mpr rfl] at hbt; simp at hbt
              · have := (hasBit_bitOf hz ht).mp hbt; subst this
                exact (R.hwords20Exact c hc20 z hz).mpr (S.atSingle (R.pfP (c / 5)).1 (atomOf_atom R.fr (c % 5) (by omega)) hsg)
            have hpop1 : maskPop hc = 1 := by
              rw [hhcBit]; rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> decide
            exact hmpHc1 (by change Nat.beq (maskPop hc) 1 = true; simp [hpop1])
          have hnd : pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5) ≠ (betaOf R.fr z : Int) * atomOf a x i j k z := by
            intro heqD
            exact hns ((pure_return_eq202 R.fr hz).mpr ⟨R.pfP (c / 5), atomOf_atom R.fr (c % 5) (by omega), heqD⟩).2.2
          -- e1 & e2
          let isSingleW := Nat.beq (maskPop w) 1
          let minV := if isSingleW then 2 else 1
          have hposZ : 0 < rowVec off z := (hposIff z hz).mpr hwZ
          have hE2 : ∀ e ∈ (if isSingleW then
              ⟨BETA, nxt, Nat.sub OFF 1⟩ :: ⟨nxt, BETA, Nat.add OFF 1⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
            else (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)),
              e.u < Nat.add nxt 1 ∧ e.v < Nat.add nxt 1 ∧ valZ' e.u - valZ' e.v ≥ (e.w : Int) - (OFF : Int) := by
            by_cases hsw : isSingleW = true
            · simp only [hsw, ↓reduceIte]
              have hpop1 : maskPop w = 1 := Nat.eq_of_beq_eq_true hsw
              have hwLt := (R.hwords20Real c hc20 w hwMem).1
              obtain ⟨z0, hz0, hsg0⟩ := (maskPop_eq_one_iff hwLt).mp hpop1
              obtain ⟨_, hwBit, hall0⟩ := maskSingle_some hsg0
              have := (hall0 z hz).mp hwZ; subst this
              have hother0 : ∀ t, t < 5 → t ≠ z → rowVec off t = 0 := fun t ht hne => by
                have := hnn t ht; apply Classical.byContradiction; intro hne0
                exact hne ((hall0 t ht).mp ((hposIff t ht).mp (by omega)))
              have hpure : pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5) = rowVec off z * atomOf a x i j k z := by
                have h0 := hother0 0 (by omega); have h1 := hother0 1 (by omega)
                have h2 := hother0 2 (by omega); have h3 := hother0 3 (by omega); have h4 := hother0 4 (by omega)
                rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl
                · rw [h1 (by omega), h2 (by omega), h3 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
                · rw [h0 (by omega), h2 (by omega), h3 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
                · rw [h0 (by omega), h1 (by omega), h3 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
                · rw [h0 (by omega), h1 (by omega), h2 (by omega), h4 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
                · rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega)] at hveq; simp [atomOf] at hveq ⊢; exact hveq
              have hge2 := pure_word_ge_two202 R.hno (R.pfP (c / 5)) (atomOf_atom R.fr (c % 5) (by omega))
                (atomOf_atom R.fr z hz) (hnn z hz) hpure
              have hnomix := R.hpureNoMix20 c hc20 w hwMem hpop1 z hz hwBit
              have hczEq := pure_word_in_multi_eq_crit202 R.fr hz hns hnomix (hnn z hz) hpure
              intro e he
              rcases List.mem_cons.mp he with rfl | he1
              · refine ⟨by simp only [BETA, Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
                rw [hZB', hvalNxt, hczEq]; change (betaOf R.fr z : Int) - (betaOf R.fr z + 1) ≥ (63 : Int) - 64; omega
              · rcases List.mem_cons.mp he1 with rfl | he2
                · refine ⟨by simp only [Nat.add_eq]; omega, by simp only [BETA, Nat.add_eq]; omega, ?_⟩
                  rw [hZB', hvalNxt, hczEq]; change ((betaOf R.fr z : Int) + 1) - betaOf R.fr z ≥ (65 : Int) - 64; omega
                · rcases List.mem_cons.mp he2 with rfl | he3
                  · refine ⟨by simp only [Nat.add_eq]; omega, by simp only [ZERO, Nat.add_eq]; omega, ?_⟩
                    rw [hvalNxt, hZ0']; simp [minV, hsw, OFF, Nat.add_eq]; omega
                  · exact hE0 e he3
            · simp only [hsw, ↓reduceIte]
              intro e he; rcases List.mem_cons.mp he with rfl | he1
              · refine ⟨by simp only [Nat.add_eq]; omega, by simp only [ZERO, Nat.add_eq]; omega, ?_⟩
                rw [hvalNxt, hZ0']; simp [minV, hsw, OFF, Nat.add_eq]; omega
              · exact hE0 e he1
          -- e3: missK || sameLayerPure -> BETA - nxt >= 1; missB -> BETA - nxt >= 0
          let layer := Nat.div c 5
          let sameLayerPure :=
            Nat.ble c 19 &&
            (List.range 5).any fun h =>
              let j := Nat.add (Nat.mul layer 5) h
              !(Nat.beq j c) &&
              match maskSingle (getAtD hi j 0) with
              | some z' => Nat.beq z' z
              | none => false
          let missK := !(maskSubEq kMask hc)
          let missB := !(maskSubEq bMask hc) || (active && Nat.beq (maskPop hc) 2)
          obtain ⟨restM, hrestM, hfac⟩ := split_atom_rest R.fr (rowVec off) hnn hveq hz
          have hE3 : ∀ e ∈ (if missK || sameLayerPure then
              ⟨BETA, nxt, Nat.add OFF 1⟩ :: (if isSingleW then
                ⟨BETA, nxt, Nat.sub OFF 1⟩ :: ⟨nxt, BETA, Nat.add OFF 1⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
              else (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev))
            else if missB then
              ⟨BETA, nxt, OFF⟩ :: (if isSingleW then
                ⟨BETA, nxt, Nat.sub OFF 1⟩ :: ⟨nxt, BETA, Nat.add OFF 1⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
              else (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev))
            else (if isSingleW then
                ⟨BETA, nxt, Nat.sub OFF 1⟩ :: ⟨nxt, BETA, Nat.add OFF 1⟩ :: (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev)
              else (⟨nxt, ZERO, Nat.add OFF minV⟩ :: esRev))),
              e.u < Nat.add nxt 1 ∧ e.v < Nat.add nxt 1 ∧ valZ' e.u - valZ' e.v ≥ (e.w : Int) - (OFF : Int) := by
            by_cases hA : (missK || sameLayerPure) = true
            · simp only [hA, ↓reduceIte]
              intro e he; rcases List.mem_cons.mp he with rfl | he'
              · refine ⟨by simp only [BETA, Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
                rw [hZB', hvalNxt]
                have hle : rowVec off z ≤ (betaOf R.fr z : Int) - 1 := by
                  rw [Bool.or_eq_true] at hA
                  rcases hA with hmk | hslp
                  · have hsubF : maskSubEq kMask hc = false := by simp [missK] at hmk; exact hmk
                    have hexK : ∃ b, b < 5 ∧ hasBit kMask b = true ∧ hasBit hc b = false := by
                      apply Classical.byContradiction; intro hno
                      have ht : maskSubEq kMask hc = true := maskSubEq_iff.mpr (fun b hb hbk => by
                        cases hbh : hasBit hc b
                        · exact absurd ⟨b, hb, hbk, hbh⟩ hno
                        · rfl)
                      rw [ht] at hsubF; simp at hsubF
                    obtain ⟨b, hbLt, hbk, hbhF⟩ := hexK
                    obtain ⟨g, hentK⟩ := hkMask b hbLt hbk
                    have hnotUse : ¬ S.Uses (pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k b) := fun hu => by
                      have := (R.hwords20Exact c hc20 b hbLt).mpr hu; rw [← hhcEq, hbhF] at this; simp at this
                    exact coeff_lt_beta_missing_K202 R.fr hz hentK hnd hnotUse hrestM hfac
                  · simp only [sameLayerPure, Bool.and_eq_true, List.any_eq_true] at hslp
                    obtain ⟨_, h, hhMem, hcond⟩ := hslp
                    have hh5 := List.mem_range.mp hhMem
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                    obtain ⟨hneJ, hsgJ⟩ := hcond
                    let jIdx := Nat.add (Nat.mul layer 5) h
                    have hj20 : jIdx < 20 := by simp only [jIdx, layer]; change (c / 5) * 5 + h < 20; omega
                    cases hms : maskSingle (getAtD hi jIdx 0) with
                    | none =>
                      change (match maskSingle (getAtD hi jIdx 0) with | some z' => Nat.beq z' z | none => false) = true at hsgJ
                      rw [hms] at hsgJ; simp at hsgJ
                    | some z' =>
                      change (match maskSingle (getAtD hi jIdx 0) with | some z' => Nat.beq z' z | none => false) = true at hsgJ
                      rw [hms] at hsgJ
                      have hzz : z' = z := Nat.eq_of_beq_eq_true hsgJ; subst z'
                      have hentJ := hentOfSingle jIdx hj20 hms
                      have hjDiv : jIdx / 5 = c / 5 := by simp only [jIdx, layer]; change ((c / 5) * 5 + h) / 5 = c / 5; omega
                      have hjMod : jIdx % 5 = h := by simp only [jIdx, layer]; change ((c / 5) * 5 + h) % 5 = h; omega
                      rw [hjDiv, hjMod] at hentJ
                      have hneHC : c % 5 ≠ h := fun eq => by
                        have hjeq : jIdx = c := by simp only [jIdx, layer]; change (c / 5) * 5 + h = c; omega
                        change Nat.beq jIdx c = false at hneJ
                        rw [hjeq, Nat.beq_refl] at hneJ; simp at hneJ
                      have hneAt : atomOf a x i j k (c % 5) ≠ atomOf a x i j k h := fun e =>
                        hneHC (atomOf_inj R.fr (by omega) hh5 e)
                      exact coeff_lt_beta_same_layer202 R.fr hz (atomOf_atom R.fr (c % 5) (by omega))
                        (atomOf_atom R.fr h hh5) hneAt hentJ hrestM hfac
                simp [OFF, Nat.add_eq]; omega
              · exact hE2 e he'
            · simp only [hA, ↓reduceIte]
              by_cases hB : missB = true
              · simp only [hB, ↓reduceIte]
                intro e he; rcases List.mem_cons.mp he with rfl | he'
                · refine ⟨by simp only [BETA, Nat.add_eq]; omega, by simp only [Nat.add_eq]; omega, ?_⟩
                  rw [hZB', hvalNxt]
                  have hle : rowVec off z ≤ (betaOf R.fr z : Int) := by
                    simp only [missB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hB
                    rcases hB with hsubF | ⟨hact, hmp2⟩
                    · have hexB : ∃ t, t < 5 ∧ hasBit bMask t = true ∧ hasBit hc t = false := by
                        apply Classical.byContradiction; intro hno
                        have ht : maskSubEq bMask hc = true := maskSubEq_iff.mpr (fun t ht hbt => by
                          cases hbh : hasBit hc t
                          · exact absurd ⟨t, ht, hbt, hbh⟩ hno
                          · rfl)
                        rw [ht] at hsubF; simp at hsubF
                      obtain ⟨t, htLt, hbt, hbhF⟩ := hexB
                      have hct := hbMask t htLt hbt
                      have hnotUse : ¬ S.Uses (pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k t) := fun hu => by
                        have := (R.hwords20Exact c hc20 t htLt).mpr hu; rw [← hhcEq, hbhF] at this; simp at this
                      exact coeff_le_beta_missing_C202 R.fr hz hct hnotUse hrestM hfac
                    · rw [hhcEq] at hmp2
                      obtain ⟨u1, u2, hmp⟩ := (maskPop_eq_two_iff (wordsUnion_lt32 _)).mp (Nat.eq_of_beq_eq_true hmp2)
                      obtain ⟨hu1, hu2, _, _, hallP⟩ := maskPair_some hmp
                      obtain ⟨t, htA, hct, hne1, hne2⟩ := hactiveCrit hact (atomOf a x i j k u1) (atomOf a x i j k u2)
                      obtain ⟨w', hw', rfl⟩ := atomOf_surj R.fr htA
                      have hnotUse : ¬ S.Uses (pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5)) (atomOf a x i j k w') := fun hu => by
                        have hb := (R.hwords20Exact c hc20 w' hw').mpr hu
                        rcases (hallP w' hw').mp hb with rfl | rfl
                        · exact hne1 rfl
                        · exact hne2 rfl
                      exact coeff_le_beta_missing_C202 R.fr hz hct hnotUse hrestM hfac
                  simp [OFF]; omega
                · exact hE2 e he'
              · simp only [hB, ↓reduceIte]; exact hE2
          apply ih (off + 1) (Nat.add nxt 1) (nxt :: varsRev) _ valZ' hrem'
            (by simp; omega) (by simp only [Nat.add_eq]; omega) hZ0' hZB'
          · intro idx vId hidx hget
            rw [hrevCons] at hget
            by_cases hlt : idx < off
            · rw [getAt_append_left _ _ _ (by simp [hlen]; omega)] at hget
              rw [hvalOld vId (hVlt idx vId hlt hget)]; exact hV idx vId hlt hget
            · have heq : idx = off := by omega
              subst heq
              rw [getAt_append_right _ _ _ (by simp [hlen])] at hget
              simp [hlen, getAt] at hget; subst hget; exact hvalNxt
          · intro idx vId hidx hget
            rw [hrevCons] at hget
            by_cases hlt : idx < off
            · rw [getAt_append_left _ _ _ (by simp [hlen]; omega)] at hget
              have := hVlt idx vId hlt hget; simp [Nat.add_eq]; omega
            · have heq : idx = off := by omega
              subst heq
              rw [getAt_append_right _ _ _ (by simp [hlen])] at hget
              simp [hlen, getAt] at hget; subst hget; simp [Nat.add_eq]
          · exact hE3
      · -- !(hasBit w z) = true -> assign ZERO
        have hhwF : hasBit w z = false := Bool.eq_false_iff.mpr hwZ
        simp only [hhwF, Bool.not_false, ↓reduceIte]
        have hzeroOff : rowVec off z = 0 := by
          rcases hspec with ⟨_, _, hnn, _, hposIff⟩ | ⟨cEx, _, _, _, hwEq, _, hcEx, _, _, _, _, hrowEx⟩
          · have hnnZ := hnn z hz
            apply Classical.byContradiction; intro hne0
            have := (hposIff z hz).mp (by omega); rw [hhwF] at this; simp at this
          · have hne : z ≠ cEx := fun eq => by
              subst eq; rw [hwEq, (hasBit_bitOf hcEx hcEx).mpr rfl] at hhwF; simp at hhwF
            rw [hrowEx z hz]; simp [hne]
        apply ih (off + 1) nxt (ZERO :: varsRev) esRev valZ hrem'
          (by simp; omega) hnxt2 hZ0 hZB
        · intro idx vId hidx hget
          rw [hrevCons] at hget
          by_cases hlt : idx < off
          · rw [getAt_append_left _ _ _ (by simp [hlen]; omega)] at hget
            exact hV idx vId hlt hget
          · have heq : idx = off := by omega
            subst heq
            rw [getAt_append_right _ _ _ (by simp [hlen])] at hget
            simp [hlen, getAt] at hget; subst hget; rw [hZ0, hzeroOff]
        · intro idx vId hidx hget
          rw [hrevCons] at hget
          by_cases hlt : idx < off
          · rw [getAt_append_left _ _ _ (by simp [hlen]; omega)] at hget
            exact hVlt idx vId hlt hget
          · have heq : idx = off := by omega
            subst heq
            rw [getAt_append_right _ _ _ (by simp [hlen])] at hget
            simp [hlen, getAt] at hget; subst hget; simp [ZERO]; omega
        · exact hE
  let valZ0 : Nat → Int := fun id => if id = BETA then (betaOf R.fr z : Int) else 0
  have hinitE : ∀ e ∈ ([⟨BETA, ZERO, Nat.add OFF 1⟩] : List Edge),
      e.u < 2 ∧ e.v < 2 ∧ valZ0 e.u - valZ0 e.v ≥ (e.w : Int) - (OFF : Int) := by
    intro e he; simp at he; subst he
    refine ⟨by simp [BETA], by simp [ZERO], ?_⟩
    simp only [valZ0, BETA, ZERO, ↓reduceIte, Nat.one_ne_zero, OFF, Nat.add_eq]
    have := betaOf_pos R.fr z hz; omega
  have hres := hgo 0 raw 2 [] [⟨BETA, ZERO, Nat.add OFF 1⟩] valZ0
    (fun j _ => by simp) rfl (by omega) (by simp [valZ0, ZERO, BETA]) (by simp [valZ0, BETA])
    (fun idx _ h => by omega) (fun idx _ h => by omega) hinitE
  simp only [Nat.zero_add] at hres; exact hres

/-- **Master 2-Colour Pair & Tail Soundness Theorem**:
    If `S` realizes a 2-colour pair or tail (`PairRealized`) and `checkPairCase` returns `true`,
    then `False`. Covers `E99-NN`, `E99-MN`, and `E99-T`. -/
theorem checkPairCase_sound {S : NS} {a x i j k p q r s u v : Int}
    {wordsA wordsB : List (List Nat)} {perm : List Nat}
    {isMid sameEdge : Bool} {extra : Option (Nat × Nat)} {trace : List Step}
    (R : PairRealized S a x i j k p q r s u v wordsA wordsB perm isMid sameEdge extra)
    (hchk : checkPairCase wordsA wordsB perm isMid sameEdge extra trace = true) : False := by
  unfold checkPairCase buildPair at hchk
  dsimp only at hchk
  let words20 := wordsA ++ translateWords10 wordsB perm
  have hw20Len : words20.length = 20 := by
    simp [words20, R.hwordsALen, length_translateWords10]
  let hi := pairHiMask words20 extra
  let raw := pairRawRows words20 extra
  have hrawEx : ∀ idx, ∃ vec : Nat → Int,
      ∀ c w, getAt raw idx = some (c, w) →
        (c < 20 ∧ w ∈ getAtD words20 c [] ∧
          (∀ z, z < 5 → 0 ≤ vec z) ∧
          pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5) =
            vec 0 * a + vec 1 * x + vec 2 * i + vec 3 * j + vec 4 * k ∧
          (∀ z, z < 5 → (0 < vec z ↔ hasBit w z = true))) ∨
        (∃ cEx tEx, extra = some (cEx, tEx) ∧ c = Nat.add 20 tEx ∧ w = bitOf cEx ∧
          sameEdge = true ∧ cEx < 5 ∧ tEx < 5 ∧ cEx ≠ tEx ∧
          (∀ z, z < 5 → 0 ≤ vec z) ∧
          pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5) =
            vec 0 * a + vec 1 * x + vec 2 * i + vec 3 * j + vec 4 * k ∧
          (∀ z, z < 5 → vec z = if z = cEx then (betaOf R.fr cEx : Int) else 0)) := by
    intro idx
    cases hget : getAt raw idx with
    | none => exact ⟨fun _ => 0, fun _ _ h => by simp [hget] at h⟩
    | some cr =>
      rcases pairRawRows_witness R cr (getAt_mem raw idx cr hget) with
        ⟨h1, h2, vec, hv1, hv2, hv3⟩ | ⟨cEx, tEx, hex, hcrEq, hse, hcEx, htEx, hne, vec, hv1, hv2, hv3⟩
      · refine ⟨vec, fun c w h => ?_⟩
        have heq : cr = (c, w) := Option.some.inj h
        subst heq
        exact .inl ⟨h1, h2, hv1, hv2, hv3⟩
      · refine ⟨vec, fun c w h => ?_⟩
        have heq : cr = (c, w) := Option.some.inj h
        rw [heq] at hcrEq
        rcases Prod.mk.inj hcrEq with ⟨rfl, rfl⟩
        rw [heq] at hv2
        exact .inr ⟨cEx, tEx, hex, rfl, rfl, hse, hcEx, htEx, hne, hv1, hv2, hv3⟩
  let rowVec : Nat → Nat → Int := fun idx => Classical.choose (hrawEx idx)
  have hrowSpec := fun idx => Classical.choose_spec (hrawEx idx)
  obtain ⟨v0Val, h0Z, h0B, h0R, h0E⟩ := buildPairAxis_sound R rowVec hrowSpec (z := 0) (by omega)
  obtain ⟨v1Val, h1Z, h1B, h1R, h1E⟩ := buildPairAxis_sound R rowVec hrowSpec (z := 1) (by omega)
  obtain ⟨v2Val, h2Z, h2B, h2R, h2E⟩ := buildPairAxis_sound R rowVec hrowSpec (z := 2) (by omega)
  obtain ⟨v3Val, h3Z, h3B, h3R, h3E⟩ := buildPairAxis_sound R rowVec hrowSpec (z := 3) (by omega)
  obtain ⟨v4Val, h4Z, h4B, h4R, h4E⟩ := buildPairAxis_sound R rowVec hrowSpec (z := 4) (by omega)
  let val : Nat → Nat → Int := fun z =>
    match z with | 0 => v0Val | 1 => v1Val | 2 => v2Val | 3 => v3Val | _ => v4Val
  let B0 : Int := if isMid then p else S.F
  let B1 : Int := if isMid then 0 else p
  let B2 : Int := if sameEdge then u else r
  have hM : Model (atomOf a x i j k) (fun z => (betaOf R.fr z : Int)) val S.mem S.F B0 B1 B2 (pfOf6 p q r s u v)
      ⟨layersPair isMid sameEdge, fVecPair isMid, hi,
       zipRows5 raw
         (buildPairAxis words20 hi extra raw 0).1
         (buildPairAxis words20 hi extra raw 1).1
         (buildPairAxis words20 hi extra raw 2).1
         (buildPairAxis words20 hi extra raw 3).1
         (buildPairAxis words20 hi extra raw 4).1⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro z hz; rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro z hz; exact betaOf_pos R.fr z hz
    · intro t L hL
      have hmid := R.hmid; have hpq := R.hpq; have hrs := R.hrs; have huv := R.huv
      cases hse : sameEdge
      · cases hm : isMid
        · simp only [layersPair, hse, hm, Bool.false_eq_true, ↓reduceIte, B0, B1, B2] at hL ⊢
          rcases t with _ | _ | _ | _ | t <;> simp only [getAt, Option.some.injEq] at hL
          · subst hL; simp [pfOf6, atomOf, OFF]
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · subst hL; simp [pfOf6, atomOf, OFF]
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · simp at hL
        · simp only [layersPair, hse, hm, Bool.false_eq_true, ↓reduceIte, B0, B1, B2] at hL hmid ⊢
          rcases t with _ | _ | _ | _ | t <;> simp only [getAt, Option.some.injEq] at hL
          · subst hL; simp [pfOf6, atomOf, OFF]
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · subst hL; simp [pfOf6, atomOf, OFF]
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · simp at hL
      · have hpar := R.hsameEdge hse
        cases hm : isMid
        · simp only [layersPair, hse, hm, Bool.false_eq_true, ↓reduceIte, B0, B1, B2] at hL ⊢
          rcases t with _ | _ | _ | _ | _ | _ | t <;> simp only [getAt, Option.some.injEq] at hL
          · subst hL; simp [pfOf6, atomOf, OFF]
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · subst hL; simp [pfOf6, atomOf, OFF]
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · simp at hL
        · simp only [layersPair, hse, hm, ↓reduceIte, B0, B1, B2] at hL hmid ⊢
          rcases t with _ | _ | _ | _ | _ | _ | t <;> simp only [getAt, Option.some.injEq] at hL
          · subst hL; simp [pfOf6, atomOf, OFF]
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · subst hL; simp [pfOf6, atomOf, OFF]
          · subst hL; simp [pfOf6, atomOf, OFF]; omega
          · simp at hL
    · have hmid := R.hmid; have hpq := R.hpq
      cases isMid
      · simp [fVecPair, B0, B1, B2, OFF]
      · simp only [↓reduceIte] at hmid; simp [fVecPair, B0, B1, B2, OFF]; omega
    · intro idx row hrow
      obtain ⟨c, w, hget, hlay, hinp, hv0, hv1, hv2, hv3, hv4⟩ :=
        getAt_zipRows5 raw _ _ _ _ _ idx row
          (buildPairAxis_len words20 hi extra raw 0)
          (buildPairAxis_len words20 hi extra raw 1)
          (buildPairAxis_len words20 hi extra raw 2)
          (buildPairAxis_len words20 hi extra raw 3)
          (buildPairAxis_len words20 hi extra raw 4) hrow
      have hidxLt := getAt_lt_length raw idx (c, w) hget
      have hveq : pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5) =
          rowVec idx 0 * a + rowVec idx 1 * x + rowVec idx 2 * i + rowVec idx 3 * j + rowVec idx 4 * k := by
        rcases hrowSpec idx c w hget with ⟨_, _, _, hv, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hv, _⟩ <;> exact hv
      rw [hlay, hinp]
      refine ⟨by change c % 5 < 5; omega, ?_⟩
      dsimp only [val]
      show pfOf6 p q r s u v (c / 5) + atomOf a x i j k (c % 5) =
          v0Val _ * _ + v1Val _ * _ + v2Val _ * _ + v3Val _ * _ + v4Val _ * _
      rw [h0R idx _ hidxLt hv0, h1R idx _ hidxLt hv1, h2R idx _ hidxLt hv2,
          h3R idx _ hidxLt hv3, h4R idx _ hidxLt hv4]
      simpa [atomOf] using hveq
    · intro c hnn; simpa [atomOf] using cone_sound202 R.fr c hnn
    · exact S.gap
    · intro t L hL; exact (R.pfP t).1.1
    · intro t L h zForb hL hh hzF hne hbitF
      by_cases ht4 : t < 4
      · have hc20 : Nat.add (Nat.mul 5 t) h < 20 := by change 5 * t + h < 20; omega
        intro hmem
        have huse : S.Uses (pfOf6 p q r s u v t + atomOf a x i j k h) (atomOf a x i j k zForb) := hmem
        have hd : (Nat.add (Nat.mul 5 t) h) / 5 = t := by change (5 * t + h) / 5 = t; omega
        have hm : (Nat.add (Nat.mul 5 t) h) % 5 = h := by change (5 * t + h) % 5 = h; omega
        have hb := (R.hwords20Exact _ hc20 zForb hzF).mpr (by rwa [hd, hm])
        have hgetHi : getAtD hi (Nat.add (Nat.mul 5 t) h) 31 = wordsUnion (getAtD words20 (Nat.add (Nat.mul 5 t) h) []) := by
          have hltHi : Nat.add (Nat.mul 5 t) h < hi.length := by
            cases extra <;> simp [hi, pairHiMask, hw20Len] <;> omega
          have aux : ∀ (xs : List Nat) (n : Nat), n < xs.length → getAtD xs n 31 = getAtD xs n 0 := by
            intro xs; induction xs with
            | nil => intro _ h'; simp at h'
            | cons a as ih => intro n hn; cases n with | zero => rfl | succ n => exact ih n (by simp at hn; omega)
          rw [aux hi _ hltHi, pairHiMask_lt20 words20 extra hw20Len _ hc20]
        rw [hgetHi, hb] at hbitF; simp at hbitF
      · -- t >= 4: only possible if extra = some (cEx, tEx) (otherwise hi has len 20 and getAtD defaults to 31, whose bits are all true!)
        cases hex : extra with
        | none =>
          have hge20 : hi.length ≤ Nat.add (Nat.mul 5 t) h := by
            change hi.length ≤ 5 * t + h
            simp [hi, pairHiMask, hex, hw20Len]; omega
          have hnone : ∀ (xs : List Nat) (n : Nat), xs.length ≤ n → getAt xs n = none := by
            intro xs; induction xs with
            | nil => intro _ _; rfl
            | cons a as ih => intro n hn; cases n with | zero => simp at hn | succ n => exact ih n (by simp at hn; omega)
          have h31 : getAtD hi (Nat.add (Nat.mul 5 t) h) 31 = 31 := by
            unfold getAtD; rw [hnone hi _ hge20]
          rw [h31] at hbitF
          rcases hasBit_lt5_cases hzF with rfl | rfl | rfl | rfl | rfl <;> simp [hasBit] at hbitF
        | some pEx =>
          rcases pEx with ⟨cEx, tEx⟩
          obtain ⟨hse, hcEx, htEx, hneCT, hentU⟩ := R.hextra cEx tEx hex
          have ht6 : t < 6 := by
            have := getAt_lt_length _ t L hL; cases isMid <;> simp [layersPair, hse] at this <;> omega
          have ht45 : t = 4 ∨ t = 5 := by omega
          rcases ht45 with rfl | rfl
          · -- t = 4 (u): hi[20 + h] = (setAt [30, 29, 27, 23, 15] tEx (bitOf cEx))[h]
            have hidx : Nat.add (Nat.mul 5 4) h = 20 + h := by simp [Nat.add_eq, Nat.mul_eq]
            rw [hidx] at hbitF
            have hval4 : getAtD hi (20 + h) 31 = getAtD (setAt [30, 29, 27, 23, 15] tEx (bitOf cEx)) h 31 := by
              simp only [hi, pairHiMask, hex]
              rw [List.append_assoc, getAtD_append_right _ _ _ _ (by simp [hw20Len])]
              rw [show 20 + h - (words20.map wordsUnion).length = h by simp [hw20Len] <;> omega]
              exact getAtD_append_left _ _ _ _ (by rw [length_setAt]; simp; omega)
            rw [hval4] at hbitF
            by_cases hht : h = tEx
            · subst hht
              have hget := getAt_setAt_self [30, 29, 27, 23, 15] h (bitOf cEx) (by simp; omega)
              rw [getAt_getAtD hget] at hbitF
              have hneZC : zForb ≠ cEx := fun eq => by
                subst eq; rw [(hasBit_bitOf hcEx hcEx).mpr rfl] at hbitF; simp at hbitF
              intro hmem
              have huse : S.Uses (u + atomOf a x i j k h) (atomOf a x i j k zForb) := hmem
              have := atomOf_inj R.fr hzF hcEx (hentU.2.2 _ (atomOf_atom R.fr zForb hzF) huse)
              exact hneZC this
            · have hget := getAt_setAt_ne [30, 29, 27, 23, 15] tEx h (bitOf cEx) hht
              simp only [getAtD, hget] at hbitF
              exfalso
              rcases hasBit_lt5_cases hh with rfl | rfl | rfl | rfl | rfl <;>
                rcases hasBit_lt5_cases hzF with rfl | rfl | rfl | rfl | rfl <;>
                first | exact hne rfl | simp [getAt, hasBit] at hbitF
          · -- t = 5 (v = F - u): hi[25 + h] = (updAt [30, 29, 27, 23, 15] cEx (maskSub _ (bitOf tEx)))[h]
            have hidx : Nat.add (Nat.mul 5 5) h = 25 + h := by simp [Nat.add_eq, Nat.mul_eq]
            rw [hidx] at hbitF
            have hval5 : getAtD hi (25 + h) 31 =
                getAtD (updAt [30, 29, 27, 23, 15] cEx (fun m => maskSub m (bitOf tEx))) h 31 := by
              simp only [hi, pairHiMask, hex]
              rw [List.append_assoc, getAtD_append_right _ _ _ _ (by simp [hw20Len]; omega)]
              rw [show 25 + h - (words20.map wordsUnion).length = 5 + h by simp [hw20Len]; omega]
              rw [getAtD_append_right _ _ _ _ (by rw [length_setAt]; simp)]
              rw [show 5 + h - (setAt [30, 29, 27, 23, 15] tEx (bitOf cEx)).length = h by rw [length_setAt]; simp <;> omega]
            rw [hval5] at hbitF
            by_cases hhc : h = cEx
            · subst hhc
              rw [getAtD_updAt_self _ _ _ _ (by simp; omega), hasBit_maskSub hzF] at hbitF
              by_cases hzt : zForb = tEx
              · subst hzt
                have huseU : S.Uses (u + atomOf a x i j k zForb) (atomOf a x i j k h) :=
                  S.atSingle hentU.1.1 hentU.2.1 hentU.2.2
                exact nocross_uses202 R.huv huseU
              · exfalso
                have hnt : hasBit (bitOf tEx) zForb = false := by
                  cases hb : hasBit (bitOf tEx) zForb
                  · rfl
                  · exact absurd ((hasBit_bitOf htEx hzF).mp hb).symm hzt
                rw [hnt] at hbitF; simp only [Bool.not_false, Bool.and_true] at hbitF
                rcases hasBit_lt5_cases hh with rfl | rfl | rfl | rfl | rfl <;>
                  rcases hasBit_lt5_cases hzF with rfl | rfl | rfl | rfl | rfl <;>
                  first | exact hne rfl | simp [getAtD, getAt, hasBit] at hbitF
            · rw [getAtD_updAt_ne _ _ _ _ _ hhc] at hbitF
              exfalso
              rcases hasBit_lt5_cases hh with rfl | rfl | rfl | rfl | rfl <;>
                rcases hasBit_lt5_cases hzF with rfl | rfl | rfl | rfl | rfl <;>
                first | exact hne rfl | simp [getAtD, getAt, hasBit] at hbitF
    · intro D hsum hne; exact cancelC_sound202 R.fr D (by simpa [atomOf] using hsum) hne
  have hallE : AllEdgesOK val ⟨(buildPairAxis words20 hi extra raw 0).2,
      (buildPairAxis words20 hi extra raw 1).2,
      (buildPairAxis words20 hi extra raw 2).2,
      (buildPairAxis words20 hi extra raw 3).2,
      (buildPairAxis words20 hi extra raw 4).2⟩ := by
    intro z hz
    rcases hasBit_lt5_cases hz with rfl | rfl | rfl | rfl | rfl
    · exact h0E
    · exact h1E
    · exact h2E
    · exact h3E
    · exact h4E
  exact checkTrace_sound (atomOf a x i j k) (fun z => (betaOf R.fr z : Int)) val S.mem S.F
    B0 B1 B2 (pfOf6 p q r s u v) hM trace _ hallE hchk

end
end P20.NS

