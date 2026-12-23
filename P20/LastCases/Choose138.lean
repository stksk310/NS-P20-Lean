module

public import P20.LastCases.Words138
public import P20.LastCases.Cert138

@[expose] public section

/-!
# E138N Choose138: the family list of a table and the real family

`famsOf T` lists the families (split mask, words) of a table as E102 does: splits of free
two-support cells (none, one, or a same-mask pair in different layers with different inputs),
one word for one-support and unsplit two-support cells, both pure words for split cells, and
the eight covers of a three-support cell.  `Setup.realFam` shows that the real split and the
mix-first real words form one of these families.
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

def singlesOf (T : List Nat) : List Nat := (List.range 10).filterMap (fun c => maskSingle (getAtD T c 0))

def freeB (T : List Nat) (c : Nat) : Bool :=
  Nat.beq (maskPop (getAtD T c 0)) 2 && (singlesOf T).all (fun z => !hasBit (getAtD T c 0) z)

def pairsOf (T : List Nat) : List Nat :=
  (List.range 5).flatMap (fun c => (List.range 10).filterMap (fun c' =>
    if Nat.ble 5 c' && freeB T c && freeB T c' && !(Nat.beq c (c' - 5)) &&
      Nat.beq (getAtD T c 0) (getAtD T c' 0) then some (2 ^ c + (2 ^ c' + 0)) else none))

def splitsOf (T : List Nat) : List Nat :=
  [0] ++ ((List.range 10).filter (freeB T)).map (fun c => 2 ^ c + 0) ++ pairsOf T

def cellW (T : List Nat) (sp c : Nat) : List (List Nat) :=
  if Nat.beq (maskPop (getAtD T c 0)) 1 then [[getAtD T c 0]]
  else if Nat.beq (maskPop (getAtD T c 0)) 2 then
    (if hasBit10 sp c then
      (match maskPair (getAtD T c 0) with
       | some (u, v) => [[bitOf u, bitOf v]]
       | none => [])
     else [[getAtD T c 0]])
  else if Nat.beq (maskPop (getAtD T c 0)) 3 then cov3 (getAtD T c 0) else []

def prodL {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap (fun a => (prodL ls).map (a :: ·))

def famsOf (T : List Nat) : List (Nat × List (List Nat)) :=
  (splitsOf T).flatMap (fun sp => (prodL ((List.range 10).map (cellW T sp))).map (fun ws => (sp, ws)))

theorem mem_prodL_range' {α : Type} (f : Nat → List α) (g : Nat → α) :
    ∀ n s, (∀ c, s ≤ c → c < s + n → g c ∈ f c) →
      (List.range' s n).map g ∈ prodL ((List.range' s n).map f) := by
  intro n
  induction n with
  | zero => intro s _; simp [prodL]
  | succ n ih =>
    intro s h
    simp only [List.range'_succ, List.map_cons, prodL]
    rw [List.mem_flatMap]
    refine ⟨g s, h s (by omega) (by omega), List.mem_map.mpr ⟨_, ih (s + 1) (fun c h1 h2 => h c (by omega) (by omega)), rfl⟩⟩

theorem mem_prodL10 {α : Type} (f : Nat → List α) (g : Nat → α) (h : ∀ c, c < 10 → g c ∈ f c) :
    (List.range 10).map g ∈ prodL ((List.range 10).map f) := by
  rw [List.range_eq_range']
  exact mem_prodL_range' f g 10 0 (fun c _ h2 => h c (by omega))

theorem getAtD_map10 {α : Type} (g : Nat → α) (d : α) (c : Nat) (hc : c < 10) :
    getAtD ((List.range 10).map g) c d = g c := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem length_map10 {α : Type} (g : Nat → α) : ((List.range 10).map g).length = 10 := by simp

/-! ## finite facts about masks -/

theorem mask_eq : ∀ m, m < 32 → ∀ m', m' < 32 → (∀ z, z < 5 → hasBit m z = hasBit m' z) → m = m' := by decide

def bitsIs (m : Nat) (P : Nat → Bool) : Bool := (List.range 5).all (fun z => hasBit m z == P z)

theorem bitsIs_iff {m : Nat} {P : Nat → Bool} (h : bitsIs m P = true) (z : Nat) (hz : z < 5) :
    hasBit m z = P z := by
  unfold bitsIs at h
  have := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  simpa using this

theorem bitsIs_of {m : Nat} {P : Nat → Bool} (h : ∀ z, z < 5 → hasBit m z = P z) : bitsIs m P = true := by
  unfold bitsIs
  apply List.all_eq_true.mpr
  intro z hz
  simp [h z (List.mem_range.mp hz)]

theorem pop2 : ∀ m, m < 32 → ∀ u, u < 5 → ∀ v, v < 5 →
    (!(u == v) && bitsIs m (fun z => z == u || z == v)) = true → maskPop m = 2 := by decide

def singleOK (m : Nat) : Bool :=
  match maskSingle m with
  | some z => Nat.blt z 5 && m == bitOf z
  | none => !(maskPop m == 1)

theorem singleOK_all : ∀ m, m < 32 → singleOK m = true := by decide

def pairOK (m : Nat) : Bool :=
  match maskPair m with
  | some (u, v) => Nat.blt u 5 && Nat.blt v 5 && !(u == v) && bitsIs m (fun z => z == u || z == v)
  | none => !(maskPop m == 2)

theorem pairOK_all : ∀ m, m < 32 → pairOK m = true := by decide

theorem single_bits {m : Nat} (hm : m < 32) {z : Nat} (h : maskSingle m = some z) : z < 5 ∧ m = bitOf z := by
  have := singleOK_all m hm
  unfold singleOK at this
  rw [h] at this
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at this
  exact this

theorem pop1_single {m : Nat} (hm : m < 32) (h : maskPop m = 1) : ∃ z, maskSingle m = some z := by
  have := singleOK_all m hm
  unfold singleOK at this
  split at this
  · rename_i z hz; exact ⟨z, hz⟩
  · rw [h] at this; cases this

theorem pair_bits {m : Nat} (hm : m < 32) {u v : Nat} (h : maskPair m = some (u, v)) :
    u < 5 ∧ v < 5 ∧ u ≠ v ∧ ∀ z, z < 5 → (hasBit m z = true ↔ z = u ∨ z = v) := by
  have := pairOK_all m hm
  unfold pairOK at this
  rw [h] at this
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨h1, h2, h3, fun z hz => ?_⟩
  rw [bitsIs_iff h4 z hz]
  simp

theorem pop2_pair {m : Nat} (hm : m < 32) (h : maskPop m = 2) : ∃ u v, maskPair m = some (u, v) := by
  have := pairOK_all m hm
  unfold pairOK at this
  split at this
  · rename_i u v huv; exact ⟨u, v, huv⟩
  · rw [h] at this; cases this

theorem pop3_mem : ∀ m, m < 32 → maskPop m = 3 → m ∈ masks3 := by decide

theorem hb10_one : ∀ c1, c1 < 10 → ∀ c, c < 10 → hasBit10 (2 ^ c1 + 0) c = (c == c1) := by decide

theorem hb10_two : ∀ c1, c1 < 10 → ∀ c2, c2 < 10 → c1 < c2 → ∀ c, c < 10 →
    hasBit10 (2 ^ c1 + (2 ^ c2 + 0)) c = (c == c1 || c == c2) := by decide

theorem hb10_zero : ∀ c, c < 10 → hasBit10 0 c = false := by decide

theorem maskOf_lt (os : List Out) (c : Nat) : maskOf os c < 32 := by
  unfold maskOf; split <;> split <;> split <;> split <;> split <;> omega

theorem mask_lt (os : List Out) (c : Nat) (hc : c < 10) : getAtD (tabOf os) c 0 < 32 := by
  rw [getAtD_tabOf os c hc]; exact maskOf_lt os c

theorem pf_cell (p q r s a x i j k : Int) (c : Nat) (hc : c < 10) :
    pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5) = cellV p q a x i j k c := by
  unfold cellV
  by_cases h5 : c < 5
  · rw [if_pos h5, show c / 5 = 0 by omega]; rfl
  · rw [if_neg h5, show c / 5 = 1 by omega]; rfl

section
variable {S : NS} {a x i j k p q r s : Int} {y : Nat} (U : Setup S a x i j k p q r s y)
include U

theorem Setup.mask_iff {os : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC))
    (c : Nat) (hc : c < 10) (z : Nat) (hz : z < 5) :
    hasBit (getAtD (tabOf os) c 0) z = true ↔ S.Uses (cellV p q a x i j k c) (atomOf a x i j k z) := by
  rw [U.tab_exact hos c hc z hz, pf_cell p q r s a x i j k c hc]

theorem Setup.split_bits {os : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC))
    {c u v : Nat} (hc : c < 10) (h : SplitC S p q a x i j k c u v) (z : Nat) (hz : z < 5) :
    hasBit (getAtD (tabOf os) c 0) z = true ↔ z = u ∨ z = v := by
  rw [U.mask_iff hos c hc z hz]
  obtain ⟨hu, hv, _, uu, uv, sup, _⟩ := h
  constructor
  · intro w
    rcases sup _ (U.atom z hz) w with e | e
    · exact .inl (atomOf_inj U.fr hz hu e)
    · exact .inr (atomOf_inj U.fr hz hv e)
  · rintro (rfl | rfl)
    · exact uu
    · exact uv

theorem Setup.single_of_mask {os : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC))
    {c z : Nat} (hc : c < 10) (h : maskSingle (getAtD (tabOf os) c 0) = some z) :
    z < 5 ∧ S.Single (cellV p q a x i j k c) (atomOf a x i j k z) := by
  obtain ⟨hz, hm⟩ := single_bits (mask_lt os c hc) h
  refine ⟨hz, fun b hb ub => ?_⟩
  obtain ⟨z', hz', rfl⟩ := atomOf_surj U.fr hb
  have := (U.mask_iff hos c hc z' hz').mpr ub
  rw [hm, hasBit_bitOf z hz z' hz'] at this
  rw [show z' = z from (beq_iff_eq.mp this).symm]

theorem Setup.free_of_split {os : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC))
    {c u v : Nat} (hc : c < 10) (h : SplitC S p q a x i j k c u v) : freeB (tabOf os) c = true := by
  have bits := U.split_bits hos hc h
  unfold freeB
  rw [Bool.and_eq_true]
  constructor
  · apply beqT
    apply pop2 _ (mask_lt os c hc) u h.1 v h.2.1
    rw [Bool.and_eq_true]
    refine ⟨by simpa using h.2.2.1, bitsIs_of (fun z hz => ?_)⟩
    apply Bool.eq_iff_iff.mpr
    rw [bits z hz]; simp
  · apply List.all_eq_true.mpr
    intro z hz
    unfold singlesOf at hz
    obtain ⟨c', hc', hs⟩ := List.mem_filterMap.mp hz
    have hc' := List.mem_range.mp hc'
    obtain ⟨hz5, hsg⟩ := U.single_of_mask hos hc' hs
    have nx1 := U.split_no_x hc h; have nx2 := U.split_no_x hc h.symm
    have ny1 := U.split_no_y hc h; have ny2 := U.split_no_y hc h.symm
    cases hbz : hasBit (getAtD (tabOf os) c 0) z
    · rfl
    · exfalso
      have huv := (bits z hz5).mp hbz
      rcases U.single_cell c' hc' _ hsg with ⟨_, e⟩ | ⟨e, _⟩
      · have := atomOf_inj U.fr hz5 (by omega) (show atomOf a x i j k z = atomOf a x i j k 1 from e)
        omega
      · have := atomOf_inj U.fr hz5 U.hy5 e
        omega

theorem Setup.split_pair {os : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC))
    {c c' u v u' v' : Nat} (hc : c < 10) (hc' : c' < 10) (ne : c ≠ c')
    (h : SplitC S p q a x i j k c u v) (h' : SplitC S p q a x i j k c' u' v') :
    (c < 5 ↔ ¬ c' < 5) ∧ c % 5 ≠ c' % 5 ∧ getAtD (tabOf os) c 0 = getAtD (tabOf os) c' 0 := by
  obtain ⟨e, l, m⟩ := U.split_two hc hc' ne h h'
  refine ⟨l, m, mask_eq _ (mask_lt os c hc) _ (mask_lt os c' hc') (fun z hz => ?_)⟩
  apply Bool.eq_iff_iff.mpr
  rw [U.mask_iff hos c hc z hz, U.mask_iff hos c' hc' z hz, e]

open Classical in
theorem Setup.realSplit {os : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC)) :
    ∃ sp ∈ splitsOf (tabOf os), ∀ c, c < 10 →
      (hasBit10 sp c = true ↔ ∃ u v, SplitC S p q a x i j k c u v) := by
  let P : Nat → Prop := fun c => ∃ u v, SplitC S p q a x i j k c u v
  let L := (List.range 10).filter (fun c => decide (P c))
  have memL : ∀ c, c ∈ L ↔ c < 10 ∧ P c := by
    intro c; simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
  have srt : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have pr : ∀ c c', c ∈ L → c' ∈ L → c ≠ c' →
      (c < 5 ↔ ¬ c' < 5) ∧ c % 5 ≠ c' % 5 ∧ getAtD (tabOf os) c 0 = getAtD (tabOf os) c' 0 := by
    intro c c' h h' ne
    obtain ⟨hc, u, v, hs⟩ := (memL c).mp h
    obtain ⟨hc', u', v', hs'⟩ := (memL c').mp h'
    exact U.split_pair hos hc hc' ne hs hs'
  have fr : ∀ c, c ∈ L → freeB (tabOf os) c = true := by
    intro c h
    obtain ⟨hc, u, v, hs⟩ := (memL c).mp h
    exact U.free_of_split hos hc hs
  match hL : L with
  | [] =>
    refine ⟨0, by simp [splitsOf], fun c hc => ?_⟩
    rw [hb10_zero c hc]
    constructor
    · intro h; cases h
    · intro h; have := (memL c).mpr ⟨hc, h⟩; cases this
  | [c1] =>
    have h1 : c1 ∈ [c1] := by simp
    have hc1 := ((memL c1).mp h1).1
    refine ⟨2 ^ c1 + 0, ?_, fun c hc => ?_⟩
    · unfold splitsOf
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨c1, List.mem_filter.mpr ⟨List.mem_range.mpr hc1, fr c1 h1⟩, rfl⟩
    · rw [hb10_one c1 hc1 c hc]
      constructor
      · intro h; have := beq_iff_eq.mp h; subst this; exact ((memL c).mp h1).2
      · intro h; have := (memL c).mpr ⟨hc, h⟩; simp at this; simp [this]
  | [c1, c2] =>
    have h1 : c1 ∈ [c1, c2] := by simp
    have h2 : c2 ∈ [c1, c2] := by simp
    have hc1 := ((memL c1).mp h1).1
    have hc2 := ((memL c2).mp h2).1
    have lt : c1 < c2 := by simp at srt; exact srt
    obtain ⟨lay, inp, me⟩ := pr c1 c2 h1 h2 (by omega)
    have l1 : c1 < 5 := by
      by_cases h : c1 < 5
      · exact h
      · exfalso; have := lay.mpr (by omega); omega
    have l2 : 5 ≤ c2 := by have := lay.mp l1; omega
    refine ⟨2 ^ c1 + (2 ^ c2 + 0), ?_, fun c hc => ?_⟩
    · unfold splitsOf pairsOf
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨c1, List.mem_range.mpr l1, List.mem_filterMap.mpr ⟨c2, List.mem_range.mpr hc2, ?_⟩⟩
      have nb : Nat.beq c1 (c2 - 5) = false := by
        cases h : Nat.beq c1 (c2 - 5)
        · rfl
        · have := Nat.eq_of_beq_eq_true h; omega
      rw [Nat.ble_eq_true_of_le l2, fr c1 h1, fr c2 h2, nb, beqT me]
      rfl
    · rw [hb10_two c1 hc1 c2 hc2 lt c hc]
      constructor
      · intro h
        rcases Bool.or_eq_true _ _ ▸ h with h | h
        · have := beq_iff_eq.mp h; subst this; exact ((memL c).mp h1).2
        · have := beq_iff_eq.mp h; subst this; exact ((memL c).mp h2).2
      · intro h; have := (memL c).mpr ⟨hc, h⟩
        simp at this
        rcases this with rfl | rfl <;> simp
  | c1 :: c2 :: c3 :: rest =>
    exfalso
    have h1 : c1 ∈ c1 :: c2 :: c3 :: rest := by simp
    have h2 : c2 ∈ c1 :: c2 :: c3 :: rest := by simp
    have h3 : c3 ∈ c1 :: c2 :: c3 :: rest := by simp
    simp only [List.pairwise_cons, List.mem_cons] at srt
    have a12 : c1 < c2 := srt.1 c2 (.inl rfl)
    have a13 : c1 < c3 := srt.1 c3 (.inr (.inl rfl))
    have a23 : c2 < c3 := srt.2.1 c3 (.inl rfl)
    have p12 := (pr c1 c2 h1 h2 (by omega)).1
    have p13 := (pr c1 c3 h1 h3 (by omega)).1
    have p23 := (pr c2 c3 h2 h3 (by omega)).1
    by_cases q1 : c1 < 5 <;> by_cases q2 : c2 < 5 <;> by_cases q3 : c3 < 5 <;> simp_all

/-- the real family: words real and pure, split cells pure -/
structure RealFam (S : NS) (p q a x i j k : Int) (T : List Nat) (sp : Nat) (ws : List (List Nat)) : Prop where
  len : ws.length = 10
  real : ∀ c, c < 10 → ∀ w ∈ getAtD ws c [], w < 32 ∧ ∃ lst, S.Z (cellV p q a x i j k c) lst ∧
    ∀ z, z < 5 → (hasBit w z = true ↔ atomOf a x i j k z ∈ lst)
  split : ∀ c, c < 10 → hasBit10 sp c = true → ∃ u v, maskPair (getAtD T c 0) = some (u, v) ∧
    ∀ lst, S.Z (cellV p q a x i j k c) lst → (∀ t ∈ lst, t = atomOf a x i j k u) ∨ (∀ t ∈ lst, t = atomOf a x i j k v)
  pure : ∀ c, c < 10 → ∀ w ∈ getAtD ws c [], maskPop w = 1 → ∀ z, z < 5 → w = bitOf z →
    ∀ lst, S.Z (cellV p q a x i j k c) lst → atomOf a x i j k z ∈ lst → ∀ t ∈ lst, t = atomOf a x i j k z

def CellOK (S : NS) (p q a x i j k : Int) (c : Nat) (wc : List Nat) : Prop :=
  (∀ w ∈ wc, w < 32 ∧ ∃ lst, S.Z (cellV p q a x i j k c) lst ∧
    ∀ z, z < 5 → (hasBit w z = true ↔ atomOf a x i j k z ∈ lst)) ∧
  (∀ w ∈ wc, maskPop w = 1 → ∀ z, z < 5 → w = bitOf z →
    ∀ lst, S.Z (cellV p q a x i j k c) lst → atomOf a x i j k z ∈ lst → ∀ t ∈ lst, t = atomOf a x i j k z)

theorem Setup.cell_mem (c : Nat) : S.mem (cellV p q a x i j k c) ∧ 0 < cellV p q a x i j k c := by
  have hu := U.pq_cell c
  have hh := U.atom (c % 5) (Nat.mod_lt _ (by omega))
  unfold cellV
  exact ⟨hu.1.2 _ hh.1 hh.2.1, by have := S.pfPositive hu.1; have := hh.2.1; omega⟩

/-- a factorization through a used letter -/
theorem Setup.fac_with (c : Nat) {z : Nat} (hz : z < 5) (u : S.Uses (cellV p q a x i j k c) (atomOf a x i j k z)) :
    ∃ lst, S.Z (cellV p q a x i j k c) lst ∧ atomOf a x i j k z ∈ lst := by
  obtain ⟨w0, hw0⟩ := S.factor u
  refine ⟨atomOf a x i j k z :: w0, ⟨fun t ht => ?_, by rw [List.sum_cons, hw0.2]; omega⟩, by simp⟩
  rcases List.mem_cons.mp ht with rfl | ht
  · exact U.atom z hz
  · exact hw0.1 t ht

omit U in
/-- pure transfer: two letters `u', v'` among `{u, v}` -/
theorem pure_among {α : Type} {lst : List α} {f : Nat → α} {u v u' v' : Nat}
    (hu' : u' = u ∨ u' = v) (hv' : v' = u ∨ v' = v)
    (h : (∀ t ∈ lst, t = f u') ∨ (∀ t ∈ lst, t = f v')) :
    (∀ t ∈ lst, t = f u) ∨ (∀ t ∈ lst, t = f v) := by
  rcases h with h | h
  · rcases hu' with rfl | rfl
    · exact .inl h
    · exact .inr h
  · rcases hv' with rfl | rfl
    · exact .inl h
    · exact .inr h

theorem Setup.cellWords {os : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC))
    {sp : Nat} (hsp : ∀ c, c < 10 → (hasBit10 sp c = true ↔ ∃ u v, SplitC S p q a x i j k c u v))
    (c : Nat) (hc : c < 10)
    (hb : 1 ≤ maskPop (getAtD (tabOf os) c 0) ∧ maskPop (getAtD (tabOf os) c 0) ≤ 3) :
    ∃ wc ∈ cellW (tabOf os) sp c, CellOK S p q a x i j k c wc := by
  have hM := U.mask_iff hos c hc
  have hlt := mask_lt os c hc
  have hcm := U.cell_mem c
  rcases (by omega : maskPop (getAtD (tabOf os) c 0) = 1 ∨ maskPop (getAtD (tabOf os) c 0) = 2 ∨
      maskPop (getAtD (tabOf os) c 0) = 3) with h1 | h2 | h3
  · -- one letter
    obtain ⟨z, hsz⟩ := pop1_single hlt h1
    obtain ⟨hz, hmz⟩ := single_bits hlt hsz
    have only : ∀ t, S.Atom t → S.Uses (cellV p q a x i j k c) t → t = atomOf a x i j k z := by
      intro t ht ut
      obtain ⟨z', hz', rfl⟩ := atomOf_surj U.fr ht
      have := (hM z' hz').mpr ut
      rw [hmz, hasBit_bitOf z hz z' hz'] at this
      rw [(beq_iff_eq.mp this)]
    refine ⟨[getAtD (tabOf os) c 0], by unfold cellW; rw [beqT h1]; simp, ?_, ?_⟩
    · intro w hw
      rw [List.mem_singleton] at hw; subst hw
      refine ⟨hlt, ?_⟩
      obtain ⟨lst, hl⟩ := S.factor hcm.1
      refine ⟨lst, hl, fun z' hz' => ⟨fun hb' => ?_, fun hm => (hM z' hz').mpr (uses_of_mem hl hm)⟩⟩
      rw [hmz, hasBit_bitOf z hz z' hz'] at hb'
      have e := beq_iff_eq.mp hb'; subst e
      cases lst with
      | nil => have := hl.2; simp at this; omega
      | cons t rest =>
        have := only t (hl.1 t (by simp)) (uses_of_mem hl (by simp))
        rw [← this]; simp
    · intro w hw _ z0 hz0 hwz lst hl _ t ht
      rw [List.mem_singleton] at hw
      have e : z0 = z := bitOf_inj z0 hz0 z hz (by rw [← hwz, hw, hmz])
      subst e
      exact only t (hl.1 t ht) (uses_of_mem hl ht)
  · -- two letters
    obtain ⟨u, v, hp⟩ := pop2_pair hlt h2
    obtain ⟨hu, hv, ne, bits⟩ := pair_bits hlt hp
    have hne : atomOf a x i j k u ≠ atomOf a x i j k v := fun e => ne (atomOf_inj U.fr hu hv e)
    have uu := (hM u hu).mp ((bits u hu).mpr (.inl rfl))
    have uv := (hM v hv).mp ((bits v hv).mpr (.inr rfl))
    have sup : ∀ t, S.Atom t → S.Uses (cellV p q a x i j k c) t →
        t = atomOf a x i j k u ∨ t = atomOf a x i j k v := by
      intro t ht ut
      obtain ⟨z', hz', rfl⟩ := atomOf_surj U.fr ht
      rcases (bits z' hz').mp ((hM z' hz').mpr ut) with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    by_cases hs : hasBit10 sp c = true
    · obtain ⟨u', v', hs'⟩ := (hsp c hc).mp hs
      have mu' := (bits u' hs'.1).mp ((U.split_bits hos hc hs' u' hs'.1).mpr (.inl rfl))
      have mv' := (bits v' hs'.2.1).mp ((U.split_bits hos hc hs' v' hs'.2.1).mpr (.inr rfl))
      have pure : ∀ lst, S.Z (cellV p q a x i j k c) lst →
          (∀ t ∈ lst, t = atomOf a x i j k u) ∨ (∀ t ∈ lst, t = atomOf a x i j k v) :=
        fun lst hl => pure_among mu' mv' (hs'.2.2.2.2.2.2 lst hl)
      refine ⟨[bitOf u, bitOf v], by unfold cellW; rw [if_neg (by rw [h2]; decide), beqT h2, if_pos hs, hp]; simp, ?_, ?_⟩
      · intro w hw
        have one : ∀ z, z < 5 → S.Uses (cellV p q a x i j k c) (atomOf a x i j k z) →
            (z = u ∨ z = v) → w = bitOf z → w < 32 ∧ ∃ lst, S.Z (cellV p q a x i j k c) lst ∧
              ∀ z', z' < 5 → (hasBit w z' = true ↔ atomOf a x i j k z' ∈ lst) := by
          intro z hz uz hzuv hw'
          subst hw'
          obtain ⟨lst, hl, hm⟩ := U.fac_with c hz uz
          have pz : ∀ t ∈ lst, t = atomOf a x i j k z := by
            rcases pure lst hl with h | h <;> rcases hzuv with rfl | rfl
            · exact h
            · exact absurd (h _ hm) (Ne.symm hne)
            · exact absurd (h _ hm) hne
            · exact h
          refine ⟨by rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with
            rfl | rfl | rfl | rfl | rfl <;> decide, lst, hl, fun z' hz' => ?_⟩
          rw [hasBit_bitOf z hz z' hz', beq_iff_eq]
          constructor
          · rintro rfl; exact hm
          · intro h; exact (atomOf_inj U.fr hz' hz (pz _ h)).symm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact one u hu uu (.inl rfl) rfl
        · exact one v hv uv (.inr rfl) rfl
      · intro w hw _ z0 hz0 hwz lst hl hm t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have hz0' : z0 = u ∨ z0 = v := by
          rcases hw with rfl | rfl
          · exact .inl (bitOf_inj z0 hz0 u hu hwz.symm)
          · exact .inr (bitOf_inj z0 hz0 v hv hwz.symm)
        rcases pure lst hl with h | h <;> rcases hz0' with rfl | rfl
        · exact h t ht
        · exact absurd (h _ hm) (Ne.symm hne)
        · exact absurd (h _ hm) hne
        · exact h t ht
    · have nsp : ¬ SplitC S p q a x i j k c u v := fun h => hs ((hsp c hc).mpr ⟨u, v, h⟩)
      have : ¬ ∀ lst, S.Z (cellV p q a x i j k c) lst →
          (∀ t ∈ lst, t = atomOf a x i j k u) ∨ (∀ t ∈ lst, t = atomOf a x i j k v) :=
        fun h => nsp ⟨hu, hv, ne, uu, uv, sup, h⟩
      obtain ⟨lst, hl, hn⟩ : ∃ lst, S.Z (cellV p q a x i j k c) lst ∧
          ¬ ((∀ t ∈ lst, t = atomOf a x i j k u) ∨ (∀ t ∈ lst, t = atomOf a x i j k v)) := by
        apply Classical.byContradiction
        intro h
        exact this (fun lst hl => Classical.byContradiction (fun h' => h ⟨lst, hl, h'⟩))
      have memu : atomOf a x i j k u ∈ lst := by
        apply Classical.byContradiction
        intro hnu
        apply hn; right
        intro t ht
        rcases sup t (hl.1 t ht) (uses_of_mem hl ht) with rfl | e
        · exact absurd ht hnu
        · exact e
      have memv : atomOf a x i j k v ∈ lst := by
        apply Classical.byContradiction
        intro hnv
        apply hn; left
        intro t ht
        rcases sup t (hl.1 t ht) (uses_of_mem hl ht) with e | rfl
        · exact e
        · exact absurd ht hnv
      refine ⟨[getAtD (tabOf os) c 0], by unfold cellW; rw [if_neg (by rw [h2]; decide), beqT h2, if_neg hs]; simp, ?_, ?_⟩
      · intro w hw
        rw [List.mem_singleton] at hw; subst hw
        refine ⟨hlt, lst, hl, fun z hz => ⟨fun hb' => ?_, fun hm => (hM z hz).mpr (uses_of_mem hl hm)⟩⟩
        rcases (bits z hz).mp hb' with rfl | rfl
        · exact memu
        · exact memv
      · intro w hw hp1
        rw [List.mem_singleton] at hw; subst hw
        rw [h2] at hp1; cases hp1
  · -- three letters
    obtain ⟨cv, hcv, hr, hp⟩ := words3 U.fr (pop3_mem _ hlt h3) hM
    refine ⟨cv, ?_, hr, hp⟩
    unfold cellW
    rw [if_neg (by rw [h3]; decide), if_neg (by rw [h3]; decide), beqT h3]
    exact hcv

open Classical in
/-- **the real family is one of `famsOf T`** -/
theorem Setup.realFam {os : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC))
    (hb : ∀ c, c < 10 → 1 ≤ maskPop (getAtD (tabOf os) c 0) ∧ maskPop (getAtD (tabOf os) c 0) ≤ 3) :
    ∃ f ∈ famsOf (tabOf os), RealFam S p q a x i j k (tabOf os) f.1 f.2 := by
  obtain ⟨sp, hsp, hspc⟩ := U.realSplit hos
  let wsel : Nat → List Nat := fun c =>
    if hc : c < 10 then Classical.choose (U.cellWords hos hspc c hc (hb c hc)) else []
  have wspec : ∀ c (hc : c < 10), wsel c ∈ cellW (tabOf os) sp c ∧ CellOK S p q a x i j k c (wsel c) := by
    intro c hc
    simp only [wsel, hc, dite_true]
    exact Classical.choose_spec (U.cellWords hos hspc c hc (hb c hc))
  let ws := (List.range 10).map wsel
  have gw : ∀ c, c < 10 → getAtD ws c [] = wsel c := fun c hc => getAtD_map10 wsel [] c hc
  refine ⟨(sp, ws), ?_, ⟨length_map10 wsel, fun c hc w hw => ?_, fun c hc hs => ?_,
    fun c hc w hw => ?_⟩⟩
  · unfold famsOf
    refine List.mem_flatMap.mpr ⟨sp, hsp, List.mem_map.mpr ⟨ws, ?_, rfl⟩⟩
    exact mem_prodL10 _ wsel (fun c hc => (wspec c hc).1)
  · rw [gw c hc] at hw; exact (wspec c hc).2.1 w hw
  · obtain ⟨u', v', hs'⟩ := (hspc c hc).mp hs
    have hlt := mask_lt os c hc
    have hfree := U.free_of_split hos hc hs'
    unfold freeB at hfree
    rw [Bool.and_eq_true] at hfree
    obtain ⟨u, v, hp⟩ := pop2_pair hlt (Nat.eq_of_beq_eq_true hfree.1)
    obtain ⟨hu, hv, _, bits⟩ := pair_bits hlt hp
    have mu' := (bits u' hs'.1).mp ((U.split_bits hos hc hs' u' hs'.1).mpr (.inl rfl))
    have mv' := (bits v' hs'.2.1).mp ((U.split_bits hos hc hs' v' hs'.2.1).mpr (.inr rfl))
    exact ⟨u, v, hp, fun lst hl => pure_among mu' mv' (hs'.2.2.2.2.2.2 lst hl)⟩
  · rw [gw c hc] at hw; exact (wspec c hc).2.2 w hw

end
end P20.E138
