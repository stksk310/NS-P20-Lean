module

public import P20.LastCases.MidFam138

@[expose] public section

/-!
# E138N MidReal138: a one-mark-one-edge mid colour realizes one of the families `midFams T`,
`T ∈ midTabs`, as an E202N `SingleRealized` (stage 1, `isMid`), the five cells twice.
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

variable {S : NS}

def singles5 (T : List Nat) : List Nat := (List.range 5).filterMap (fun c => maskSingle (getAtD T c 0))

def freeB5 (T : List Nat) (c : Nat) : Bool :=
  Nat.beq (maskPop (getAtD T c 0)) 2 && (singles5 T).all (fun z => !hasBit (getAtD T c 0) z)

def midSplits (T : List Nat) : List Nat := [0] ++ ((List.range 5).filter (freeB5 T)).map (fun c => 2 ^ c + 0)

def midFams (T : List Nat) : List (Nat × List (List Nat)) :=
  (midSplits T).flatMap (fun sp => (prodL ((List.range 5).map (cellW T sp))).map (fun ws => (sp, ws)))

/-- the ten cells of the checker: the five mid cells twice -/
def dupSp (sp : Nat) : Nat := sp + 32 * sp

theorem hb10_dup : ∀ sp, sp < 32 → ∀ c, c < 10 → hasBit10 (dupSp sp) c = hasBit10 sp (c % 5) := by decide

theorem midTabs_pop : ∀ T ∈ midTabs, T.length = 5 ∧
    ∀ c, c < 5 → 1 ≤ maskPop (getAtD T c 0) ∧ maskPop (getAtD T c 0) ≤ 3 := by decide +kernel

theorem getAtD_dup {α : Type} (L : List α) (hL : L.length = 5) (c : Nat) (hc : c < 10) (d : α) :
    getAtD (L ++ L) c d = getAtD L (c % 5) d := by
  match L, hL with
  | [l0, l1, l2, l3, l4], _ =>
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem getAtD_map5 {α : Type} (g : Nat → α) (d : α) (c : Nat) (hc : c < 5) :
    getAtD ((List.range 5).map g) c d = g c := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem midT_len (a x i j k f : Int) : (midT S a x i j k f).length = 5 := by simp [midT]

section
variable {a x i j k f r : Int} {y : Nat} (U : MidSetup S a x i j k f r y)
include U

theorem MidSetup.free_of_split {c u w : Nat} (hc : c < 5) (h : SplitV S a x i j k (midV f a x i j k c) u w) :
    freeB5 (midT S a x i j k f) c = true := by
  have hlt := U.mask_lt c hc
  have bits : ∀ z, z < 5 → (hasBit (getAtD (midT S a x i j k f) c 0) z = true ↔ z = u ∨ z = w) := by
    intro z hz
    rw [U.bit c hc z hz]
    obtain ⟨hu, hw, _, uu, uw, sup, _⟩ := h
    constructor
    · intro wz
      rcases sup _ (U.atom z hz) wz with e | e
      · exact .inl (atomOf_inj U.fr hz hu e)
      · exact .inr (atomOf_inj U.fr hz hw e)
    · rintro (rfl | rfl)
      · exact uu
      · exact uw
  unfold freeB5
  rw [Bool.and_eq_true]
  constructor
  · apply beqT
    apply pop2 _ hlt u h.1 w h.2.1
    rw [Bool.and_eq_true]
    refine ⟨by simpa using h.2.2.1, bitsIs_of (fun z hz => ?_)⟩
    apply Bool.eq_iff_iff.mpr
    rw [bits z hz]; simp
  · apply List.all_eq_true.mpr
    intro z hz
    unfold singles5 at hz
    obtain ⟨c', hc', hs⟩ := List.mem_filterMap.mp hz
    have hc' := List.mem_range.mp hc'
    obtain ⟨hz5, hm⟩ := single_bits (U.mask_lt c' hc') hs
    have hsg : S.Single (midV f a x i j k c') (atomOf a x i j k z) := by
      intro t ht ut
      obtain ⟨z', hz', rfl⟩ := atomOf_surj U.fr ht
      have := (U.bit c' hc' z' hz').mpr ut
      rw [hm, hasBit_bitOf z hz5 z' hz'] at this
      rw [beq_iff_eq.mp this]
    have nx1 := U.split_no_x h; have nx2 := U.split_no_x h.symm
    have ny1 := U.split_no_y h; have ny2 := U.split_no_y h.symm
    cases hbz : hasBit (getAtD (midT S a x i j k f) c 0) z
    · rfl
    · exfalso
      have huv := (bits z hz5).mp hbz
      rcases U.single_cell c' hc' _ hsg with ⟨_, e⟩ | ⟨e, _⟩
      · have := atomOf_inj U.fr hz5 (by omega) (show atomOf a x i j k z = atomOf a x i j k 1 from e)
        omega
      · have := atomOf_inj U.fr hz5 U.hy5 e
        omega

open Classical in
theorem MidSetup.realSplit : ∃ sp ∈ midSplits (midT S a x i j k f), sp < 32 ∧ ∀ c, c < 5 →
    (hasBit10 sp c = true ↔ ∃ u w, SplitV S a x i j k (midV f a x i j k c) u w) := by
  by_cases hex : ∃ c, c < 5 ∧ ∃ u w, SplitV S a x i j k (midV f a x i j k c) u w
  · obtain ⟨c1, hc1, u1, w1, h1⟩ := hex
    refine ⟨2 ^ c1 + 0, ?_, by rcases (by omega : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 ∨ c1 = 3 ∨ c1 = 4) with
      rfl | rfl | rfl | rfl | rfl <;> decide, fun c hc => ?_⟩
    · unfold midSplits
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨c1, List.mem_filter.mpr ⟨List.mem_range.mpr hc1, U.free_of_split hc1 h1⟩, rfl⟩
    · rw [hb10_one c1 (by omega) c (by omega)]
      constructor
      · intro h; have := beq_iff_eq.mp h; subst this; exact ⟨u1, w1, h1⟩
      · rintro ⟨u, w, h⟩
        have := U.split_one hc hc1 h h1
        subst this; simp
  · refine ⟨0, by simp [midSplits], by omega, fun c hc => ?_⟩
    rw [hb10_zero c (by omega)]
    constructor
    · intro h; cases h
    · rintro ⟨u, w, h⟩; exact absurd ⟨c, hc, u, w, h⟩ hex

/-- **E99-M families.**  Stage `2` (rows of the neighbour colour) is available when `r ≠ F - r`. -/
theorem MidSetup.realized : ∃ e ∈ midFams (midT S a x i j k f), ∀ st, st ≠ 0 → (st = 2 → r ≠ S.F - r) →
    SingleRealized S a x i j k f f r (S.F - r) (midT S a x i j k f ++ midT S a x i j k f)
      (dupSp e.1) (e.2 ++ e.2) st true := by
  have hT := U.inTabs
  obtain ⟨hlen, hpop⟩ := midTabs_pop _ hT
  obtain ⟨sp, hsp, sp32, hspc⟩ := U.realSplit
  let wsel : Nat → List Nat := fun c =>
    if hc : c < 5 then Classical.choose (cellWordsV U.fr (U.cell c hc) (U.mask_lt c hc)
      (fun z hz => U.bit c hc z hz) (hspc c hc) (hpop c hc)) else []
  have wspec : ∀ c (hc : c < 5), wsel c ∈ cellW (midT S a x i j k f) sp c ∧
      CellV S a x i j k (midV f a x i j k c) (wsel c) := by
    intro c hc
    simp only [wsel, hc, dite_true]
    exact Classical.choose_spec (cellWordsV U.fr (U.cell c hc) (U.mask_lt c hc)
      (fun z hz => U.bit c hc z hz) (hspc c hc) (hpop c hc))
  let ws := (List.range 5).map wsel
  have wlen : ws.length = 5 := by simp [ws]
  have gw : ∀ c, c < 10 → getAtD (ws ++ ws) c [] = wsel (c % 5) := by
    intro c hc; rw [getAtD_dup ws wlen c hc, getAtD_map5 wsel [] _ (Nat.mod_lt _ (by omega))]
  have gt : ∀ c, c < 10 → getAtD (midT S a x i j k f ++ midT S a x i j k f) c 0 =
      getAtD (midT S a x i j k f) (c % 5) 0 := fun c hc => getAtD_dup _ (midT_len _ _ _ _ _ _) c hc 0
  have pf : ∀ c, c < 10 → pfOf4 f f r (S.F - r) (c / 5) + atomOf a x i j k (c % 5) = midV f a x i j k (c % 5) := by
    intro c hc
    rcases (by omega : c < 5 ∨ 5 ≤ c) with h | h
    · rw [show c / 5 = 0 by omega]; rfl
    · rw [show c / 5 = 1 by omega]; rfl
  refine ⟨(sp, ws), ?_, ?_⟩
  · unfold midFams
    exact List.mem_flatMap.mpr ⟨sp, hsp, List.mem_map.mpr ⟨ws, mem_prodL5 _ wsel (fun c hc => (wspec c hc).1), rfl⟩⟩
  intro st _ hst
  have hs : S.P (S.F - r) := S.reflect U.asym U.hr
  refine ⟨U.fr, U.hf, U.hf, U.hff, by simp, U.hr, hs, by omega, U.hpa, U.hri, U.no,
    fun z _ u h1 v h2 w h3 e1 e2 e3 => U.two _ _ _ _ _ _ _ (U.atom z (by omega)) e1 e2 e3,
    ⟨U.hrf, U.hrf⟩, hst, by simp [midT_len], fun c hc => ?_, fun c hc z hz => ?_,
    ⟨y, U.hy5, U.hy1, fun c hc z hz => ?_, fun u h e => .inl (U.stampY u h e)⟩,
    fun z1 z2 h1 h2 ne => U.four z1 z2 h1 h2 ne,
    by simp [wlen], fun c hc w hw => ?_, fun c hc hsc => ?_, fun c hc w hw hp _ z hz hwz lst hl hm => ?_⟩
  · rw [gt c hc]; exact U.mask_lt _ (Nat.mod_lt _ (by omega))
  · rw [gt c hc, pf c hc]; exact U.bit _ (Nat.mod_lt _ (by omega)) z hz
  · rw [gt c hc] at hz
    have hc5 : c % 5 < 5 := Nat.mod_lt _ (by omega)
    obtain ⟨hz5, hm⟩ := single_bits (U.mask_lt _ hc5) hz
    have hsg : S.Single (midV f a x i j k (c % 5)) (atomOf a x i j k z) := by
      intro t ht ut
      obtain ⟨z', hz', rfl⟩ := atomOf_surj U.fr ht
      have := (U.bit _ hc5 z' hz').mpr ut
      rw [hm, hasBit_bitOf z hz5 z' hz'] at this
      rw [beq_iff_eq.mp this]
    rcases U.single_cell _ hc5 _ hsg with ⟨_, e⟩ | ⟨e, _⟩
    · exact .inl (atomOf_inj U.fr hz5 (by omega) (show atomOf a x i j k z = atomOf a x i j k 1 from e))
    · exact .inr (atomOf_inj U.fr hz5 U.hy5 e)
  · rw [gw c hc] at hw; rw [pf c hc]; exact (wspec _ (Nat.mod_lt _ (by omega))).2.1 w hw
  · rw [hb10_dup sp sp32 c hc] at hsc
    have hc5 : c % 5 < 5 := Nat.mod_lt _ (by omega)
    obtain ⟨u', v', hs'⟩ := (hspc _ hc5).mp hsc
    have hfree := U.free_of_split hc5 hs'
    unfold freeB5 at hfree
    rw [Bool.and_eq_true] at hfree
    have hlt := U.mask_lt _ hc5
    obtain ⟨u, v, hp⟩ := pop2_pair hlt (Nat.eq_of_beq_eq_true hfree.1)
    obtain ⟨hu, hv, _, bits⟩ := pair_bits hlt hp
    have sb : ∀ z, z < 5 → (hasBit (getAtD (midT S a x i j k f) (c % 5) 0) z = true ↔ z = u' ∨ z = v') := by
      intro z hz
      rw [U.bit _ hc5 z hz]
      obtain ⟨hu', hv', _, uu', uv', sup', _⟩ := hs'
      constructor
      · intro wz
        rcases sup' _ (U.atom z hz) wz with e | e
        · exact .inl (atomOf_inj U.fr hz hu' e)
        · exact .inr (atomOf_inj U.fr hz hv' e)
      · rintro (rfl | rfl)
        · exact uu'
        · exact uv'
    have mu' := (bits u' hs'.1).mp ((sb u' hs'.1).mpr (.inl rfl))
    have mv' := (bits v' hs'.2.1).mp ((sb v' hs'.2.1).mpr (.inr rfl))
    rw [gt c hc, pf c hc]
    exact ⟨u, v, hp, fun lst hl => pure_among mu' mv' (hs'.2.2.2.2.2.2 lst hl)⟩
  · rw [gw c hc] at hw; rw [pf c hc] at hl; exact (wspec _ (Nat.mod_lt _ (by omega))).2.2 w hw hp z hz hwz lst hl hm

end
end P20.E138
