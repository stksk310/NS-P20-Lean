module

public import P20.LastCases.Choose138

@[expose] public section

/-!
# E138N MidBase138: the support table of a one-mark-one-edge mid colour (E99-M)

The mid colour `f = F/2` lies in the edge column `x` (row `a`, the neighbour `r` in row `i`) and
in the mark column `y` only.  Cell `c < 5` is `f + h_c`.  Its real support table lies in the
finite list `midTabs` (`MidSetup.inTabs`): cell `0` is `{x}`, the mark cell `b` is `{y}`, the
other cells have at least two letters, no two cells use each other, and two cells that do not
use each other are `(0, 2)` or two free cells (E91-R: then `f + h_g - h_l ∈ P`).
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

variable {S : NS}

structure MidSetup (S : NS) (a x i j k f r : Int) (y : Nat) : Prop where
  asym : S.AS
  fr : S.Frame a x i j k
  hf : S.P f
  hff : f + f = S.F
  hr : S.P r
  hpa : S.Entry f a x
  hri : S.Entry r i x
  hrf : r ≠ f
  two : ∀ z u h1 v h2 w h3, S.Atom z → S.Entry u h1 z → S.Entry v h2 z → S.Entry w h3 z →
    h1 = h2 ∨ h1 = h3 ∨ h2 = h3
  hy5 : y < 5
  hy1 : y ≠ 1
  cols : ∀ h z, S.Entry f h z → z = x ∨ z = atomOf a x i j k y
  stampY : ∀ u h, S.Entry u h (atomOf a x i j k y) → u = f
  markEx : ∃ h, S.Entry f h (atomOf a x i j k y)
  nc : S.NoCross
  no : ∀ y w, S.Atom y → S.Atom w → ¬ S.P (y - w)
  four : ∀ z1 z2, z1 < 5 → z2 < 5 → z1 ≠ z2 →
    (∃ g b, S.Entry g b (atomOf a x i j k z1)) ∨ (∃ g b, S.Entry g b (atomOf a x i j k z2))

/-- the bit mask of a set of letters -/
def maskB (b0 b1 b2 b3 b4 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0)

open Classical in
/-- the support mask of a value -/
noncomputable def uMask (S : NS) (a x i j k v : Int) : Nat :=
  maskB (decide (S.Uses v a)) (decide (S.Uses v x)) (decide (S.Uses v i)) (decide (S.Uses v j))
    (decide (S.Uses v k))

theorem maskB_lt (b0 b1 b2 b3 b4 : Bool) : maskB b0 b1 b2 b3 b4 < 32 := by
  revert b0 b1 b2 b3 b4; decide

theorem uMask_lt (a x i j k v : Int) : uMask S a x i j k v < 32 := maskB_lt _ _ _ _ _

theorem hasBit_uMask (a x i j k v : Int) (z : Nat) (hz : z < 5) :
    hasBit (uMask S a x i j k v) z = true ↔ S.Uses v (atomOf a x i j k z) := by
  unfold uMask maskB
  rw [hasBit_sum _ _ _ _ _ z hz]
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp [atomOf]

/-- the mid cell values -/
def midV (f a x i j k : Int) (c : Nat) : Int := f + atomOf a x i j k c

/-- the real table -/
noncomputable def midT (S : NS) (a x i j k f : Int) : List Nat :=
  (List.range 5).map fun c => uMask S a x i j k (midV f a x i j k c)

theorem getAtD_midT (a x i j k f : Int) (c : Nat) (hc : c < 5) :
    getAtD (midT S a x i j k f) c 0 = uMask S a x i j k (midV f a x i j k c) := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

section
variable {a x i j k f r : Int} {y : Nat} (U : MidSetup S a x i j k f r y)
include U

theorem MidSetup.atom (z : Nat) (hz : z < 5) : S.Atom (atomOf a x i j k z) := atomOf_atom U.fr z hz

theorem MidSetup.cell (c : Nat) (hc : c < 5) : S.mem (midV f a x i j k c) ∧ 0 < midV f a x i j k c := by
  have hh := U.atom c hc
  exact ⟨U.hf.1.2 _ hh.1 hh.2.1, by have := S.pfPositive U.hf.1; have := hh.2.1; unfold midV; omega⟩

theorem MidSetup.bit (c : Nat) (hc : c < 5) (z : Nat) (hz : z < 5) :
    hasBit (getAtD (midT S a x i j k f) c 0) z = true ↔ S.Uses (midV f a x i j k c) (atomOf a x i j k z) := by
  rw [getAtD_midT _ _ _ _ _ _ c hc]; exact hasBit_uMask _ _ _ _ _ _ z hz

theorem MidSetup.mask_lt (c : Nat) (hc : c < 5) : getAtD (midT S a x i j k f) c 0 < 32 := by
  rw [getAtD_midT _ _ _ _ _ _ c hc]; exact uMask_lt _ _ _ _ _ _

/-- E91-R for the mid colour -/
theorem MidSetup.not_both (g l : Nat) (hg : g < 5) (hl : l < 5) :
    ¬ (S.Uses (midV f a x i j k g) (atomOf a x i j k l) ∧ S.Uses (midV f a x i j k l) (atomOf a x i j k g)) :=
  (tri U.asym U.hf (show f + f = S.F from U.hff)).1

theorem MidSetup.vacP (g l : Nat) (hg : g < 5) (hl : l < 5)
    (n1 : ¬ S.Uses (midV f a x i j k g) (atomOf a x i j k l)) (n2 : ¬ S.Uses (midV f a x i j k l) (atomOf a x i j k g)) :
    S.P (midV f a x i j k g - atomOf a x i j k l) :=
  (tri U.asym U.hf (show f + f = S.F from U.hff)).2.1 n1 n2

/-- a cell with exactly the letters of a mask `m` -/
theorem MidSetup.mask_of (c : Nat) (hc : c < 5) {m : Nat} (hm : m < 32)
    (h : ∀ z, z < 5 → (hasBit m z = true ↔ S.Uses (midV f a x i j k c) (atomOf a x i j k z))) :
    getAtD (midT S a x i j k f) c 0 = m :=
  mask_eq _ (U.mask_lt c hc) _ hm (fun z hz => Bool.eq_iff_iff.mpr ((U.bit c hc z hz).trans (h z hz).symm))

theorem MidSetup.single_mask (c : Nat) (hc : c < 5) {z : Nat} (hz : z < 5)
    (hs : S.Single (midV f a x i j k c) (atomOf a x i j k z)) :
    getAtD (midT S a x i j k f) c 0 = bitOf z := by
  apply U.mask_of c hc (by rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with
    rfl | rfl | rfl | rfl | rfl <;> decide)
  intro z' hz'
  rw [hasBit_bitOf z hz z' hz', beq_iff_eq]
  constructor
  · rintro rfl; exact S.atSingle U.hf.1 (U.atom c hc) hs
  · intro u; exact (atomOf_inj U.fr hz' hz (hs _ (U.atom z' hz') u)).symm

theorem MidSetup.cell0 : getAtD (midT S a x i j k f) 0 0 = 2 :=
  U.single_mask 0 (by omega) (z := 1) (by omega) U.hpa.2.2

/-- the single cells: cell `0` with `x`, or a cell with `y` -/
theorem MidSetup.single_cell (c : Nat) (hc : c < 5) (z : Int) (hs : S.Single (midV f a x i j k c) z) :
    (c = 0 ∧ z = x) ∨ (z = atomOf a x i j k y ∧ c ≠ 0) := by
  have hh := U.atom c hc
  have use := S.atSingle U.hf.1 hh hs
  have ent : S.Entry f (atomOf a x i j k c) z := ⟨U.hf, hh, hs⟩
  rcases U.cols _ z ent with hzx | hzy
  · left
    rw [hzx] at ent
    have e := S.sameColumn U.fr.hx ent U.hpa
    have : atomOf a x i j k c = atomOf a x i j k 0 := by show atomOf a x i j k c = a; omega
    exact ⟨atomOf_inj U.fr hc (by omega) this, hzx⟩
  · right
    refine ⟨hzy, ?_⟩
    rintro rfl
    have := U.hpa.2.2 _ (U.atom y U.hy5) (by rw [← hzy]; exact use)
    exact U.hy1 (atomOf_inj U.fr U.hy5 (by omega) this)

/-- the mark cell -/
theorem MidSetup.markCell : ∃ b, b < 5 ∧ b ≠ 0 ∧ b ≠ y ∧
    S.Single (midV f a x i j k b) (atomOf a x i j k y) ∧
    getAtD (midT S a x i j k f) b 0 = bitOf y := by
  obtain ⟨h, e⟩ := U.markEx
  obtain ⟨b, hb, rfl⟩ := atomOf_surj U.fr e.2.1
  have hs : S.Single (midV f a x i j k b) (atomOf a x i j k y) := e.2.2
  rcases U.single_cell b hb _ hs with ⟨_, e1⟩ | ⟨_, h0⟩
  · exact absurd (atomOf_inj U.fr U.hy5 (by omega) (show atomOf a x i j k y = atomOf a x i j k 1 from e1)) U.hy1
  · refine ⟨b, hb, h0, fun h => ?_, hs, U.single_mask b hb U.hy5 hs⟩
    subst h
    exact S.noLoop U.hf.1 _ (S.atSingle U.hf.1 (U.atom _ hb) hs)

/-- a cell other than `0` and the mark cell has at least two letters, and not its own -/
theorem MidSetup.free {b : Nat} (hb : b < 5) (hsb : S.Single (midV f a x i j k b) (atomOf a x i j k y))
    (c : Nat) (hc : c < 5) (h0 : c ≠ 0) (hcb : c ≠ b) :
    hasBit (getAtD (midT S a x i j k f) c 0) c = false ∧ 2 ≤ maskPop (getAtD (midT S a x i j k f) c 0) := by
  have hlt := U.mask_lt c hc
  refine ⟨?_, ?_⟩
  · cases h : hasBit (getAtD (midT S a x i j k f) c 0) c
    · rfl
    · exact absurd ((U.bit c hc c hc).mp h) (S.noLoop U.hf.1 _)
  · have cm := U.cell c hc
    obtain ⟨t, ht, ut⟩ := S.anyUse cm.1 cm.2
    obtain ⟨z, hz, rfl⟩ := atomOf_surj U.fr ht
    have bz := (U.bit c hc z hz).mpr ut
    have p1 : 1 ≤ maskPop (getAtD (midT S a x i j k f) c 0) :=
      pop_pos _ hlt (fun h => by
        rw [h] at bz
        rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl <;> cases bz)
    apply Classical.byContradiction
    intro hn
    have hp : maskPop (getAtD (midT S a x i j k f) c 0) = 1 := by omega
    have e := pop_one _ hlt hp z hz bz
    have hs : S.Single (midV f a x i j k c) (atomOf a x i j k z) := by
      intro t' ht' ut'
      obtain ⟨z', hz', rfl⟩ := atomOf_surj U.fr ht'
      have := (U.bit c hc z' hz').mpr ut'
      rw [e, hasBit_bitOf z hz z' hz'] at this
      rw [beq_iff_eq.mp this]
    rcases U.single_cell c hc _ hs with ⟨h, _⟩ | ⟨ey, _⟩
    · exact h0 h
    · apply hcb
      have v := S.sameColumn (U.atom y U.hy5) (show S.Entry f (atomOf a x i j k c) (atomOf a x i j k y) from
        ⟨U.hf, U.atom c hc, ey ▸ hs⟩) (show S.Entry f (atomOf a x i j k b) (atomOf a x i j k y) from ⟨U.hf, U.atom b hb, hsb⟩)
      exact atomOf_inj U.fr hc hb (by omega)

/-- no two cells use each other -/
theorem MidSetup.no_double (g l : Nat) (hg : g < 5) (hl : l < 5) :
    ¬ (hasBit (getAtD (midT S a x i j k f) g 0) l = true ∧ hasBit (getAtD (midT S a x i j k f) l 0) g = true) :=
  fun ⟨h1, h2⟩ => U.not_both g l hg hl ⟨(U.bit g hg l hl).mp h1, (U.bit l hl g hg).mp h2⟩

/-- a vacancy at cell `0` is the pair `(0, 2)`; there is none at the mark cell -/
theorem MidSetup.vacancy {b : Nat} (hb : b < 5) (hsb : S.Single (midV f a x i j k b) (atomOf a x i j k y))
    (g l : Nat) (hg : g < 5) (hl : l < 5) (ne : g ≠ l)
    (n1 : hasBit (getAtD (midT S a x i j k f) g 0) l = false) (n2 : hasBit (getAtD (midT S a x i j k f) l 0) g = false) :
    (g = 0 ∧ l = 2) ∨ (g = 2 ∧ l = 0) ∨ (g ≠ 0 ∧ g ≠ b ∧ l ≠ 0 ∧ l ≠ b) := by
  have u1 : ¬ S.Uses (midV f a x i j k g) (atomOf a x i j k l) := fun h => by rw [(U.bit g hg l hl).mpr h] at n1; cases n1
  have u2 : ¬ S.Uses (midV f a x i j k l) (atomOf a x i j k g) := fun h => by rw [(U.bit l hl g hg).mpr h] at n2; cases n2
  have P1 := U.vacP g l hg hl u1 u2
  have P2 := U.vacP l g hl hg u2 u1
  have nd := U.fr.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  -- a vacancy at cell `c` single `z` puts the input `h_m` in column `z`
  have atCell : ∀ c m, c < 5 → m < 5 → ∀ z, S.Single (midV f a x i j k c) z →
      S.P (midV f a x i j k c - atomOf a x i j k m) →
      S.Entry (midV f a x i j k c - atomOf a x i j k m) (atomOf a x i j k m) z := by
    intro c m hc hm z hs hP
    exact ⟨hP, U.atom m hm, by rw [show midV f a x i j k c - atomOf a x i j k m + atomOf a x i j k m =
      midV f a x i j k c by omega]; exact hs⟩
  have at0 : ∀ m, m < 5 → m ≠ 0 → S.P (midV f a x i j k 0 - atomOf a x i j k m) → m = 2 := by
    intro m hm m0 hP
    have e := atCell 0 m (by omega) hm x U.hpa.2.2 hP
    rcases U.two _ _ _ _ _ _ _ U.fr.hx U.hpa U.hri e with h | h | h
    · exact absurd h nd.1.2.1
    · exact absurd (atomOf_inj U.fr (by omega) hm (show atomOf a x i j k 0 = atomOf a x i j k m from h)) (Ne.symm m0)
    · exact atomOf_inj U.fr hm (by omega) (show atomOf a x i j k m = atomOf a x i j k 2 from h.symm)
  have atB : ∀ m, m < 5 → m ≠ b → ¬ S.P (midV f a x i j k b - atomOf a x i j k m) := by
    intro m hm mb hP
    have e := atCell b m hb hm _ hsb hP
    have := U.stampY _ _ e
    unfold midV at this
    exact mb (atomOf_inj U.fr hm hb (by omega))
  by_cases g0 : g = 0
  · subst g0; left; exact ⟨rfl, at0 l hl (Ne.symm ne) P1⟩
  by_cases l0 : l = 0
  · subst l0; right; left; exact ⟨at0 g hg ne P2, rfl⟩
  by_cases gb : g = b
  · subst gb; exact absurd P1 (atB l hl (Ne.symm ne))
  by_cases lb : l = b
  · subst lb; exact absurd P2 (atB g hg ne)
  exact .inr (.inr ⟨g0, gb, l0, lb⟩)

/-- the pair `(0, 2)` is a vacancy -/
theorem MidSetup.vac02 :
    hasBit (getAtD (midT S a x i j k f) 0 0) 2 = false ∧ hasBit (getAtD (midT S a x i j k f) 2 0) 0 = false := by
  rw [U.cell0]
  refine ⟨by decide, ?_⟩
  cases h : hasBit (getAtD (midT S a x i j k f) 2 0) 0
  · rfl
  · exfalso
    have u := (U.bit 2 (by omega) 0 (by omega)).mp h
    have hs : S.P (S.F - r) := S.reflect U.asym U.hr
    have er := S.sameColumn U.fr.hx U.hpa U.hri
    unfold Uses midV at u
    rw [show f + atomOf a x i j k 2 - atomOf a x i j k 0 = S.F - r by
      show f + i - a = S.F - r; have := U.hff; omega] at u
    exact hs.1.1 u

end

/-! ## the finite list of tables -/

theorem beqF {m n : Nat} (h : m ≠ n) : Nat.beq m n = false := by
  cases e : Nat.beq m n
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

def midOK (b y : Nat) (T : List Nat) : Bool :=
  Nat.beq (getAtD T 0 0) 2 && Nat.beq (getAtD T b 0) (bitOf y) &&
  (List.range 5).all (fun c => Nat.beq c 0 || Nat.beq c b ||
    (!hasBit (getAtD T c 0) c && Nat.ble 2 (maskPop (getAtD T c 0)))) &&
  (List.range 5).all (fun g => (List.range 5).all (fun l => Nat.beq g l ||
    (!(hasBit (getAtD T g 0) l && hasBit (getAtD T l 0) g) &&
     (hasBit (getAtD T g 0) l || hasBit (getAtD T l 0) g ||
      (Nat.beq g 0 && Nat.beq l 2) || (Nat.beq g 2 && Nat.beq l 0) ||
      (!Nat.beq g 0 && !Nat.beq g b && !Nat.beq l 0 && !Nat.beq l b))))) &&
  !hasBit (getAtD T 2 0) 0

def freeM (c : Nat) : List Nat := (List.range 32).filter (fun m => !hasBit m c && Nat.ble 2 (maskPop m))

/-- a free cell uses `0` iff it is `3` or `4`, and uses the mark cell unless it is `y` -/
def locB (b y c m : Nat) : Bool := (hasBit m 0 == Nat.ble 3 c) && (hasBit m b == !Nat.beq c y)

def cellOpts (b y c : Nat) : List Nat :=
  if Nat.beq c 0 then [2] else if Nat.beq c b then [bitOf y] else (freeM c).filter (locB b y c)

def midRoots : List (Nat × Nat) :=
  [(1,0),(1,2),(1,3),(1,4),(2,0),(2,3),(2,4),(3,0),(3,2),(3,4),(4,0),(4,2),(4,3)]

def midTabs : List (List Nat) :=
  midRoots.flatMap fun r => (prodL ((List.range 5).map (cellOpts r.1 r.2))).filter (midOK r.1 r.2)

theorem mem_prodL5 {α : Type} (f : Nat → List α) (g : Nat → α) (h : ∀ c, c < 5 → g c ∈ f c) :
    (List.range 5).map g ∈ prodL ((List.range 5).map f) := by
  rw [List.range_eq_range']
  exact mem_prodL_range' f g 5 0 (fun c _ h2 => h c (by omega))

theorem midT_eq (a x i j k f : Int) :
    midT S a x i j k f = (List.range 5).map (fun c => getAtD (midT S a x i j k f) c 0) := by
  unfold midT; rfl

theorem mem_freeM {m c : Nat} (hm : m < 32) (h1 : hasBit m c = false) (h2 : 2 ≤ maskPop m) : m ∈ freeM c := by
  unfold freeM
  rw [List.mem_filter]
  refine ⟨List.mem_range.mpr hm, ?_⟩
  rw [h1, Nat.ble_eq_true_of_le h2]; rfl

section
variable {a x i j k f r : Int} {y : Nat} (U : MidSetup S a x i j k f r y)
include U

theorem MidSetup.loc {b : Nat} (hb : b < 5) (hsb : S.Single (midV f a x i j k b) (atomOf a x i j k y))
    (hmb : getAtD (midT S a x i j k f) b 0 = bitOf y) (b0 : b ≠ 0) (c : Nat) (hc : c < 5) (c0 : c ≠ 0) (cb : c ≠ b) :
    locB b y c (getAtD (midT S a x i j k f) c 0) = true := by
  have z0 := U.cell0
  have b2 : ∀ l, l < 5 → hasBit 2 l = (l == 1) := by decide
  unfold locB
  rw [Bool.and_eq_true]
  constructor
  · rw [beq_iff_eq]
    have nd := U.no_double 0 c (by omega) hc
    have v := U.vacancy hb hsb 0 c (by omega) hc (Ne.symm c0)
    rw [z0, b2 c hc] at nd v
    rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl
    · cases h : hasBit (getAtD (midT S a x i j k f) 1 0) 0
      · rfl
      · exact absurd ⟨rfl, h⟩ nd
    · exact U.vac02.2
    · cases h : hasBit (getAtD (midT S a x i j k f) 3 0) 0
      · rcases v rfl h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · rfl
    · cases h : hasBit (getAtD (midT S a x i j k f) 4 0) 0
      · rcases v rfl h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · rfl
  · rw [beq_iff_eq]
    have nd := U.no_double b c hb hc
    have v := U.vacancy hb hsb b c hb hc (Ne.symm cb)
    rw [hmb, hasBit_bitOf y U.hy5 c hc] at nd v
    by_cases cy : c = y
    · subst cy
      cases h : hasBit (getAtD (midT S a x i j k f) c 0) b
      · simp [beqT (rfl : c = c)]
      · exact absurd ⟨by simp, h⟩ nd
    · rw [beqF cy]
      cases h : hasBit (getAtD (midT S a x i j k f) c 0) b
      · rcases v (by simp; omega) h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
        · exact absurd h b0
        · exact absurd h c0
        · exact absurd rfl h
      · rfl

/-- **E99-M tables.** The real table of a one-mark-one-edge mid colour is in `midTabs`. -/
theorem MidSetup.inTabs : midT S a x i j k f ∈ midTabs := by
  obtain ⟨b, hb, b0, by', hsb, hmb⟩ := U.markCell
  have hy5 := U.hy5; have hy1 := U.hy1
  have hroot : (b, y) ∈ midRoots := by
    unfold midRoots
    rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 4) with rfl | rfl | rfl | rfl <;> simp_all
  unfold midTabs
  refine List.mem_flatMap.mpr ⟨(b, y), hroot, List.mem_filter.mpr ⟨?_, ?_⟩⟩
  · rw [midT_eq]
    apply mem_prodL5
    intro c hc
    unfold cellOpts
    by_cases c0 : c = 0
    · subst c0; rw [U.cell0]; simp
    · rw [show Nat.beq c 0 = false from beqF c0]
      by_cases cb : c = b
      · subst cb; rw [hmb]; simp
      · rw [show Nat.beq c b = false from beqF cb]
        simp only [Bool.false_eq_true, if_false]
        obtain ⟨h1, h2⟩ := U.free hb hsb c hc c0 cb
        exact List.mem_filter.mpr ⟨mem_freeM (U.mask_lt c hc) h1 h2, U.loc hb hsb hmb b0 c hc c0 cb⟩
  · unfold midOK
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨beqT U.cell0, beqT hmb⟩, ?_⟩, ?_⟩, ?_⟩
    · apply List.all_eq_true.mpr
      intro c hc
      have hc := List.mem_range.mp hc
      by_cases c0 : c = 0
      · subst c0; rfl
      by_cases cb : c = b
      · subst cb; simp [beqT (rfl : c = c)]
      obtain ⟨h1, h2⟩ := U.free hb hsb c hc c0 cb
      rw [beqF c0, beqF cb, h1, Nat.ble_eq_true_of_le h2]; rfl
    · apply List.all_eq_true.mpr
      intro g hg
      apply List.all_eq_true.mpr
      intro l hl
      have hg := List.mem_range.mp hg; have hl := List.mem_range.mp hl
      by_cases gl : g = l
      · subst gl; simp [beqT (rfl : g = g)]
      rw [beqF gl, Bool.false_or, Bool.and_eq_true]
      have nd := U.no_double g l hg hl
      refine ⟨?_, ?_⟩
      · cases h1 : hasBit (getAtD (midT S a x i j k f) g 0) l <;>
        cases h2 : hasBit (getAtD (midT S a x i j k f) l 0) g
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨h1, h2⟩ nd
      · cases h1 : hasBit (getAtD (midT S a x i j k f) g 0) l
        · cases h2 : hasBit (getAtD (midT S a x i j k f) l 0) g
          · rcases U.vacancy hb hsb g l hg hl gl h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨g0, gb, l0, lb⟩
            · rfl
            · rfl
            · rw [beqF g0, beqF gb, beqF l0, beqF lb]; simp
          · simp
        · simp
    · rw [U.vac02.2]; rfl

end
end P20.E138
