module

public import P20.LastCases.Bounds138
public import P20.Certificates.Index.Surv138

@[expose] public section

/-!
# E138N NNPair138: two thin colours in the pair stage
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 0

variable {S : NS}

theorem perm_of_list : ∀ l0 < 5, ∀ l1 < 5, ∀ l2 < 5, ∀ l3 < 5, ∀ l4 < 5,
    [l0, l1, l2, l3, l4].Nodup → [l0, l1, l2, l3, l4] ∈ perms120 := by decide +kernel

/-- two frames of the same five atoms differ by a permutation -/
theorem frames_perm {a x i j k a' x' i' j' k' : Int} (fr : S.Frame a x i j k) (fr' : S.Frame a' x' i' j' k') :
    ∃ pm ∈ perms120, ∀ z < 5, atomOf a' x' i' j' k' z = atomOf a x i j k (getAtD pm z 9) := by
  have ix : ∀ z < 5, ∃ w, w < 5 ∧ atomOf a x i j k w = atomOf a' x' i' j' k' z :=
    fun z hz => atomOf_surj fr (atomOf_atom fr' z hz)
  obtain ⟨w0, h0, e0⟩ := ix 0 (by omega)
  obtain ⟨w1, h1, e1⟩ := ix 1 (by omega)
  obtain ⟨w2, h2, e2⟩ := ix 2 (by omega)
  obtain ⟨w3, h3, e3⟩ := ix 3 (by omega)
  obtain ⟨w4, h4, e4⟩ := ix 4 (by omega)
  have ne : ∀ {u v z z' : Nat}, u < 5 → v < 5 → z < 5 → z' < 5 → z ≠ z' →
      atomOf a x i j k u = atomOf a' x' i' j' k' z → atomOf a x i j k v = atomOf a' x' i' j' k' z' → u ≠ v := by
    intro u v z z' hu hv hz hz' n eu ev e
    subst e
    exact n (atomOf_inj fr' hz hz' (eu.symm.trans ev))
  refine ⟨[w0, w1, w2, w3, w4], perm_of_list w0 h0 w1 h1 w2 h2 w3 h3 w4 h4 ?_, fun z hz => ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨ne h0 h1 (by omega) (by omega) (by omega) e0 e1, ne h0 h2 (by omega) (by omega) (by omega) e0 e2,
      ne h0 h3 (by omega) (by omega) (by omega) e0 e3, ne h0 h4 (by omega) (by omega) (by omega) e0 e4⟩,
      ⟨ne h1 h2 (by omega) (by omega) (by omega) e1 e2, ne h1 h3 (by omega) (by omega) (by omega) e1 e3,
      ne h1 h4 (by omega) (by omega) (by omega) e1 e4⟩,
      ⟨ne h2 h3 (by omega) (by omega) (by omega) e2 e3, ne h2 h4 (by omega) (by omega) (by omega) e2 e4⟩,
      ne h3 h4 (by omega) (by omega) (by omega) e3 e4, fun h => h⟩
  · rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
    · exact e3.symm
    · exact e4.symm

theorem survU : ∀ e ∈ survO, ∀ c < 10, wordsUnion (getAtD e.2.2 c []) = getAtD e.1 c 0 := by decide +kernel

theorem survS : ∀ e ∈ survO, ∀ c < 10, 2 ≤ (getAtD e.2.2 c []).length →
    maskPop (wordsUnion (getAtD e.2.2 c [])) = 2 →
    ∀ z < 5, hasBit (wordsUnion (getAtD e.2.2 c [])) z = true → bitOf z ∈ getAtD e.2.2 c [] := by
  decide +kernel

section
variable {a x i j k p q r s : Int} {y : Nat} (U : Setup S a x i j k p q r s y)
include U

/-- a survivor is a realized family (stage 1): of `sv`, or one whose certificate needs `r ≠ s` -/
theorem Setup.survReal {G : List Group} {sv : List SKey}
    (hno : ∀ y w, S.Atom y → S.Atom w → ¬ S.P (y - w))
    (hfour : ∀ t1 t2, S.Atom t1 → S.Atom t2 → t1 ≠ t2 → (∃ g b, S.Entry g b t1) ∨ (∃ g b, S.Entry g b t2))
    (hS : SurvIn S G sv a x i j k p q r s) :
    ∃ e : SKey, (e ∈ sv ∨ (lookupS G e.1 e.2.1 e.2.2 = some 2 ∧ r = s)) ∧ SingleRealized S a x i j k p q r s e.1 e.2.1 e.2.2 1 false := by
  obtain ⟨os, hos, hb, f, hf, R, hc⟩ := hS
  refine ⟨(tabOf os, f.1, f.2), hc.symm, ?_⟩
  have hs : S.P s := by
    have := S.reflect U.asym U.hr; rw [show S.F - r = s by have := U.hrs; omega] at this; exact this
  refine ⟨U.fr, U.hp, U.hq, U.hpq, by simpa using U.hne, U.hr, hs, U.hrs, U.hpa, U.hri, hno,
    fun z _ u h1 v h2 w h3 e1 e2 e3 => U.two _ _ _ _ _ _ _ (U.atom z (by omega)) e1 e2 e3,
    ⟨U.hrp, U.hrq⟩, fun h => by omega, by simp [tabOf],
    fun c hc => mask_lt os c hc, fun c hc z hz => U.tab_exact hos c hc z hz, U.stamp hos,
    fun z1 z2 h1 h2 ne => hfour _ _ (U.atom z1 h1) (U.atom z2 h2)
      (fun e => ne (atomOf_inj U.fr h1 h2 e)),
    R.len, fun c hc w hw => ?_, fun c hc hs => ?_, fun c hc w hw hp _ z hz hwz lst hl hm => ?_⟩
  · rw [pf_cell p q r s a x i j k c hc]; exact R.real c hc w hw
  · rw [pf_cell p q r s a x i j k c hc]; exact R.split c hc hs
  · rw [pf_cell p q r s a x i j k c hc] at hl; exact R.pure c hc w hw hp z hz hwz lst hl hm

/-- a survivor with a non-midpoint neighbour is a realized `survO` family -/
theorem Setup.survSR {G : List Group} (hrs : r ≠ s)
    (hno : ∀ y w, S.Atom y → S.Atom w → ¬ S.P (y - w))
    (hfour : ∀ t1 t2, S.Atom t1 → S.Atom t2 → t1 ≠ t2 → (∃ g b, S.Entry g b t1) ∨ (∃ g b, S.Entry g b t2))
    (hS : SurvIn S G survO a x i j k p q r s) :
    ∃ e ∈ survO, SingleRealized S a x i j k p q r s e.1 e.2.1 e.2.2 1 false := by
  obtain ⟨e, h | ⟨_, h⟩, R⟩ := U.survReal hno hfour hS
  · exact ⟨e, h, R⟩
  · exact absurd h hrs

end

/-- single letters of a table -/
def singlesL (t : List Nat) : List Nat := (List.range 10).filterMap fun c => maskSingle (getAtD t c 0)

/-- B's single letters (moved to A's frame) never meet A's single letters -/
def diffOK (tA tB : List Nat) (pm : List Nat) : Bool :=
  (singlesL tA).all fun u => (singlesL tB).all fun v => getAtD pm v 9 != u

theorem mem_singlesL {t : List Nat} {u : Nat} (h : u ∈ singlesL t) : ∃ c < 10, maskSingle (getAtD t c 0) = some u := by
  obtain ⟨c, hc, e⟩ := List.mem_filterMap.mp h
  exact ⟨c, List.mem_range.mp hc, e⟩

def samePerms : List (List Nat) := [[2, 1, 0, 3, 4], [2, 1, 0, 4, 3]]

/-- the pair cases to certify -/
def pairCond (tA tB : List Nat) (wA wB : List (List Nat)) (pm : List Nat) : Bool :=
  samePerms.contains pm || (getAtD pm 1 9 != 1 && diffOK tA tB pm && bndOK wA wB pm)

theorem _root_.P20.NS.SingleRealized.entry_of_single {a x i j k p q r s : Int} {tab : List Nat} {sp : Nat}
    {ws : List (List Nat)} {st : Nat} {mid : Bool}
    (R : SingleRealized S a x i j k p q r s tab sp ws st mid) {c z : Nat} (hc : c < 10)
    (hsg : maskSingle (getAtD tab c 0) = some z) :
    z < 5 ∧ S.Entry (pfOf4 p q r s (c / 5)) (atomOf a x i j k (c % 5)) (atomOf a x i j k z) := by
  obtain ⟨hz, htz, hall⟩ := maskSingle_some hsg
  refine ⟨hz, R.pfP (c / 5), atomOf_atom R.fr (c % 5) (by omega), ?_⟩
  intro t ht hut
  obtain ⟨w, hw, rfl⟩ := atomOf_surj R.fr ht
  have hb := (R.htabExact c hc w hw).mpr hut
  have := (hall w hw).mp hb; subst this; rfl

theorem pf4_pq (p q r s : Int) {c : Nat} (hc : c < 10) : pfOf4 p q r s (c / 5) = p ∨ pfOf4 p q r s (c / 5) = q := by
  rcases (by omega : c / 5 = 0 ∨ c / 5 = 1) with h | h <;> rw [h]
  · exact .inl rfl
  · exact .inr rfl

/-- a single letter of a realized `Setup` table is the edge or the mark -/
theorem single_col {a x i j k p q r s : Int} {y : Nat} (U : Setup S a x i j k p q r s y)
    {tab : List Nat} {sp : Nat} {ws : List (List Nat)} {st : Nat} {mid : Bool}
    (R : SingleRealized S a x i j k p q r s tab sp ws st mid) {c z : Nat} (hc : c < 10)
    (hsg : maskSingle (getAtD tab c 0) = some z) :
    atomOf a x i j k z = x ∨ atomOf a x i j k z = atomOf a x i j k y := by
  obtain ⟨_, e⟩ := R.entry_of_single hc hsg
  rcases pf4_pq p q r s hc with h | h <;> rw [h] at e
  · exact U.cols _ _ (.inl e)
  · exact U.cols _ _ (.inr e)

/-- frames with the edge rows exchanged differ by one of `samePerms` -/
theorem frame_same {a x i j k j' k' : Int} (fA : S.Frame a x i j k) (fB : S.Frame i x a j' k') :
    ∃ pm ∈ samePerms, ∀ z < 5, atomOf i x a j' k' z = atomOf a x i j k (getAtD pm z 9) := by
  have jj : j' = j ∨ j' = k := by
    rcases fA.gen j' fB.hj with e | e | e | e | e
    · exact absurd e (fun e => by have := atomOf_inj fB (z1 := 3) (z2 := 0) (by omega) (by omega) e; omega)
    · exact absurd e (fun e => by have := atomOf_inj fB (z1 := 3) (z2 := 2) (by omega) (by omega) e; omega)
    · exact absurd e (fun e => by have := atomOf_inj fB (z1 := 3) (z2 := 1) (by omega) (by omega) e; omega)
    · exact .inl e
    · exact .inr e
  have kk : k' = j ∨ k' = k := by
    rcases fA.gen k' fB.hk with e | e | e | e | e
    · exact absurd e (fun e => by have := atomOf_inj fB (z1 := 4) (z2 := 0) (by omega) (by omega) e; omega)
    · exact absurd e (fun e => by have := atomOf_inj fB (z1 := 4) (z2 := 2) (by omega) (by omega) e; omega)
    · exact absurd e (fun e => by have := atomOf_inj fB (z1 := 4) (z2 := 1) (by omega) (by omega) e; omega)
    · exact .inl e
    · exact .inr e
  have njk : j' ≠ k' := fun e => by have := atomOf_inj fB (z1 := 3) (z2 := 4) (by omega) (by omega) e; omega
  rcases jj with rfl | rfl <;> rcases kk with rfl | rfl
  · exact absurd rfl njk
  · exact ⟨[2, 1, 0, 3, 4], by simp [samePerms], fun z hz => by
      rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl⟩
  · exact ⟨[2, 1, 0, 4, 3], by simp [samePerms], fun z hz => by
      rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl⟩
  · exact absurd rfl njk

section
variable {a x i j k p q r s a' x' i' j' k' p' q' r' s' : Int} {y y' : Nat}
  (UA : Setup S a x i j k p q r s y) (UB : Setup S a' x' i' j' k' p' q' r' s' y')
include UA UB

/-- **same edge**: the second colour's frame is forced -/
theorem same_frame (hx : x' = x) (n1 : p' ≠ p) (n2 : p' ≠ q) :
    p' = r ∧ ∃ pm ∈ samePerms, ∀ z < 5, atomOf a' x' i' j' k' z = atomOf a x i j k (getAtD pm z 9) := by
  subst hx
  have fA := UA.fr; have fB := UB.fr
  have nai : a ≠ i := fun e => by have := atomOf_inj fA (z1 := 0) (z2 := 2) (by omega) (by omega) e; omega
  have nai' : a' ≠ i' := fun e => by have := atomOf_inj fB (z1 := 0) (z2 := 2) (by omega) (by omega) e; omega
  have xa := fA.hx
  have h1 := UA.two _ _ _ _ _ _ _ xa UA.hpa UA.hri UB.hpa
  have e1 := S.sameColumn xa UA.hpa UB.hpa
  have e2 := S.sameColumn xa UA.hri UB.hpa
  have ha' : a' = i := by
    rcases h1 with h | h | h
    · exact absurd h nai
    · exact absurd (by omega) n1
    · exact h.symm
  have hp' : p' = r := by omega
  subst ha'
  have h2 := UA.two _ _ _ _ _ _ _ xa UA.hpa UB.hpa UB.hri
  have hi' : i' = a := by
    rcases h2 with h | h | h
    · exact absurd h nai
    · exact h.symm
    · exact absurd h nai'
  subst hi'
  refine ⟨hp', ?_⟩
  exact frame_same fA fB

/-- **different edges**: the permutation meets `pairCond` -/
theorem diff_cond {tabA tabB : List Nat} {spA spB : Nat} {wA wB : List (List Nat)} {pm : List Nat}
    (RA : SingleRealized S a x i j k p q r s tabA spA wA 1 false)
    (RB : SingleRealized S a' x' i' j' k' p' q' r' s' tabB spB wB 1 false)
    (hpm : pm ∈ perms120)
    (hfr : ∀ z < 5, atomOf a' x' i' j' k' z = atomOf a x i j k (getAtD pm z 9))
    (hx : x' ≠ x) (n1 : p' ≠ p) (n2 : p' ≠ q) :
    getAtD pm 1 9 ≠ 1 ∧ diffOK tabA tabB pm = true := by
  have inv := perm_inv pm hpm
  have hpq := UA.hpq; have hpq' := UB.hpq
  refine ⟨fun e => hx (by have := hfr 1 (by omega); rw [e] at this; exact this), ?_⟩
  unfold diffOK
  simp only [List.all_eq_true]
  intro u hu v hv
  apply bne_iff_ne.mpr
  intro hvu
  obtain ⟨c, hc, hsu⟩ := mem_singlesL hu
  obtain ⟨d, hd, hsv⟩ := mem_singlesL hv
  have cA := single_col UA RA hc hsu
  have cB := single_col UB RB hd hsv
  have hv5 := (maskSingle_some hsv).1
  rw [hfr _ hv5, hvu, hfr y' UB.hy5] at cB
  rcases cA with eA | eA <;> rcases cB with eB | eB
  · exact hx (eB.symm.trans eA)
  · rw [eA] at eB
    have e := UB.stampY _ _ (by rw [hfr y' UB.hy5, ← eB]; exact UA.hpa)
    rcases e with e | e <;> omega
  · have e := UA.stampY _ _ (by rw [← eA, eB]; exact UB.hpa)
    rcases e with e | e <;> omega
  · obtain ⟨h, e⟩ := UA.markEx
    rcases e with e | e
    · have := UB.stampY _ _ (by rw [hfr y' UB.hy5, ← eB, eA]; exact e)
      rcases this with e | e <;> omega
    · have := UB.stampY _ _ (by rw [hfr y' UB.hy5, ← eB, eA]; exact e)
      rcases this with e | e <;> omega

end
end P20.E138
