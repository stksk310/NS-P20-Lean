module

public import P20.LastCases.Swap138

@[expose] public section

/-!
# E138N Single138: a one-mark-one-edge colour is refuted or is a survivor

Given grouped certificates `g` (all checked) and survivor families `sv`, and the per-root
coverage check `rootOK g sv`, every one-mark-one-edge colour is either contradictory, or its
real family (in the frame `a x i j k` or `a x i k j`) is a survivor: a family of `sv`, or a
family whose certificate needs `r ≠ s` while `r = s`.
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

abbrev SKey := List Nat × Nat × List (List Nat)

def coveredB (g : List Group) (sv : List SKey) (T : List Nat) : Bool :=
  (famsOf T).all (fun f => (lookupS g T f.1 f.2).isSome || sv.contains (T, f.1, f.2))

def boundsB (T : List Nat) : Bool :=
  (List.range 10).all (fun c => Nat.ble 1 (maskPop (getAtD T c 0)) && Nat.ble (maskPop (getAtD T c 0)) 3)

def rootOK (g : List Group) (sv : List SKey) (r : Root) : Bool :=
  (runRoot r).all (fun os => boundsB (tabOf os) && (coveredB g sv (tabOf os) || coveredB g sv (swapT (tabOf os))))

def AllRootsOK (g : List Group) (sv : List SKey) : Prop :=
  ∀ y ∈ [0, 2, 3, 4], ∀ ms ∈ markSets y, rootOK g sv (rootOf y ms) = true

theorem boundsB_iff {T : List Nat} (h : boundsB T = true) (c : Nat) (hc : c < 10) :
    1 ≤ maskPop (getAtD T c 0) ∧ maskPop (getAtD T c 0) ≤ 3 := by
  unfold boundsB at h
  have := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  simp only [Bool.and_eq_true, Nat.ble_eq] at this
  exact this

/-- the survivor output in one frame -/
def SurvIn (S : NS) (g : List Group) (sv : List SKey) (a x i j k p q r s : Int) : Prop :=
  ∃ os : List Out, os.Perm (outs (realO (S := S) p q a x i j k) allC) ∧ boundsB (tabOf os) = true ∧
    ∃ f ∈ famsOf (tabOf os), RealFam S p q a x i j k (tabOf os) f.1 f.2 ∧
      ((lookupS g (tabOf os) f.1 f.2 = some 2 ∧ r = s) ∨ (tabOf os, f.1, f.2) ∈ sv)

section
variable {S : NS} {a x i j k p q r s : Int} {y : Nat} (U : Setup S a x i j k p q r s y)
include U

theorem Setup.stamp {os : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC)) :
    ∃ y, y < 5 ∧ y ≠ 1 ∧
      (∀ c, c < 10 → ∀ z, maskSingle (getAtD (tabOf os) c 0) = some z → z = 1 ∨ z = y) ∧
      (∀ u h, S.Entry u h (atomOf a x i j k y) → u = p ∨ u = q) := by
  refine ⟨y, U.hy5, U.hy1, fun c hc z hz => ?_, U.stampY⟩
  obtain ⟨hz5, hsg⟩ := U.single_of_mask hos hc hz
  rcases U.single_cell c hc _ hsg with ⟨_, e⟩ | ⟨e, _⟩
  · exact .inl (atomOf_inj U.fr hz5 (by omega) (show atomOf a x i j k z = atomOf a x i j k 1 from e))
  · exact .inr (atomOf_inj U.fr hz5 U.hy5 e)

/-- refute with a certificate, or record the survivor -/
theorem Setup.fromCovered {g : List Group} {sv : List SKey} (hg : groupOK false g = true)
    (hno : ∀ y w, S.Atom y → S.Atom w → ¬ S.P (y - w))
    (hfour : ∀ t1 t2, S.Atom t1 → S.Atom t2 → t1 ≠ t2 → (∃ g b, S.Entry g b t1) ∨ (∃ g b, S.Entry g b t2))
    {os : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC))
    (hb : boundsB (tabOf os) = true) (hcov : coveredB g sv (tabOf os) = true) :
    SurvIn S g sv a x i j k p q r s := by
  obtain ⟨f, hf, R⟩ := U.realFam hos (boundsB_iff hb)
  have hc := List.all_eq_true.mp hcov f hf
  simp only [Bool.or_eq_true] at hc
  by_cases hsv : (tabOf os, f.1, f.2) ∈ sv
  · exact ⟨os, hos, hb, f, hf, R, .inr hsv⟩
  · have hl : (lookupS g (tabOf os) f.1 f.2).isSome = true := by
      rcases hc with h | h
      · exact h
      · exact absurd (List.mem_of_elem_eq_true h) hsv
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hl
    by_cases surv : st = 2 ∧ r = s
    · exact ⟨os, hos, hb, f, hf, R, .inl ⟨by rw [hst, surv.1], surv.2⟩⟩
    · exfalso
      obtain ⟨steps, hchk⟩ := lookupS_sound hg hst
      have hs : S.P s := by
        have := S.reflect U.asym U.hr; rw [show S.F - r = s by have := U.hrs; omega] at this; exact this
      have Rz : SingleRealized S a x i j k p q r s (tabOf os) f.1 f.2 st false := by
        refine ⟨U.fr, U.hp, U.hq, U.hpq, by simpa using U.hne, U.hr, hs, U.hrs, U.hpa, U.hri, hno,
          fun z _ u h1 v h2 w h3 e1 e2 e3 => U.two _ _ _ _ _ _ _ (U.atom z (by omega)) e1 e2 e3,
          ⟨U.hrp, U.hrq⟩, fun h2 hrs => surv ⟨h2, hrs⟩, by simp [tabOf],
          fun c hc => mask_lt os c hc, fun c hc z hz => U.tab_exact hos c hc z hz, U.stamp hos,
          fun z1 z2 h1 h2 ne => hfour _ _ (U.atom z1 h1) (U.atom z2 h2)
            (fun e => ne (atomOf_inj U.fr h1 h2 e)),
          R.len, fun c hc w hw => ?_, fun c hc hs => ?_, fun c hc w hw hp _ z hz hwz lst hl hm => ?_⟩
        · rw [pf_cell p q r s a x i j k c hc]; exact R.real c hc w hw
        · rw [pf_cell p q r s a x i j k c hc]; exact R.split c hc hs
        · rw [pf_cell p q r s a x i j k c hc] at hl; exact R.pure c hc w hw hp z hz hwz lst hl hm
      exact checkSingleCase_sound Rz hchk

/-- **one-mark-one-edge colours**: refuted, or a survivor in one of the two frames -/
theorem Setup.single {g : List Group} {sv : List SKey} (hg : groupOK false g = true) (hR : AllRootsOK g sv)
    (hno : ∀ y w, S.Atom y → S.Atom w → ¬ S.P (y - w))
    (hfour : ∀ t1 t2, S.Atom t1 → S.Atom t2 → t1 ≠ t2 → (∃ g b, S.Entry g b t1) ∨ (∃ g b, S.Entry g b t2)) :
    SurvIn S g sv a x i j k p q r s ∨ SurvIn S g sv a x i k j p q r s := by
  have hy : ∀ {y'}, y' < 5 → y' ≠ 1 → y' ∈ [0, 2, 3, 4] := by
    intro y' h1 h2
    rcases (by omega : y' = 0 ∨ y' = 2 ∨ y' = 3 ∨ y' = 4) with h | h | h | h <;> simp [h]
  obtain ⟨ms, hms, _, hin⟩ := U.inRoot
  have hos : ((outs (realO (S := S) p q a x i j k) (ordOf (mkFz y ms))).reverse).Perm
      (outs (realO (S := S) p q a x i j k) allC) :=
    (List.reverse_perm _).trans ((ordOf_perm _).map _)
  have hok := List.all_eq_true.mp (hR y (hy U.hy5 U.hy1) ms hms) _ hin
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨hb, hc | hc⟩ := hok
  · exact .inl (U.fromCovered hg hno hfour hos hb hc)
  · -- the swapped frame
    have U' := U.swap
    obtain ⟨ms', hms', _, hin'⟩ := U'.inRoot
    have hos' : ((outs (realO (S := S) p q a x i k j) (ordOf (mkFz (sw y) ms'))).reverse).Perm
        (outs (realO (S := S) p q a x i k j) allC) :=
      (List.reverse_perm _).trans ((ordOf_perm _).map _)
    have hok' := List.all_eq_true.mp (hR (sw y) (hy U'.hy5 U'.hy1) ms' hms') _ hin'
    simp only [Bool.and_eq_true] at hok'
    have e := U.swap_tab hos hos'
    rw [← e] at hc
    exact .inr (U'.fromCovered hg hno hfour hos' hok'.1 hc)

end
end P20.E138
