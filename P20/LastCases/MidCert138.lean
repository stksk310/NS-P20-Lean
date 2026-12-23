module

public import P20.LastCases.MidReal138
public import P20.LastCases.Cert138
public import P20.LastCases.Swap138
public import P20.Certificates.Index.MidSurv138

@[expose] public section

/-!
# E138N MidCert138: the finite check of the mid colour, and its open families

Every family of `midFams T`, `T ∈ midTabs`, has a stage-2 certificate or lies in `midOpen`; after a
swap of `j` and `k` an open family is one of the 17 in `midReps`.
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

def midGroupOK (g : List Group) : Bool :=
  g.all fun e => e.2.all fun c =>
    checkSingleCase (e.1 ++ e.1) (dupSp c.1) (c.2.1 ++ c.2.1) c.2.2.1 true c.2.2.2 && c.2.2.1 != 0

theorem midGroupOK_append (g h : List Group) :
    midGroupOK (g ++ h) = (midGroupOK g && midGroupOK h) := by
  unfold midGroupOK; exact List.all_append

/-- every mid family is certified in a stage that is available, or open -/
def MidCov : Prop :=
  ∀ T ∈ midTabs, ∀ f ∈ midFams T,
    (∃ st steps, st ≠ 0 ∧ checkSingleCase (T ++ T) (dupSp f.1) (f.2 ++ f.2) st true steps = true) ∨
    (T, f.1, f.2) ∈ midOpen

def midCovB (g : List Group) : Bool :=
  midTabs.all fun T => (midFams T).all fun f => (lookupS g T f.1 f.2).isSome || midOpen.contains (T, f.1, f.2)

theorem midCov_of {g : List Group} (hok : midGroupOK g = true) (hc : midCovB g = true) : MidCov := by
  intro T hT f hf
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc T hT) f hf
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · refine .inl ?_
    obtain ⟨st, h⟩ := Option.isSome_iff_exists.mp h
    unfold lookupS at h
    split at h
    · cases h
    · rename_i e he
      have hm := List.mem_of_find?_eq_some he
      have ht : e.1 = T := by simpa using List.find?_some he
      obtain ⟨c, hc, _⟩ := Option.map_eq_some_iff.mp h
      have hcm := List.mem_of_find?_eq_some hc
      have hck := List.find?_some hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hck
      have := List.all_eq_true.mp (List.all_eq_true.mp hok e hm) c hcm
      rw [Bool.and_eq_true, ht, hck.1, hck.2] at this
      exact ⟨_, _, by simpa using this.2, this.1⟩
  · exact .inr (List.contains_iff_mem.mp h)

/-- the swap of `j` and `k` on five cells -/
def swap5 (T : List Nat) : List Nat := (List.range 5).map fun c => swM (getAtD T (sw c) 0)

set_option synthInstance.maxSize 10000 in
set_option synthInstance.maxHeartbeats 0 in
theorem midOpen_swap : ∀ e ∈ midOpen, e ∈ midReps ∨ ∀ e' ∈ midOpen, e'.1 = swap5 e.1 → e' ∈ midReps := by
  decide +kernel

variable {S : NS} {a x i j k f r : Int} {y : Nat}

theorem MidSetup.swap (U : MidSetup S a x i j k f r y) : MidSetup S a x i k j f r (sw y) := by
  have e : atomOf a x i k j (sw y) = atomOf a x i j k y := by rw [atomOf_sw a x i j k (sw_lt U.hy5), sw_sw]
  refine ⟨U.asym, frame_swapJK202 U.fr, U.hf, U.hff, U.hr, U.hpa, U.hri, U.hrf, U.two, sw_lt U.hy5, ?_, ?_, ?_, ?_,
    U.nc, U.no, ?_⟩
  · have := U.hy1; unfold sw; split <;> (try split) <;> omega
  · rw [e]; exact U.cols
  · rw [e]; exact U.stampY
  · rw [e]; exact U.markEx
  · intro z1 z2 h1 h2 ne
    rw [atomOf_sw a x i j k h1, atomOf_sw a x i j k h2]
    exact U.four _ _ (sw_lt h1) (sw_lt h2) (fun h => ne (by rw [← sw_sw (n := z1), h, sw_sw]))

theorem MidSetup.swap_tab (U : MidSetup S a x i j k f r y) :
    midT S a x i k j f = swap5 (midT S a x i j k f) := by
  unfold swap5
  conv => lhs; unfold midT
  apply List.map_congr_left
  intro c hc
  have hc := List.mem_range.mp hc
  apply mask_eq _ (uMask_lt _ _ _ _ _ _) _ (swM_lt _)
  intro z hz
  apply Bool.eq_iff_iff.mpr
  rw [hasBit_uMask _ _ _ _ _ _ z hz, hasBit_swM _ (U.mask_lt _ (sw_lt hc)) z hz, U.bit _ (sw_lt hc) _ (sw_lt hz),
    atomOf_sw a x i j k hz]
  unfold midV
  rw [atomOf_sw a x i j k hc]

/-- a mid colour with a non-midpoint neighbour realizes an open family -/
theorem MidSetup.openFam (hc : MidCov) (U : MidSetup S a x i j k f r y) (hrs : r ≠ S.F - r) :
    ∃ e ∈ midOpen, e.1 = midT S a x i j k f ∧
      SingleRealized S a x i j k f f r (S.F - r) (e.1 ++ e.1) (dupSp e.2.1) (e.2.2 ++ e.2.2) 1 true := by
  obtain ⟨e, he, R⟩ := U.realized
  rcases hc _ U.inTabs e he with ⟨st, steps, h0, hk⟩ | h
  · exact (checkSingleCase_sound (R st h0 (fun _ => hrs)) hk).elim
  · exact ⟨_, h, rfl, R 1 (by omega) (fun h => by omega)⟩

/-- the same up to the swap of `j` and `k` -/
theorem MidSetup.repFam (hc : MidCov) (U : MidSetup S a x i j k f r y) (hrs : r ≠ S.F - r) :
    ∃ j' k' : Int, ∃ y' : Nat, MidSetup S a x i j' k' f r y' ∧ atomOf a x i j' k' y' = atomOf a x i j k y ∧
      ∃ e ∈ midReps, SingleRealized S a x i j' k' f f r (S.F - r) (e.1 ++ e.1) (dupSp e.2.1) (e.2.2 ++ e.2.2) 1 true := by
  obtain ⟨e, he, ht, R⟩ := U.openFam hc hrs
  rcases midOpen_swap e he with h | h
  · exact ⟨j, k, y, U, rfl, e, h, R⟩
  · obtain ⟨e', he', ht', R'⟩ := U.swap.openFam hc hrs
    exact ⟨k, j, sw y, U.swap, by rw [atomOf_sw a x i j k (sw_lt U.hy5), sw_sw], e',
      h e' he' (by rw [ht', ht, U.swap_tab]), R'⟩

end P20.E138
