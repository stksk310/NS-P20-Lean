module

public import P20.LastCases.Choose138

@[expose] public section

/-!
# E138N Swap138: the `j ↔ k` symmetry

Swapping the last two atoms gives again a `Setup` (mark letter `sw y`), and its real table is
`swapT` of the original one.  So a table is covered if it or its swap is covered.
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

def sw (n : Nat) : Nat := if n = 3 then 4 else if n = 4 then 3 else n

def swc (c : Nat) : Nat := c / 5 * 5 + sw (c % 5)

def swM (m : Nat) : Nat :=
  (if hasBit m 0 then 1 else 0) + (if hasBit m 1 then 2 else 0) + (if hasBit m 2 then 4 else 0) +
  (if hasBit m 4 then 8 else 0) + (if hasBit m 3 then 16 else 0)

def swapT (T : List Nat) : List Nat := (List.range 10).map (fun c => swM (getAtD T (swc c) 0))

theorem sw_lt {n : Nat} (h : n < 5) : sw n < 5 := by unfold sw; split <;> (try split) <;> omega
theorem sw_sw {n : Nat} : sw (sw n) = n := by unfold sw; split <;> simp_all <;> split <;> simp_all
theorem swc_lt {c : Nat} (h : c < 10) : swc c < 10 := by
  unfold swc; have := sw_lt (Nat.mod_lt c (by omega : 5 > 0)); omega
theorem swc_mod {c : Nat} : swc c % 5 = sw (c % 5) := by
  unfold swc; have := sw_lt (Nat.mod_lt c (by omega : 5 > 0)); omega
theorem swc_lo {c : Nat} : swc c < 5 ↔ c < 5 := by
  unfold swc; have := sw_lt (Nat.mod_lt c (by omega : 5 > 0)); constructor <;> intro h <;> omega

theorem hasBit_swM : ∀ m, m < 32 → ∀ z, z < 5 → hasBit (swM m) z = hasBit m (sw z) := by decide
theorem swM_lt (m : Nat) : swM m < 32 := by unfold swM; split <;> split <;> split <;> split <;> split <;> omega

theorem atomOf_sw (a x i j k : Int) {n : Nat} (h : n < 5) : atomOf a x i k j n = atomOf a x i j k (sw n) := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cellV_sw (p q a x i j k : Int) (c : Nat) : cellV p q a x i k j c = cellV p q a x i j k (swc c) := by
  unfold cellV
  rw [atomOf_sw a x i j k (Nat.mod_lt c (by omega)), swc_mod]
  by_cases h : c < 5
  · rw [if_pos h, if_pos (swc_lo.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (swc_lo.mp h'))]

section
variable {S : NS} {a x i j k p q r s : Int} {y : Nat} (U : Setup S a x i j k p q r s y)
include U

theorem Setup.swap : Setup S a x i k j p q r s (sw y) := by
  have e : atomOf a x i k j (sw y) = atomOf a x i j k y := by rw [atomOf_sw a x i j k (sw_lt U.hy5), sw_sw]
  refine ⟨U.asym, frame_swapJK202 U.fr, U.hp, U.hq, U.hpq, U.hne, U.hr, U.hrs, U.hpa, U.hri, U.hrp, U.hrq,
    U.two, sw_lt U.hy5, ?_, ?_, ?_, ?_, U.nc⟩
  · have := U.hy1; unfold sw; split <;> (try split) <;> omega
  · rw [e]; exact U.cols
  · rw [e]; exact U.stampY
  · rw [e]; exact U.markEx

theorem Setup.swap_tab {os os' : List Out} (hos : os.Perm (outs (realO (S := S) p q a x i j k) allC))
    (hos' : os'.Perm (outs (realO (S := S) p q a x i k j) allC)) :
    tabOf os' = swapT (tabOf os) := by
  unfold tabOf swapT
  apply List.map_congr_left
  intro c hc
  have hc := List.mem_range.mp hc
  apply mask_eq _ (maskOf_lt os' c) _ (swM_lt _)
  intro z hz
  apply Bool.eq_iff_iff.mpr
  have := U.swap.hasL_iff c z hc hz
  change hasBit (maskOf os' c) z = true ↔ hasBit (swM (getAtD (tabOf os) (swc c) 0)) z = true
  rw [hasBit_maskOf os' c z hz, hasL_perm hos', this, hasBit_swM _ (mask_lt os _ (swc_lt hc)) z hz,
    U.mask_iff hos (swc c) (swc_lt hc) (sw z) (sw_lt hz), cellV_sw, atomOf_sw a x i j k hz]

end
end P20.E138
