module


@[expose] public section

/-!
# E125W: the walk model of `Ap(S,k)` (η=F, modulus `k`, step `c`)

`v_t = t*c - h t * k` for `0 ≤ t < k`. This file is self-contained (no imports):
it records the Kunz inequalities of the depth function `h` as a structure and
proves the basic inequality `(P)` and the window inequalities for wraps
(E122F checkpoints 05–07).
-/
namespace P20.Walk

/-- Depth function of the walk model. -/
structure Walk (k c L : Nat) (h : Nat → Nat) : Prop where
  two : 2 ≤ k
  h0 : h 0 = 0
  mono : ∀ t, t + 1 < k → h t ≤ h (t+1)
  step : ∀ t, t + 1 < k → h (t+1) ≤ h t + 1
  sup : ∀ s u, s + u < k → h s + h u ≤ h (s+u)
  wrap : ∀ s u, s < k → u < k → k ≤ s + u → h s + h u ≤ c + h (s+u-k)
  top : h (k-1) + L + 1 = c

variable {k c L : Nat} {h : Nat → Nat}

/-- `(P)`: complementary positions carry at most `c - L` depth. -/
theorem compl (W : Walk k c L h) {s : Nat} (hs : 1 ≤ s) (hk : s < k) :
    h s + h (k-s) + L ≤ c := by
  have a := W.sup s (k-1-s) (by omega)
  have b := W.step (k-1-s) (by omega)
  have e1 : s + (k-1-s) = k-1 := by omega
  have e2 : k-1-s+1 = k-s := by omega
  rw [e1] at a; rw [e2] at b
  have := W.top
  omega

/-- A wrap `v_y + v_z = v_t` (`y+z = t+k`, depths add to `c + h t`). -/
def IsWrap (k c : Nat) (h : Nat → Nat) (y z t : Nat) : Prop :=
  y < k ∧ z < k ∧ y + z = t + k ∧ h y + h z = c + h t

/-- Window inequality: the window of length `t` ending at `y` has `L` more
downs than the initial window `(0,t]`. -/
theorem window (W : Walk k c L h) {y z t : Nat} (w : IsWrap k c h y z t)
    (ht : t < y) : h t + h (y-t) + L ≤ h y := by
  obtain ⟨hy, hz, e, d⟩ := w
  have hz1 : 1 ≤ z := by omega
  have := compl W hz1 hz
  have e' : k - z = y - t := by omega
  rw [e'] at this
  omega

/-- The same inequality for the other summand. -/
theorem window' (W : Walk k c L h) {y z t : Nat} (w : IsWrap k c h y z t)
    (ht : t < z) : h t + h (z-t) + L ≤ h z := by
  obtain ⟨hy, hz, e, d⟩ := w
  exact window W ⟨hz, hy, by omega, by omega⟩ ht

/-- In a wrap both summands lie strictly beyond `t`. -/
theorem wrap_gt {y z t : Nat} (w : IsWrap k c h y z t) :
    t < y ∧ t < z := by
  obtain ⟨hy, hz, e, d⟩ := w
  constructor <;> omega

/-- Depths are bounded by the top depth. -/
theorem le_top (W : Walk k c L h) : ∀ t, t < k → h t ≤ h (k-1) := by
  have key : ∀ n t, t < k → k - 1 - t = n → h t ≤ h (k-1) := by
    intro n
    induction n with
    | zero => intro t ht hn; have : t = k-1 := by omega
              rw [this]; exact Nat.le_refl _
    | succ n ih =>
      intro t ht hn
      have := ih (t+1) (by omega) (by omega)
      have := W.mono t (by omega)
      omega
  intro t ht; exact key _ t ht rfl

/-- Wraps need `L ≥ 1` depth headroom: in a wrap, `h t + L + 1 ≤ h y` and the
same for `z`; in particular `c + h t ≤ 2*(c-L-1)`. -/
theorem wrap_depth (W : Walk k c L h) {y z t : Nat} (w : IsWrap k c h y z t) :
    c + h t + 2*(L+1) ≤ 2*c := by
  obtain ⟨hy, hz, e, d⟩ := w
  have a := le_top W y hy
  have b := le_top W z hz
  have := W.top
  omega

end P20.Walk
