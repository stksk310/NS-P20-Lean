module


@[expose] public section

/-
E116N: two-item knapsack lemma (abstract envelope model).
g t = max { j*β + l*γ : j*r + l*s ≤ t }.  `X` = points of deficiency one.
-/
namespace P20.Knap116N

structure Knap (r s β γ N : Nat) (g : Nat → Nat) : Prop where
  le : ∀ t, t ≤ N → ∀ j l, j*r + l*s ≤ t → j*β + l*γ ≤ g t
  ach : ∀ t, t ≤ N → ∃ j l, j*r + l*s ≤ t ∧ g t = j*β + l*γ

/-- maximality of a non-divisor `t` inside the box `[0,N]`. -/
def Max (r s β γ N : Nat) (g : Nat → Nat) (t : Nat) : Prop :=
  (t+1 ≤ N → g t < g (t+1)) ∧ (t+r ≤ N → g t + β < g (t+r)) ∧ (t+s ≤ N → g t + γ < g (t+s))

variable {r s β γ N : Nat} {g : Nat → Nat}

/-- exchange lemma, `r`-direction: a strict gain at `t+r` is realised by `s`-items only. -/
theorem exR (k : Knap r s β γ N g) {t : Nat} (hb : t+r ≤ N) (h : g t + β < g (t+r)) :
    ∃ l, 0 < l ∧ l*s ≤ t+r ∧ g (t+r) = l*γ := by
  obtain ⟨j, l, hw, hv⟩ := k.ach (t+r) hb
  cases j with
  | zero =>
    refine ⟨l, ?_, by simpa using hw, by simpa using hv⟩
    cases l with
    | zero => simp at hv; omega
    | succ l => omega
  | succ j =>
    rw [Nat.succ_mul] at hw hv
    have := k.le t (by omega) j l (by omega)
    omega

/-- exchange lemma, `s`-direction. -/
theorem exS (k : Knap r s β γ N g) {t : Nat} (hb : t+s ≤ N) (h : g t + γ < g (t+s)) :
    ∃ j, 0 < j ∧ j*r ≤ t+s ∧ g (t+s) = j*β := by
  obtain ⟨j, l, hw, hv⟩ := k.ach (t+s) hb
  cases l with
  | zero =>
    refine ⟨j, ?_, by simpa using hw, by simpa using hv⟩
    cases j with
    | zero => simp at hv; omega
    | succ j => omega
  | succ l =>
    rw [Nat.succ_mul] at hw hv
    have := k.le t (by omega) j l (by omega)
    omega

/-- crossing: a strict `r`-gain at `t` and a strict `s`-gain at `u` give deficiency `≥ 2` of the
sum, i.e. `g (t+u) ≥ g t + g u + 2`. -/
theorem cross (k : Knap r s β γ N g) {t u : Nat} (hb : t+u ≤ N) (hr : t+r ≤ N) (hs : u+s ≤ N)
    (ht : g t + β < g (t+r)) (hu : g u + γ < g (u+s)) :
    g t + g u + 2 ≤ g (t+u) := by
  obtain ⟨l, hl, hlw, hlv⟩ := exR k hr ht
  obtain ⟨j, hj, hjw, hjv⟩ := exS k hs hu
  obtain ⟨l', rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
  rw [Nat.succ_mul] at hlw hlv hjw hjv
  have := k.le (t+u) hb j' l' (by omega)
  omega

/-- below `s`, only `r`-items fit. -/
theorem below (k : Knap r s β γ N g) {t : Nat} (hb : t ≤ N) (h : t < s) :
    ∃ j, j*r ≤ t ∧ g t = j*β := by
  obtain ⟨j, l, hw, hv⟩ := k.ach t hb
  cases l with
  | zero => exact ⟨j, by simpa using hw, by simpa using hv⟩
  | succ l => rw [Nat.succ_mul] at hw; omega

/-- below `r`, nothing fits. -/
theorem belowR (k : Knap r s β γ N g) (hrs : r < s) {t : Nat} (hb : t ≤ N) (h : t < r) : g t = 0 := by
  obtain ⟨j, hw, hv⟩ := below k hb (show t < s by omega)
  cases j with
  | zero => simpa using hv
  | succ j => rw [Nat.succ_mul] at hw; omega

/-- a strict `r`-gain at `t` with `t+r < 2s` is a single `s`-item. -/
theorem oneS (k : Knap r s β γ N g) {t : Nat} (hb : t+r ≤ N) (h : g t + β < g (t+r))
    (h2 : t + r < s + s) : s ≤ t+r ∧ g (t+r) = γ := by
  obtain ⟨l, hl, hw, hv⟩ := exR k hb h
  match l, hl with
  | 1, _ => simp at hw hv; exact ⟨hw, hv⟩
  | l+2, _ => rw [Nat.add_mul] at hw; omega

/-- small points: a deficiency point below `r` which can step up is `r-1`. -/
theorem small (k : Knap r s β γ N g) (hrs : r < s) {x : Nat} (hb : x+1 ≤ N) (hx : x < r)
    (m1 : g x < g (x+1)) : x + 1 = r := by
  rw [belowR k hrs (by omega) hx] at m1
  obtain ⟨j, l, hw, hv⟩ := k.ach (x+1) hb
  cases j with
  | succ j => rw [Nat.succ_mul] at hw; omega
  | zero =>
    cases l with
    | zero => simp at hv; omega
    | succ l => rw [Nat.succ_mul] at hw; omega

/-- Lemma K: no maximal pair `x < y` with `r ≤ x` at deficiency one. -/
theorem lemmaK {x y : Nat} (k : Knap r s β γ N g) (hN : x + y = N) (hrs : r < s) (hβ : 0 < β)
    (hx : r ≤ x) (hxy : x < y) (d : g N = g x + g y + 1)
    (mx : Max r s β γ N g x) (my : Max r s β γ N g y) : False := by
  subst hN
  obtain ⟨m1x, mrx, msx⟩ := mx
  obtain ⟨_, mry, msy⟩ := my
  by_cases hsx : s ≤ x
  · have := cross k (by omega) (by omega) (by omega) (mrx (by omega)) (msy (by omega)); omega
  by_cases hsy : s ≤ y
  · have := cross k (t := y) (u := x) (by omega) (by omega) (by omega) (mry (by omega)) (msx (by omega)); rw [Nat.add_comm y x] at this; omega
  -- case y < s
  have m1 := m1x (by omega)
  obtain ⟨j1, hj1w, hj1v⟩ := below k (by omega) (show x+1 < s by omega)
  obtain ⟨jx, hjxw, hjxv⟩ := below k (by omega) (show x < s by omega)
  obtain ⟨jy, hjyw, hjyv⟩ := below k (by omega) (show y < s by omega)
  -- j1*r = x+1: otherwise (j1, 0) fits under x
  have e1 : j1*r = x+1 := by
    refine Nat.le_antisymm hj1w (Nat.not_lt.mp fun hlt => ?_)
    have := k.le x (by omega) j1 0 (by simp; omega); simp at this; omega
  have hsx' := oneS k (by omega) (mrx (by omega)) (by omega)
  have hsy' := oneS k (by omega) (mry (by omega)) (by omega)
  -- g y ≥ j1*β  (j1*r ≤ y)
  have gy := k.le y (by omega) j1 0 (by simp; omega); simp at gy
  -- g x + β ≤ j1*β : (j1-1, ...)  
  obtain ⟨j0, rfl⟩ : ∃ j0, j1 = j0+1 := ⟨j1-1, by cases j1 <;> simp_all⟩
  rw [Nat.succ_mul] at e1 hj1v gy
  have gx := k.le x (by omega) j0 0 (by simp; omega); simp at gx
  -- g x = j0*β exactly: jx ≤ j0
  have gxle : g x ≤ j0*β := by
    rcases Nat.lt_or_ge j0 jx with h | h
    · obtain ⟨c, rfl⟩ : ∃ c, jx = j0+1+c := ⟨jx-j0-1, by omega⟩
      rw [Nat.add_mul, Nat.succ_mul] at hjxw; omega
    · rw [hjxv]; exact Nat.mul_le_mul_right β h
  -- jy ≥ 1 and the N-solution (jy-1, 1)
  obtain ⟨jy0, rfl⟩ : ∃ jy0, jy = jy0+1 := ⟨jy-1, by
    cases jy with
    | zero => simp at hjyv; omega
    | succ => simp⟩
  rw [Nat.succ_mul] at hjyw hjyv
  have := k.le (x+y) (by omega) jy0 1 (by simp; omega)
  simp at this
  omega

/-- Mid-type exclusion of `r-1`: if `h = N/2 ≥ r` is a maximal deficiency point, then `r-1` is not. -/
theorem midNoSmall {h : Nat} (k : Knap r s β γ N g) (hN : h + h = N) (hr : 0 < r) (hrs : r < s)
    (hβ : 0 < β) (hh : r ≤ h)
    (d : g N = g h + g h + 1) (mh : Max r s β γ N g h)
    (d1 : g N = g (r-1) + g (N-(r-1)) + 1) : False := by
  subst hN
  obtain ⟨m1, mr, ms⟩ := mh
  by_cases hs : s ≤ h
  · have := cross k (by omega) (by omega) (by omega) (mr (by omega)) (ms (by omega)); omega
  rw [belowR k hrs (t := r-1) (by omega) (by omega)] at d1
  obtain ⟨q, hqw, hqv⟩ := below k (by omega) (show h < s by omega)
  have hq : h < q*r + r := by
    refine Nat.not_le.mp fun hne => ?_
    have := k.le h (by omega) (q+1) 0 (by simp; rw [Nat.succ_mul]; omega)
    simp [Nat.succ_mul] at this; omega
  obtain ⟨hsr, gr⟩ := oneS k (by omega) (mr (by omega)) (by omega)
  obtain ⟨q0, rfl⟩ : ∃ q0, q = q0+1 := ⟨q-1, by
    cases q with
    | zero => simp at hq; omega
    | succ => simp⟩
  rw [Nat.succ_mul] at hqw hqv hq
  -- step condition at h
  have m := m1 (by omega)
  obtain ⟨j, l, hw, hv⟩ := k.ach (h+1) (by omega)
  have key : q0*r + s ≤ h + h - (r-1) := by
    cases l with
    | succ l =>
      rw [Nat.succ_mul] at hw; omega
    | zero =>
      simp at hw hv
      rcases Nat.lt_or_ge (q0+1) j with hj | hj
      · obtain ⟨c, rfl⟩ : ∃ c, j = q0+1+1+c := ⟨j-q0-2, by omega⟩
        rw [Nat.add_mul, Nat.succ_mul, Nat.succ_mul] at hw; omega
      · have : j*β ≤ (q0+1)*β := Nat.mul_le_mul_right β hj
        rw [Nat.succ_mul] at this; omega
  have := k.le (h+h-(r-1)) (by omega) q0 1 (by rw [Nat.one_mul]; exact key)
  simp at this
  omega

/-- The knapsack lemma: two maximal deficiency points in the lower half coincide. -/
theorem orbit (k : Knap r s β γ N g) (hr : 0 < r) (hrs : r < s) (hβ : 0 < β) {x x' : Nat}
    (hx : x + x ≤ N) (hx' : x' + x' ≤ N)
    (d : g N = g x + g (N-x) + 1) (d' : g N = g x' + g (N-x') + 1)
    (mx : Max r s β γ N g x) (my : Max r s β γ N g (N-x))
    (mx' : Max r s β γ N g x') (my' : Max r s β γ N g (N-x')) : x = x' := by
  have kind : ∀ z, z + z ≤ N → g N = g z + g (N-z) + 1 → Max r s β γ N g z →
      Max r s β γ N g (N-z) → z + 1 = r ∨ (r ≤ z ∧ z + z = N) := by
    intro z hz dz mz mw
    rcases Nat.lt_or_ge z r with h | h
    · have hz1 : z + 1 ≤ N := by
        refine Nat.not_lt.mp fun hlt => ?_
        have e0 : N - z = N := by omega
        rw [e0] at dz; omega
      exact Or.inl (small k hrs hz1 h (mz.1 hz1))
    · refine Or.inr ⟨h, ?_⟩
      refine Classical.byContradiction fun hne => ?_
      exact lemmaK k (x := z) (y := N-z) (by omega) hrs hβ h (by omega) dz mz mw
  have mid : ∀ z, r ≤ z → z + z = N → g N = g z + g (N-z) + 1 → Max r s β γ N g z →
      g N = g (r-1) + g (N-(r-1)) + 1 → False := by
    intro z hz e dz mz d1
    exact midNoSmall k e hr hrs hβ hz (by rw [show N - z = z by omega] at dz; exact dz) mz d1
  rcases kind x hx d mx my with h | ⟨h1, h2⟩ <;>
    rcases kind x' hx' d' mx' my' with h' | ⟨h1', h2'⟩
  · omega
  · exfalso; apply mid x' h1' h2' d' mx'; rw [show r - 1 = x by omega]; exact d
  · exfalso; apply mid x h1 h2 d mx; rw [show r - 1 = x' by omega]; exact d'
  · omega

end P20.Knap116N
