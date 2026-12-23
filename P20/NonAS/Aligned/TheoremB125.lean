module

public import P20.NonAS.Aligned.Refine125

@[expose] public section

/-!
# E125W: Theorem B (E122F checkpoint 06)

If every atom has the chain property ("refinable") and `max n 2 ≤ L + 1`
(e.g. three atoms and `L ≥ 2`), then no factorisation of an Apéry element into
atoms wraps around: a bag of weight `t + j*k` has value at most
`h t + j*(c - 1) - j*(L + 1 - max n 2)`. In particular there is no wrap.
-/
namespace P20.Walk

variable {k c L : Nat} {h : Nat → Nat} {X H : Nat → Nat} {n : Nat}

/-- `h` is monotone on `[0,k)`. -/
theorem mono_le (W : Walk k c L h) : ∀ s t, s ≤ t → t < k → h s ≤ h t := by
  intro s t hst htk
  have key : ∀ d s, s + d < k → h s ≤ h (s + d) := by
    intro d
    induction d with
    | zero => intro s _; exact Nat.le_refl _
    | succ d ih =>
      intro s hs
      have := ih s (by omega)
      have := W.mono (s+d) (by omega)
      have e : s + (d+1) = s + d + 1 := by omega
      rw [e]; omega
  have := key (t - s) s (by omega)
  have e : s + (t - s) = t := by omega
  rwa [e] at this

/-- A bag of items that are downs (`H i ≤ h (X i)`) has value at most `h` of its weight. -/
theorem bagBound (W : Walk k c L h) (I : Items X H n) (Hle : ∀ i, 1 ≤ i → i ≤ n → H i ≤ h (X i)) :
    ∀ B, Typed n B → wt X B < k → val H B ≤ h (wt X B) := by
  intro B
  induction B with
  | nil => intro _ _; simp
  | cons i B ih =>
    intro hB hk
    obtain ⟨hi, hB'⟩ := typed_cons hB
    simp at hk ⊢
    have h1 := ih hB' (by omega)
    have h2 := W.sup (X i) (wt X B) hk
    by_cases hi0 : i = 0
    · subst hi0; rw [I.h0]; omega
    · have := Hle i (by omega) hi
      omega

/-- Theorem B, quantitative form. -/
theorem theoremB (W : Walk k c L h) (last : h (k-2) + 1 = h (k-1))
    (I : Items X H n) (Hle : ∀ i, 1 ≤ i → i ≤ n → H i ≤ h (X i))
    (hM : max n 2 ≤ L + 1) :
    ∀ j t, t < k → ∀ N, Typed n N → wt X N ≤ t + j*k →
      val H N + j*(L + 2 - max n 2) ≤ h t + j*c := by
  intro j
  induction j with
  | zero =>
    intro t ht N hN hw
    simp at hw ⊢
    have := bagBound W I Hle N hN (by omega)
    have := mono_le W (wt X N) t hw ht
    omega
  | succ j ih =>
    intro t ht N hN hw
    have two := W.two
    obtain ⟨P, Q, hP, hQ, hPa, hQb, hv⟩ :=
      split2 I n (Nat.le_refl _) N hN (t + j*k) (k-2) (by rw [Nat.succ_mul] at hw; omega)
    have hp := ih t ht P hP hPa
    have hq := bagBound W I Hle Q hQ (by omega)
    have hq2 := mono_le W (wt X Q) (k-2) hQb (by omega)
    have top := W.top
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

/-- No factorisation of an Apéry element wraps: a bag realising `v_t` with
weight `t + j*k` and value `h t + j*c` has `j = 0`. -/
theorem gradedOnly (W : Walk k c L h) (last : h (k-2) + 1 = h (k-1))
    (I : Items X H n) (Hle : ∀ i, 1 ≤ i → i ≤ n → H i ≤ h (X i))
    (hM : max n 2 ≤ L + 1) {t j : Nat} (ht : t < k) {N : List Nat} (hN : Typed n N)
    (hw : wt X N = t + j*k) (hv : val H N = h t + j*c) : j = 0 := by
  have := theoremB W last I Hle hM j t ht N hN (Nat.le_of_eq hw)
  rw [hv] at this
  have hd : 1 ≤ L + 2 - max n 2 := by omega
  have : j * (L + 2 - max n 2) = 0 := by omega
  rcases Nat.mul_eq_zero.mp this with h0 | h0
  · exact h0
  · omega

/-- No wrap between elements that have graded factorisations by refinable atoms. -/
theorem noWrapB (W : Walk k c L h) (last : h (k-2) + 1 = h (k-1))
    (I : Items X H n) (Hle : ∀ i, 1 ≤ i → i ≤ n → H i ≤ h (X i))
    (hM : max n 2 ≤ L + 1) {y z t : Nat} (w : IsWrap k c h y z t)
    {By Bz : List Nat} (hy : Typed n By) (hz : Typed n Bz)
    (hyw : wt X By = y) (hyv : val H By = h y) (hzw : wt X Bz = z) (hzv : val H Bz = h z) :
    False := by
  obtain ⟨hy', hz', e, d⟩ := w
  have ht : t < k := by omega
  have := gradedOnly W last I Hle hM (j := 1) ht (typed_append hy hz)
    (by simp; omega) (by simp; omega)
  omega

/-- Wrap exclusion from arbitrary atom factorisations: if `v_y` and `v_z` have some
factorisations (weight `y + j*k`, value `h y + j*c`), there is no wrap `v_y + v_z = v_t`. -/
theorem noWrapBags (W : Walk k c L h) (last : h (k-2) + 1 = h (k-1))
    (I : Items X H n) (Hle : ∀ i, 1 ≤ i → i ≤ n → H i ≤ h (X i))
    (hM : max n 2 ≤ L + 1) {y z t : Nat} (w : IsWrap k c h y z t)
    {By Bz : List Nat} {jy jz : Nat} (hy : Typed n By) (hz : Typed n Bz)
    (hyw : wt X By = y + jy*k) (hyv : val H By = h y + jy*c)
    (hzw : wt X Bz = z + jz*k) (hzv : val H Bz = h z + jz*c) : False := by
  have ky : y < k := w.1
  have kz : z < k := w.2.1
  have ey := gradedOnly W last I Hle hM ky hy hyw hyv
  have ez := gradedOnly W last I Hle hM kz hz hzw hzv
  subst ey; subst ez
  exact noWrapB W last I Hle hM w hy hz (by simpa using hyw) (by simpa using hyv)
    (by simpa using hzw) (by simpa using hzv)

/-- Extending the chain property by one item: if the predecessor of item `n+1`
(weight `X (n+1) - 1`, value `H (n+1) - 1 = h (X (n+1) - 1)`) has *some* factorisation
by items `≤ n` (weight `X (n+1) - 1 + j*k`, value `H (n+1) - 1 + j*c`), Theorem B forces
`j = 0`, so item `n+1` has the chain property. -/
theorem itemsSucc (W : Walk k c L h) (last : h (k-2) + 1 = h (k-1))
    (I : Items X H n) (Hle : ∀ i, 1 ≤ i → i ≤ n → H i ≤ h (X i))
    (hM : max n 2 ≤ L + 1) (hX : 1 ≤ X (n+1)) (hXk : X (n+1) ≤ k) (hH : 1 ≤ H (n+1))
    (hdown : h (X (n+1) - 1) + 1 = H (n+1))
    {B : List Nat} {j : Nat} (hB : Typed n B)
    (hw : wt X B = X (n+1) - 1 + j*k) (hv : val H B = H (n+1) - 1 + j*c) :
    Items X H (n+1) := by
  have ej := gradedOnly W last I Hle hM (t := X (n+1) - 1) (by omega) hB hw (by rw [hv]; omega)
  subst ej
  refine ⟨I.x0, I.h0, ?_⟩
  intro i hi1 hin
  by_cases hi : i ≤ n
  · exact I.chain i hi1 hi
  · have : i = n+1 := by omega
    subst this
    exact ⟨B, fun l hl => by have := hB l hl; omega, by simp at hw; omega, by simp at hv; omega⟩

/-- `m*(k-c) ∉ S` for `1 ≤ m ≤ L+1` in walk form: the class of `-m*c` has depth
`h (k-m) < c - m`, so `m*k - m*c = v_{k-m} - (c - m - h (k-m))*k` lies below the Apéry element. -/
theorem multE (W : Walk k c L h) (last : h (k-2) + 1 = h (k-1)) (hL : 1 ≤ L)
    {m : Nat} (hm1 : 1 ≤ m) (hm : m ≤ L + 1) (hmk : m < k) : h (k-m) + m < c := by
  have top := W.top
  by_cases h1 : m = 1
  · subst h1; omega
  · have := mono_le W (k-m) (k-2) (by omega) (by have := W.two; omega)
    omega

/-- Three refinable atoms and `L ≥ 2` (the five-generated η=F case). -/
theorem noWrapThree (W : Walk k c L h) (last : h (k-2) + 1 = h (k-1)) (hL : 2 ≤ L)
    (I : Items X H 3) (Hle : ∀ i, 1 ≤ i → i ≤ 3 → H i ≤ h (X i))
    {y z t : Nat} (w : IsWrap k c h y z t)
    {By Bz : List Nat} (hy : Typed 3 By) (hz : Typed 3 Bz)
    (hyw : wt X By = y) (hyv : val H By = h y) (hzw : wt X Bz = z) (hzv : val H Bz = h z) :
    False :=
  noWrapB W last I Hle (by rw [Nat.max_def]; split <;> omega) w hy hz hyw hyv hzw hzv

end P20.Walk
