module

public import P20.LastCases.Bridge138

@[expose] public section

/-!
# E138N Central138: two thin colours on different edges see the same central colour
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

variable {S : NS} {l g : List Int}

/-- **Central colour.** Two thin low colours `p ≠ q` with low neighbours, set up on different
edges `x ≠ x'`: the neighbours are one colour. -/
theorem central (t : S.LargeAS l g) (nc : S.NoCross) {p q : Int} (lp : S.Low p) (lq : S.Low q)
    (hne : p ≠ q) {qA qB : Int} (hqAl : qA ∈ l) (lqA : S.Low qA) (hqAp : qA ≠ p)
    (hqBl : qB ∈ l) (lqB : S.Low qB) (hqBq : qB ≠ q)
    {a x i j k pA rA : Int} {y : Nat} (UA : Setup S a x i j k pA (S.F - pA) rA (S.F - rA) y)
    (hpA : pA = p ∨ pA = S.F - p) (hrA : rA = qA ∨ rA = S.F - qA)
    {a' x' i' j' k' pB rB : Int} {y' : Nat} (UB : Setup S a' x' i' j' k' pB (S.F - pB) rB (S.F - rB) y')
    (hpB : pB = q ∨ pB = S.F - q) (hrB : rB = qB ∨ rB = S.F - qB) (hx : x' ≠ x) :
    rB = rA ∨ rB = S.F - rA := by
  unfold Low at lp lq lqA lqB
  have clash : ∀ {u v c d : Int}, (u = c ∨ u = S.F - c) → (v = d ∨ v = S.F - d) → c + c < S.F →
      d + d < S.F → c ≠ d → (u = v ∨ u = S.F - v) → False := by
    intro u v c d hu hv hc hd n h
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  have stA : ∀ {u h}, S.Entry u h (atomOf a x i j k y) → u = pA ∨ u = S.F - pA := fun e => UA.stampY _ _ e
  have stB : ∀ {u h}, S.Entry u h (atomOf a' x' i' j' k' y') → u = pB ∨ u = S.F - pB :=
    fun e => UB.stampY _ _ e
  obtain ⟨uA, hA, huA, eA⟩ : ∃ u h, (u = p ∨ u = S.F - p) ∧ S.Entry u h (atomOf a x i j k y) := by
    obtain ⟨h, e⟩ := UA.markEx
    rcases e with e | e
    · exact ⟨pA, h, hpA, e⟩
    · exact ⟨S.F - pA, h, by rcases hpA with rfl | rfl <;> omega, e⟩
  obtain ⟨uB, hB, huB, eB⟩ : ∃ u h, (u = q ∨ u = S.F - q) ∧ S.Entry u h (atomOf a' x' i' j' k' y') := by
    obtain ⟨h, e⟩ := UB.markEx
    rcases e with e | e
    · exact ⟨pB, h, hpB, e⟩
    · exact ⟨S.F - pB, h, by rcases hpB with rfl | rfl <;> omega, e⟩
  -- the four columns of the two thin colours
  have d1 : x ≠ atomOf a x i j k y := fun h =>
    UA.hy1 (atomOf_inj UA.fr UA.hy5 (by omega) (by rw [← h]; rfl))
  have d2 : x' ≠ atomOf a' x' i' j' k' y' := fun h =>
    UB.hy1 (atomOf_inj UB.fr UB.hy5 (by omega) (by rw [← h]; rfl))
  have d3 : atomOf a x i j k y ≠ x' := fun h =>
    clash hpB hpA lq lp (Ne.symm hne) (stA (h ▸ UB.hpa))
  have d4 : atomOf a x i j k y ≠ atomOf a' x' i' j' k' y' := fun h =>
    clash huB hpA lq lp (Ne.symm hne) (stA (h ▸ eB))
  have d5 : x ≠ atomOf a' x' i' j' k' y' := fun h =>
    clash hpA hpB lp lq hne (stB (h ▸ UA.hpa))
  -- the neighbour colours are neither thin colour
  have colB : ∀ {u h z}, (u = q ∨ u = S.F - q) → S.Entry u h z → z = x' ∨ z = atomOf a' x' i' j' k' y' := by
    intro u h z hu e
    have : u = pB ∨ u = S.F - pB := by rcases hu with rfl | rfl <;> rcases hpB with rfl | rfl <;> omega
    rcases this with rfl | rfl
    · exact UB.cols h z (.inl e)
    · exact UB.cols h z (.inr e)
  have colA : ∀ {u h z}, (u = p ∨ u = S.F - p) → S.Entry u h z → z = x ∨ z = atomOf a x i j k y := by
    intro u h z hu e
    have : u = pA ∨ u = S.F - pA := by rcases hu with rfl | rfl <;> rcases hpA with rfl | rfl <;> omega
    rcases this with rfl | rfl
    · exact UA.cols h z (.inl e)
    · exact UA.cols h z (.inr e)
  have nA : qA ≠ q := by
    rintro rfl
    rcases colB hrA UA.hri with h | h
    · exact hx h.symm
    · exact d5 h
  have nB : qB ≠ p := by
    rintro rfl
    rcases colA hrB UB.hri with h | h
    · exact hx h
    · exact d3 h.symm
  -- exclusive columns of the neighbour colours
  obtain ⟨zA, mzA, xA⟩ := (numPos t.nd).mp (S.owned120 t nc qA hqAl (by omega))
  obtain ⟨zB, mzB, xB⟩ := (numPos t.nd).mp (S.owned120 t nc qB hqBl (by omega))
  have off : ∀ {d z}, S.exclusive113 d z → d + d < S.F → d ≠ p → d ≠ q →
      z ≠ x ∧ z ≠ atomOf a x i j k y ∧ z ≠ x' ∧ z ≠ atomOf a' x' i' j' k' y' := by
    intro d z e hd np nq
    refine ⟨fun h => np (exclSame' e hpA (h ▸ UA.hpa) (by omega) (by omega)).symm,
      fun h => np (exclSame' e huA (h ▸ eA) (by omega) (by omega)).symm,
      fun h => nq (exclSame' e hpB (h ▸ UB.hpa) (by omega) (by omega)).symm,
      fun h => nq (exclSame' e huB (h ▸ eB) (by omega) (by omega)).symm⟩
  obtain ⟨a1, a2, a3, a4⟩ := off xA lqA hqAp nA
  obtain ⟨b1, b2, b3, b4⟩ := off xB lqB nB hqBq
  have hz : zA = zB := by
    apply Classical.byContradiction
    intro nz
    have := sub_len (d := [x, atomOf a x i j k y, x', atomOf a' x' i' j' k' y', zA, zB]) t.nd (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true]
      exact ⟨⟨d1, Ne.symm hx, d5, Ne.symm a1, Ne.symm b1⟩, ⟨d3, d4, Ne.symm a2, Ne.symm b2⟩,
        ⟨d2, Ne.symm a3, Ne.symm b3⟩, ⟨Ne.symm a4, Ne.symm b4⟩, nz, id⟩)
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (t.atoms _).mpr UA.fr.hx
        · exact (t.atoms _).mpr (UA.atom y UA.hy5)
        · exact (t.atoms _).mpr UB.fr.hx
        · exact (t.atoms _).mpr (UB.atom y' UB.hy5)
        · exact mzA
        · exact mzB)
    rw [t.len] at this
    simp at this
  subst hz
  obtain ⟨_, ⟨u, h, hu, eu⟩, _⟩ := xB
  have := exclSame' xA hu eu (by omega) (by omega)
  subst this
  rcases hrA with rfl | rfl <;> rcases hrB with rfl | rfl <;> omega

end P20.E138
