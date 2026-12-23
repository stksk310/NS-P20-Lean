module

public import P20.NonAS.Aligned.FNG116N

@[expose] public section

/-!
# E116N: the `+k` transfer σ in the η=F aligned case (no coprimality assumed)

With `n=c, m=k` (η=F):
* `fChain`: `s+k-c ∉ S` exactly for the chain `0, k, …, (L-1)k`, and `g+c = L·k`;
* `fPureAp`: every non-chain Apéry element of `c` avoids `k`, i.e. is pure;
* `fSigma`: a nonzero pure `w` has `w+k-c ∈ S`, and its Apéry reduction `σ(w)` is pure;
* `fSigmaTop`: `σ(w)` is never the top `K = F+c`;
* `fSigmaInj`: σ is injective.
So σ maps the nonzero pure elements injectively onto the pure elements other than `K`.
-/

namespace P20.NS
variable {S : NS} {c k g η θ n m : Int}

theorem apReduce (hc : 0 < c) {v : Int} (hv : S.mem v) :
    ∃ u, ∃ z : Nat, S.Ap c u ∧ v = u + (z:Int)*c := by
  suffices H : ∀ N : Nat, ∀ v, v.toNat ≤ N → S.mem v → ∃ u, ∃ z : Nat, S.Ap c u ∧ v = u + (z:Int)*c from
    H _ v (Nat.le_refl _) hv
  intro N
  induction N with
  | zero =>
    intro v l hv
    have := S.pos hv
    refine ⟨v, 0, ⟨hv, fun h => ?_⟩, by simp⟩
    have := S.pos h; omega
  | succ N ih =>
    intro v l hv
    by_cases h : S.mem (v - c)
    · have := S.pos h
      obtain ⟨u, z, hu, e⟩ := ih (v - c) (by omega) h
      exact ⟨u, z+1, hu, by push_cast; rw [Int.add_mul, Int.one_mul]; omega⟩
    · exact ⟨v, 0, ⟨hv, h⟩, by simp⟩

theorem apUnique (hc : S.Atom c) {u v z : Int} (hu : S.Ap c u) (hv : S.Ap c v) (e : v = u + z*c) :
    u = v := by
  have kp := hc.2.1
  rcases Int.lt_trichotomy z 0 with h | h | h
  · exfalso; apply hu.2
    have := S.natMul hc.1 (-z-1).toNat
    rw [show u - c = v + ((-z-1).toNat : Int)*c by
      rw [Int.toNat_of_nonneg (by omega), e]; rw [Int.sub_mul, Int.neg_mul, Int.one_mul]; omega]
    exact S.add hv.1 this
  · subst h; simp at e; exact e.symm
  · exfalso; apply hv.2
    have := S.natMul hc.1 (z-1).toNat
    rw [show v - c = u + ((z-1).toNat : Int)*c by
      rw [Int.toNat_of_nonneg (by omega), e]; rw [Int.sub_mul, Int.one_mul]; omega]
    exact S.add hu.1 this

/-- In the η=F case the roles are `n=c`, `m=k`, `θ=g`. -/
theorem fOrder (t : S.AlignedNG c k g η θ n m) (h : η = S.F) : n = c ∧ m = k ∧ θ = g := by
  rcases t.order with ⟨a, b, _, d⟩ | ⟨_, _, e, _⟩
  · exact ⟨a, b, d⟩
  · exfalso; subst e; have := t.label.2; omega

theorem fChain (t : S.AlignedNG c k g η θ n m) (h : η = S.F) :
    ∃ L : Nat, 2 ≤ L ∧ g + c = (L:Int)*k ∧
      ∀ s, S.mem s → (¬ S.mem (s+k-c) ↔ ∃ j : Nat, j < L ∧ s = (j:Int)*k) := by
  obtain ⟨hn, hm, hθ⟩ := fOrder t h
  obtain ⟨L, l, e, f⟩ := S.chainData t
  subst hn hm hθ
  refine ⟨L, l, by rw [e, multValue], fun s hs => ?_⟩
  rw [f s hs]
  constructor
  · rintro ⟨j, lj, ej⟩; exact ⟨j, lj, by rw [ej, multValue]⟩
  · rintro ⟨j, lj, ej⟩; exact ⟨j, lj, by rw [ej, multValue]⟩

/-- Non-chain Apéry elements of `c` are pure (they avoid `k`). -/
theorem fPureAp {L : Nat}
    (chain : ∀ s, S.mem s → (¬ S.mem (s+k-c) ↔ ∃ j : Nat, j < L ∧ s = (j:Int)*k))
    {w : Int} (hw : S.Ap c w) (nc : ¬ ∃ j : Nat, 1 ≤ j ∧ j ≤ L ∧ w = (j:Int)*k) :
    ¬ S.Uses w k := by
  intro u
  unfold Uses at u
  obtain ⟨j, lj, ej⟩ := (chain (w-k) u).mp (by rw [show w-k+k-c = w-c by omega]; exact hw.2)
  exact nc ⟨j+1, by omega, by omega, by push_cast; rw [Int.add_mul, Int.one_mul]; omega⟩

/-- σ: a nonzero pure element steps to a pure element of class `w+k`. -/
theorem fSigma (t : S.AlignedNG c k g η θ n m) {L : Nat}
    (chain : ∀ s, S.mem s → (¬ S.mem (s+k-c) ↔ ∃ j : Nat, j < L ∧ s = (j:Int)*k))
    {w : Int} (hw : S.Ap c w) (nk : ¬ S.Uses w k) (w0 : w ≠ 0) :
    S.mem (w+k-c) ∧ ∃ v, ∃ q : Nat, S.Ap c v ∧ ¬ S.Uses v k ∧ w + k - c = v + (q:Int)*c := by
  have cp := t.left.2.1
  have step : S.mem (w+k-c) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨j, _, ej⟩ := (chain w hw.1).mp no
    cases j with
    | zero => simp at ej; exact w0 ej
    | succ j =>
      apply nk; unfold Uses
      rw [show w - k = (j:Int)*k by rw [ej]; push_cast; rw [Int.add_mul, Int.one_mul]; omega]
      rw [← multValue]; exact S.mult_mem t.right.1 j
  refine ⟨step, ?_⟩
  obtain ⟨v, q, hv, e⟩ := apReduce cp step
  refine ⟨v, q, hv, fun u => hw.2 ?_, e⟩
  unfold Uses at u
  have := S.natMul t.left.1 q
  rw [show w - c = (v - k) + (q:Int)*c by omega]
  exact S.add u this

/-- σ never lands on the top `K = F+c`. -/
theorem fSigmaTop (t : S.AlignedNG c k g η θ n m) {L : Nat} (eL : g + c = (L:Int)*k)
    (l1 : 1 ≤ L) {w : Int} (nk : ¬ S.Uses w k) {q : Nat}
    (e : w + k - c = S.F + c + (q:Int)*c) : False := by
  have eq := t.eq
  apply nk; unfold Uses
  have := S.natMul t.left.1 q
  have m1 := S.mult_mem t.right.1 (L-1)
  rw [multValue] at m1
  rw [show w - k = ((L-1 : Nat):Int)*k + (q:Int)*c by
    have : ((L-1 : Nat):Int) = (L:Int) - 1 := by omega
    rw [this, Int.sub_mul, Int.one_mul]; omega]
  exact S.add m1 this

/-- σ is injective. -/
theorem fSigmaInj (t : S.AlignedNG c k g η θ n m) {w w' v : Int} {q q' : Nat}
    (hw : S.Ap c w) (hw' : S.Ap c w')
    (e : w + k - c = v + (q:Int)*c) (e' : w' + k - c = v + (q':Int)*c) : w = w' :=
  apUnique t.left hw hw' (z := (q':Int) - q) (by rw [Int.sub_mul]; omega)
end P20.NS
