module

public import P20.TwoColour.Pair134

@[expose] public section

/-! E139 (S13): E89 non-midpoint pairs restricted to a common empty column.  A renaming `perm`
    (atom `c` of the second colour is atom `perm[c]` of the first, as in `permFrames`) needs a
    certificate only when some empty-column candidates `e1` (first colour) and `e2` (second colour)
    are the same column (`perm[e2] = e1`) and the second colour's pure column is not `e1`.
    Every other pair is reduced to such a pair through a third colour (`Reduce139`). -/
namespace P20.Chk

def keepC (u v : Nat) (perm : List Nat) : Bool :=
  (empties u).any fun e1 => (empties v).any fun e2 => perm.getD e2 0 == e1 && perm.getD 1 0 != e1

def coverC (all : List (List Nat)) (u v : Nat) (ps : List (List Nat)) : Bool :=
  all.all (fun perm => exclBB u v perm || !keepC u v perm || ps.contains perm)

theorem chunkC_sound (sel : List (List (List (List Nat)))) (all : List (List Nat)) (u v : Nat)
    (data : List (List Nat × List Step)) (h1 : partOK sel u v data = true)
    (h2 : coverC all u v (data.map (·.1)) = true)
    (perm : List Nat) (hp : perm ∈ all) (hx : exclBB u v perm = false) (hk : keepC u v perm = true) :
    ∃ ch, pairOK (sel.getD u []) (sel.getD v []) perm ch = true := by
  unfold partOK at h1
  unfold coverC at h2
  simp only [List.all_eq_true] at h1 h2
  have h3 := h2 perm hp
  simp only [hx, hk, Bool.false_or, Bool.not_true, List.contains_iff_mem, List.mem_map] at h3
  obtain ⟨c, hc, rfl⟩ := h3
  exact ⟨c.2, h1 c hc⟩

theorem empties_lt (u e : Nat) (h : e ∈ empties u) : e < 5 := by
  unfold empties at h; split at h
  · simp at h; omega
  · split at h <;> simp at h <;> omega

/-- `keepC` from the facts: the empty columns `f1 e1` and `f2 e2` are the same column, the pure
    column of the second colour (`f2 1`) is full, and `f1` is injective on the five atoms. -/
theorem keepC_of {α : Type} (u v : Nat) (perm : List Nat) (f1 f2 : Nat → α) (full : α → Prop)
    (hA : ∀ c, c < 5 → f2 c = f1 (perm.getD c 0)) (hp : ∀ c, c < 5 → perm.getD c 0 < 5)
    (inj : ∀ s t, s < 5 → t < 5 → f1 s = f1 t → s = t)
    (e1 e2 : Nat) (m1 : e1 ∈ empties u) (m2 : e2 ∈ empties v) (n1 : ¬ full (f1 e1))
    (same : f1 e1 = f2 e2) (F2 : full (f2 1)) : keepC u v perm = true := by
  have l2 := empties_lt v e2 m2
  have a1 : perm.getD e2 0 = e1 :=
    (inj _ _ (hp e2 l2) (empties_lt u e1 m1) (by rw [← hA e2 l2, same])).symm ▸ rfl
  have a2 : perm.getD 1 0 ≠ e1 := fun h => n1 (by rw [← h, ← hA 1 (by omega)]; exact F2)
  unfold keepC
  rw [List.any_eq_true]
  refine ⟨e1, m1, ?_⟩
  rw [List.any_eq_true]
  refine ⟨e2, m2, ?_⟩
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq]
  exact ⟨a1, a2⟩

end P20.Chk
