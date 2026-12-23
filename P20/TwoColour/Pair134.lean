module

public import P20.Certificates.Index.Sel128

@[expose] public section

/-! E134 (S5): E89 pairs pruned by the empty column.  Each kept selection `u` of E88 global has an
    empty column among the atoms `empties u` (indices a=0, x=1, i=2, j=3, k=4), and the pure column
    `x` of every single-cell colour is full.  So a renaming `perm` (atom `c` of the second colour is
    atom `perm[c]` of the first, as in `permFrames`) needs a certificate only when `keepE u v perm` holds. -/
namespace P20.Chk

/-- Empty-column candidates of a kept selection (E123A `resS*`, E125H schema B/C, E127Q for S24). -/
def empties (u : Nat) : List Nat :=
  if u = 23 ∨ u = 25 ∨ u = 26 then [4] else if u = 24 then [0, 3] else [2]

/-- Some choice of the empty columns keeps both pure columns off the other colour's empty column. -/
def keepE (u v : Nat) (perm : List Nat) : Bool :=
  (empties u).any fun e1 => (empties v).any fun e2 => perm.getD 1 0 != e1 && perm.getD e2 0 != 1

/-- The renamings in `ps` cover every renaming of `all` that survives the empty-column condition. -/
def coverE (all : List (List Nat)) (u v : Nat) (ps : List (List Nat)) : Bool :=
  all.all (fun perm => exclBB u v perm || !keepE u v perm || ps.contains perm)

theorem chunkE_sound (sel : List (List (List (List Nat)))) (all : List (List Nat)) (u v : Nat)
    (data : List (List Nat × List Step)) (h1 : partOK sel u v data = true)
    (h2 : coverE all u v (data.map (·.1)) = true)
    (perm : List Nat) (hp : perm ∈ all) (hx : exclBB u v perm = false) (hk : keepE u v perm = true) :
    ∃ ch, pairOK (sel.getD u []) (sel.getD v []) perm ch = true := by
  unfold partOK at h1
  unfold coverE at h2
  simp only [List.all_eq_true] at h1 h2
  have h3 := h2 perm hp
  simp only [hx, hk, Bool.false_or, Bool.not_true, List.contains_iff_mem, List.mem_map] at h3
  obtain ⟨c, hc, rfl⟩ := h3
  exact ⟨c.2, h1 c hc⟩

/-- `keepE` from the facts: atom `e1` of the first colour and `e2` of the second are empty columns,
    the pure columns (atom 1) are not. -/
theorem keepE_of {α : Type} (u v : Nat) (perm : List Nat) (f1 f2 : Nat → α) (full : α → Prop)
    (hA : ∀ c, c < 5 → f2 c = f1 (perm.getD c 0))
    (E1 : ∃ e, e ∈ empties u ∧ ¬ full (f1 e)) (E2 : ∃ e, e ∈ empties v ∧ ¬ full (f2 e))
    (F1 : full (f1 1)) (F2 : full (f2 1)) : keepE u v perm = true := by
  obtain ⟨e1, m1, n1⟩ := E1
  obtain ⟨e2, m2, n2⟩ := E2
  have l1 : ∀ e, e ∈ empties v → e < 5 := by
    intro e h; unfold empties at h; split at h
    · simp at h; omega
    · split at h <;> simp at h <;> omega
  unfold keepE
  rw [List.any_eq_true]
  refine ⟨e1, m1, ?_⟩
  rw [List.any_eq_true]
  refine ⟨e2, m2, ?_⟩
  have a1 : perm.getD 1 0 ≠ e1 := fun h => n1 (by rw [← h, ← hA 1 (by omega)]; exact F2)
  have a2 : perm.getD e2 0 ≠ 1 := fun h => n2 (by rw [hA e2 (l1 e2 m2), h]; exact F1)
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨a1, a2⟩

end P20.Chk
