module

public import P20.TwoColour.Val128
public import P20.Certificates.Index.Sel128
public import P20.SingleCell.Real123

@[expose] public section

/-!
# E128 Lists128: finite facts about selections, renamings and the rows of a pair
-/
namespace P20.Chk

theorem prod_get : ∀ (os : List (List (List (List Nat)))) (sel : List (List (List Nat))),
    sel ∈ prod os → sel.length = os.length ∧ ∀ r, r < os.length → sel.getD r [] ∈ os.getD r []
  | [], sel, h => by simp [prod] at h; subst h; simp
  | o :: os, sel, h => by
    simp only [prod, List.mem_flatMap, List.mem_map] at h
    obtain ⟨f, hf, rest, hr, rfl⟩ := h
    obtain ⟨hl, hg⟩ := prod_get os rest hr
    refine ⟨by simp [hl], fun r hr' => ?_⟩
    cases r with
    | zero => simpa using hf
    | succ r => simpa using hg r (by simp at hr'; omega)

/-- Words of an admissible family are duplicate-free, lie in the support, and cover it. -/
def optCheck : Bool :=
  allVecs.all fun R => (options (supp R)).all fun f =>
    f.all (fun w => decide w.Nodup && w.all (supp R).contains) && (supp R).all (fun c => f.flatten.contains c)

theorem optCheck_ok : optCheck = true := by decide +kernel

theorem optFacts (R : Row) (hR : R ∈ allVecs) (f : List (List Nat)) (hf : f ∈ options (supp R)) :
    (∀ w ∈ f, w.Nodup ∧ ∀ c ∈ w, c ∈ supp R) ∧ ∀ c, c ∈ f.flatten ↔ c ∈ supp R := by
  have h := optCheck_ok
  unfold optCheck at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  have h' := h R hR f hf
  refine ⟨fun w hw => ⟨(h'.1 w hw).1, (h'.1 w hw).2⟩, fun c => ⟨fun m => ?_, h'.2 c⟩⟩
  obtain ⟨w, hw, hc⟩ := List.mem_flatten.mp m
  exact (h'.1 w hw).2 c hc

/-- Renamings: bijections of `0..4`. -/
def permCheck (perm : List Nat) : Bool :=
  perm.length == 5 && idx5.all (fun c => decide (perm.getD c 0 < 5)) &&
  idx5.all (fun h => decide (perm.idxOf h < 5) && perm.getD (perm.idxOf h) 0 == h) &&
  idx5.all (fun c => idx5.all fun d => perm.getD c 0 != perm.getD d 0 || c == d)

theorem permCheck_all : (idP :: P96).all permCheck = true := by decide +kernel

theorem permFacts (perm : List Nat) (hp : perm = idP ∨ perm ∈ P96) :
    (∀ c, c < 5 → perm.getD c 0 < 5) ∧ (∀ h, h < 5 → perm.idxOf h < 5 ∧ perm.getD (perm.idxOf h) 0 = h) ∧
    (∀ c d, c < 5 → d < 5 → perm.getD c 0 = perm.getD d 0 → c = d) := by
  have h := permCheck_all
  simp only [List.all_eq_true] at h
  have h' := h perm (by rcases hp with rfl|m; simp; exact List.mem_cons_of_mem _ m)
  unfold permCheck at h'
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h'
  have i5 : ∀ c, c < 5 → c ∈ idx5 := by intro c hc; simp [idx5]; omega
  refine ⟨fun c hc => h'.1.1.2 c (i5 c hc), fun h hh => h'.1.2 h (i5 h hh), fun c d hc hd e => ?_⟩
  rcases h'.2 c (i5 c hc) d (i5 d hd) with h1|h1
  · exact absurd e h1
  · exact h1

theorem cellRows_mem (layer h : Nat) (cell : List (List Nat)) (conv : Nat → Nat) (x : Raw)
    (hx : x ∈ cellRows layer h cell conv) : ∃ w ∈ cell, x = (layer, h, w.map conv) := by
  simp only [cellRows, List.mem_map] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨w, hw, rfl⟩

theorem colourRows_mem (sel : List (List (List Nat))) (perm : List Nat) (l0 : Nat) (x : Raw)
    (hx : x ∈ colourRows sel perm l0) : ∃ t h, t < 2 ∧ h < 5 ∧
      ∃ w ∈ sel.getD (5 * t + idxOf perm h) [], x = (l0 + t, h, w.map (perm.getD · 0)) := by
  simp only [colourRows, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with ⟨h, hh, hm⟩ | ⟨h, hh, hm⟩
  · obtain ⟨w, hw, rfl⟩ := cellRows_mem _ _ _ _ _ hm
    exact ⟨0, h, by omega, by omega, w, by simpa using hw, by simp⟩
  · obtain ⟨w, hw, rfl⟩ := cellRows_mem _ _ _ _ _ hm
    exact ⟨1, h, by omega, by omega, w, by simpa [Nat.add_comm] using hw, rfl⟩

theorem fullCells_get (sel : List (List (List Nat))) (perm : List Nat) (t h : Nat) (ht : t < 2) (hh : h < 5) :
    (fullCells sel perm).getD (5 * t + h) [] =
      dedupN (((sel.getD (5 * t + idxOf perm h) []).flatten).map (perm.getD · 0)) := by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl <;>
  rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem fullCells_len (sel : List (List (List Nat))) (perm : List Nat) : (fullCells sel perm).length = 10 := by
  simp [fullCells]

theorem mem_dedupN : ∀ (l : List Nat) (b : Nat), b ∈ dedupN l ↔ b ∈ l
  | [], _ => by simp [dedupN]
  | a :: r, b => by
    unfold dedupN
    split
    · rename_i h
      rw [mem_dedupN r b, List.mem_cons]
      constructor
      · exact .inr
      · rintro (rfl|m)
        · exact List.contains_iff_mem.mp h
        · exact m
    · rw [List.mem_cons, mem_dedupN r b, List.mem_cons]

theorem nodup_dedupN : ∀ (l : List Nat), (dedupN l).Nodup
  | [] => by simp [dedupN]
  | a :: r => by
    unfold dedupN
    split
    · exact nodup_dedupN r
    · rename_i h
      refine List.nodup_cons.mpr ⟨fun m => ?_, nodup_dedupN r⟩
      exact h (List.contains_iff_mem.mpr ((mem_dedupN r a).mp m))

end P20.Chk
