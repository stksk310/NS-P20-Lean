module

public import P20.SingleCell.Real123

@[expose] public section

/-!
# E128 Beta128: the coefficient bounds behind the E89 edges

For a single-cell colour (`Cell88`, `p + a = β x`), a value with exactly two used atoms, one of
them `x`, has `x`-coefficient at most `β`, and below `β` when it does not use `a`
(E120 §3: `C_x = a + (p + x)` uses at least three letters).
-/
namespace P20.Chk
open P20 P20.NS

variable {S : NS} {a x i j k p : Int}

theorem betaLe128 (C : Cell88 S a x i j k p) (β : Int) (hβ : p + a = β * x) (w c rest : Int)
    (hw : w = c * x + rest) (hrest : S.mem rest) (z : Int) (hz : S.Atom z) (hzx : z ≠ x)
    (two : ∀ b, S.Atom b → S.Uses w b → b = x ∨ b = z) (hzu : S.Uses w z) :
    c ≤ β ∧ (¬ S.Uses w a → c < β) := by
  have fr := C.fr
  have hxa : x ≠ a := by
    have := fr.nd; simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff] at this; omega
  have hpx : S.mem (p + x) := C.hp.1.2 x fr.hx.1 fr.hx.2.1
  have le : c ≤ β := by
    refine Classical.byContradiction fun hlt => ?_
    have m0 : S.mem ((c - β - 1) * x) := S.scaleMem fr.hx.1 (by omega)
    have ew : w = (c - β - 1) * x + rest + a + (p + x) := by
      rw [hw]; simp only [Int.sub_mul, Int.one_mul] at *; omega
    have ua : S.Uses w a := by
      unfold Uses; rw [show w - a = (c - β - 1) * x + rest + (p + x) by omega]
      exact S.add (S.add m0 hrest) hpx
    have az : a = z := by
      rcases two a fr.ha ua with h|h
      · exact absurd h.symm hxa
      · exact h
    have single : S.Single (p + x) a := by
      intro b hb ub
      have uw : S.Uses w b := by
        unfold Uses at ub ⊢
        rw [show w - b = (c - β - 1) * x + rest + a + (p + x - b) by omega]
        exact S.add (S.add (S.add m0 hrest) fr.ha.1) ub
      rcases two b hb uw with h|h
      · subst h; unfold Uses at ub; rw [show p + b - b = p by omega] at ub; exact (C.hp.1.1 ub).elim
      · rw [h, ← az]
    exact hxa (C.onlyP x a ⟨C.hp, fr.hx, single⟩)
  refine ⟨le, fun nua => ?_⟩
  refine Classical.byContradiction fun hge => ?_
  have hcb : c = β := by omega
  subst hcb
  by_cases r0 : rest = 0
  · subst r0
    have : w = p + a := by rw [hw, hβ]; omega
    rw [this] at hzu
    exact hzx (C.cell.2.2 z hz hzu)
  · have rp : 0 < rest := by have := S.pos hrest; omega
    apply nua
    unfold Uses
    rw [show w - a = p + rest by rw [hw, ← hβ]; omega]
    exact C.hp.1.2 rest hrest rp

end P20.Chk
