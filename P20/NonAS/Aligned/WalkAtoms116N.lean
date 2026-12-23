module

public import P20.NonAS.Aligned.WalkBridge116N
public import P20.NonAS.Aligned.TheoremB125

@[expose] public section

/-!
# E116N: atoms as items of the walk, and bags for pure elements

* `sumMem`, `subOfMem`: a sum of atoms is in `S`, and each listed atom divides it.
* `bagOf`: a pure `v_t` is a bag of the residual atoms (items `1..3`) of weight `t + j·k`
  and value `hW t + j·c` (coprimality of `k, c`).
* `noWrapOfItems`: with the walk of `walkOf`, items for the atoms (the chain property is the
  refinability of E122F/E125W) give no wrap among pure elements (E125W `noWrapBags`).
* `RefineHyp116N → WalkHyp116N`, hence `AlignedVisible107`.
-/

namespace P20.NS
open P20.Walk
variable {S : NS}

theorem sumMemL : ∀ (w : List Int), (∀ b ∈ w, S.Atom b) → S.mem w.sum := by
  intro w
  induction w with
  | nil => intro _; simp; exact S.zero
  | cons b w ih =>
    intro hw
    simp only [List.sum_cons]
    exact S.add (hw b (by simp)).1 (ih fun x hx => hw x (by simp [hx]))

theorem subOfMem : ∀ (w : List Int) {a : Int}, (∀ b ∈ w, S.Atom b) → a ∈ w → S.mem (w.sum - a) := by
  intro w
  induction w with
  | nil => intro a _ h; simp at h
  | cons b w ih =>
    intro a hw h
    have hw' : ∀ x ∈ w, S.Atom x := fun x hx => hw x (by simp [hx])
    simp only [List.sum_cons]
    by_cases e : a = b
    · subst e; rw [show a + w.sum - a = w.sum by omega]; exact sumMemL w hw'
    · have h' : a ∈ w := by simp at h; rcases h with h | h; exact absurd h e; exact h
      rw [show b + w.sum - a = b + (w.sum - a) by omega]
      exact S.add (hw b (by simp)).1 (ih hw' h')

/-- The three residual atoms laid out as items `1..3` (position `X i`, depth `H i = hW (X i)`). -/
structure AtomItems (S : NS) (c k : Int) (X H : Nat → Nat) : Prop where
  x0 : X 0 = 1
  h0 : H 0 = 0
  atom : ∀ i, 1 ≤ i → i ≤ 3 → S.Atom ((X i : Int)*c - (H i : Int)*k)
  depth : ∀ i, 1 ≤ i → i ≤ 3 → H i = hW S c k (X i)
  cover : ∀ a, S.Atom a → a ≠ c → a ≠ k → ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ a = (X i : Int)*c - (H i : Int)*k

section bag
variable {c k : Int} {X H : Nat → Nat}

/-- a list of residual atoms is a typed bag with the right linear value. -/
theorem bagList (A : AtomItems S c k X H) : ∀ (w : List Int), (∀ b ∈ w, S.Atom b ∧ b ≠ c ∧ b ≠ k) →
    ∃ B : List Nat, Typed 3 B ∧ (wt X B : Int)*c - (val H B : Int)*k = w.sum := by
  intro w
  induction w with
  | nil => intro _; exact ⟨[], typed_nil 3, by simp⟩
  | cons b w ih =>
    intro hw
    obtain ⟨B, tB, eB⟩ := ih fun x hx => hw x (by simp [hx])
    obtain ⟨hb, bc, bk⟩ := hw b (by simp)
    obtain ⟨i, i1, i3, ei⟩ := A.cover b hb bc bk
    refine ⟨i :: B, ?_, ?_⟩
    · intro j hj; simp at hj; rcases hj with hj | hj; omega; exact tB j hj
    · simp only [wt_cons, val_cons, List.sum_cons]; push_cast
      rw [Int.add_mul, Int.add_mul, ← eB, ei]; omega

/-- a pure `v_t` is a bag of weight `t + j·k` and value `hW t + j·c`. -/
theorem bagOf (A : AtomItems S c k X H) (hc : S.Atom c) (hk : S.Atom k)
    (cop : Nat.gcd k.toNat c.toNat = 1) {t : Nat} (tk : t < k.toNat)
    (hp : Pure S k c ((t:Int)*c - (hW S c k t : Int)*k)) :
    ∃ B : List Nat, ∃ j : Nat, Typed 3 B ∧ wt X B = t + j*k.toNat ∧ val H B = hW S c k t + j*c.toNat := by
  have cp := hc.2.1; have kp := hk.2.1
  have kt : (k.toNat : Int) = k := Int.toNat_of_nonneg (by omega)
  have ct : (c.toNat : Int) = c := Int.toNat_of_nonneg (by omega)
  obtain ⟨w, hw, sw⟩ := S.factor hp.1.1
  have res : ∀ b ∈ w, S.Atom b ∧ b ≠ c ∧ b ≠ k := by
    intro b hb
    refine ⟨hw b hb, fun e => ?_, fun e => ?_⟩
    · subst e; apply hp.1.2; rw [← sw]; exact subOfMem w hw hb
    · subst e; apply hp.2; unfold Uses; rw [← sw]; exact subOfMem w hw hb
  obtain ⟨B, tB, eB⟩ := bagList A w res
  rw [sw] at eB
  -- (W - t) c = (V - h) k
  have key : ((wt X B : Int) - t)*c = ((val H B : Int) - hW S c k t)*k := by
    rw [Int.sub_mul, Int.sub_mul]; omega
  by_cases ge : t ≤ wt X B
  · have hV : hW S c k t ≤ val H B := by
      apply Classical.byContradiction; intro hl
      have h1 : 0 ≤ ((wt X B : Int) - t)*c := Int.mul_nonneg (by omega) (by omega)
      have h2 : ((val H B : Int) - hW S c k t)*k < 0 := Int.mul_neg_of_neg_of_pos (by omega) kp
      omega
    have keyN : (wt X B - t) * c.toNat = (val H B - hW S c k t) * k.toNat := by
      have : (((wt X B - t) * c.toNat : Nat) : Int) = (((val H B - hW S c k t) * k.toNat : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul, show ((wt X B - t : Nat) : Int) = wt X B - t by omega,
          show ((val H B - hW S c k t : Nat) : Int) = val H B - hW S c k t by omega, kt, ct]; exact key
      exact_mod_cast this
    have d : k.toNat ∣ c.toNat * (wt X B - t) := ⟨val H B - hW S c k t, by rw [Nat.mul_comm, keyN, Nat.mul_comm]⟩
    obtain ⟨j, hj⟩ := euclidNat cop d
    refine ⟨B, j, tB, by rw [Nat.mul_comm] at hj; omega, ?_⟩
    have e2 : (val H B - hW S c k t) * k.toNat = (j * c.toNat) * k.toNat := by
      rw [← keyN, hj]; rw [Nat.mul_comm k.toNat j, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm k.toNat]
    have := Nat.eq_of_mul_eq_mul_right (by omega) e2
    omega
  · exfalso
    have keyN : (t - wt X B) * c.toNat = (hW S c k t - val H B) * k.toNat := by
      have hV : val H B ≤ hW S c k t := by
        apply Classical.byContradiction; intro hl
        have h1 : ((wt X B : Int) - t)*c < 0 := Int.mul_neg_of_neg_of_pos (by omega) cp
        have h2 : 0 ≤ ((val H B : Int) - hW S c k t)*k := Int.mul_nonneg (by omega) (by omega)
        omega
      have : (((t - wt X B) * c.toNat : Nat) : Int) = (((hW S c k t - val H B) * k.toNat : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul, show ((t - wt X B : Nat) : Int) = t - wt X B by omega,
          show ((hW S c k t - val H B : Nat) : Int) = hW S c k t - val H B by omega, kt, ct]
        rw [Int.sub_mul, Int.sub_mul] at key ⊢; omega
      exact_mod_cast this
    have d : k.toNat ∣ c.toNat * (t - wt X B) := ⟨hW S c k t - val H B, by rw [Nat.mul_comm, keyN, Nat.mul_comm]⟩
    have := Nat.le_of_dvd (by omega) (euclidNat cop d)
    omega
end bag

section close
variable {c k g η θ n m : Int} {X H : Nat → Nat}

/-- items for the residual atoms forbid wraps among pure walk elements. -/
theorem noWrapOfItems (t : S.AlignedNG c k g η θ n m) (h : η = S.F)
    (cop : Nat.gcd k.toNat c.toNat = 1) (A : AtomItems S c k X H) (I : Items X H 3) :
    ∀ y z t' : Nat, IsWrap k.toNat c.toNat (hW S c k) y z t' →
      Pure S k c ((y:Int)*c - (hW S c k y : Int)*k) → Pure S k c ((z:Int)*c - (hW S c k z : Int)*k) →
      False := by
  intro y z t' w py pz
  obtain ⟨L, l2, _, W, last⟩ := walkOf t h cop
  obtain ⟨By, jy, ty, wy, vy⟩ := bagOf A t.left t.right cop w.1 py
  obtain ⟨Bz, jz, tz, wz, vz⟩ := bagOf A t.left t.right cop w.2.1 pz
  exact noWrapBags W last I (fun i i1 i3 => by rw [A.depth i i1 i3]; exact Nat.le_refl _)
    (by rw [Nat.max_def]; split <;> omega) w ty tz wy vy wz vz

/-- positions and depths of the three residual atoms. -/
theorem atomItemsExist (five : S.Five) (t : S.AlignedNG c k g η θ n m) (h : η = S.F)
    (cop : Nat.gcd k.toNat c.toNat = 1) : ∃ X H : Nat → Nat, AtomItems S c k X H := by
  have hc := t.left; have hk := t.right; have lt := t.lt; have cp := hc.2.1
  have cop' : Nat.gcd c.natAbs (c-k).natAbs = 1 := by rw [copEquiv cp lt]; exact cop
  obtain ⟨L, D, _⟩ := fSet t h cop'
  have nb := D.nBound
  obtain ⟨a1, a2, a3, h1, h2, h3, c1, k1, c2, k2, c3, k3, _, _, _, cover⟩ :=
    residual3 five hc hk (by omega)
  -- a residual atom has a walk position and depth
  have posAtom : ∀ a, S.Atom a → a ≠ c → a ≠ k →
      ∃ p d : Nat, a = (p:Int)*c - (d:Int)*k ∧ d = hW S c k p := by
    intro a ha ac ak
    have pa := D.atomPure ha ak ac
    obtain ⟨d, hd, ed⟩ := D.depOf pa
    obtain ⟨_, z, ez⟩ := D.ptSpec hd
    rw [← ed] at ez
    have s0 := D.posNonneg pa (t := (d:Int)) (z := z) (by omega) ez D.mpos
    obtain ⟨_, hh⟩ := walkPos hc hk ⟨pa.1.1, pa.2⟩ (by omega) (by omega) s0 ez
    refine ⟨((d:Int) + z).toNat, d, ?_, by omega⟩
    rw [Int.toNat_of_nonneg s0, ez, Int.mul_sub, Int.add_mul]; rw [Int.mul_comm (d:Int) c]; omega
  obtain ⟨p1, d1, e1, f1⟩ := posAtom a1 h1 c1 k1
  obtain ⟨p2, d2, e2, f2⟩ := posAtom a2 h2 c2 k2
  obtain ⟨p3, d3, e3, f3⟩ := posAtom a3 h3 c3 k3
  let X : Nat → Nat := fun i => if i = 1 then p1 else if i = 2 then p2 else if i = 3 then p3 else 1
  let H : Nat → Nat := fun i => if i = 1 then d1 else if i = 2 then d2 else if i = 3 then d3 else 0
  refine ⟨X, H, ⟨by simp [X], by simp [H], ?_, ?_, ?_⟩⟩
  · intro i i1 i3
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · simp [X, H]; rw [← e1]; exact h1
    · simp [X, H]; rw [← e2]; exact h2
    · simp [X, H]; rw [← e3]; exact h3
  · intro i i1 i3
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · simp [X, H]; exact f1
    · simp [X, H]; exact f2
    · simp [X, H]; exact f3
  · intro a ha ac ak
    rcases cover a ha with e | e | e | e | e
    · exact absurd e ac
    · exact absurd e ak
    · exact ⟨1, by omega, by omega, by simp [X, H]; rw [e, e1]⟩
    · exact ⟨2, by omega, by omega, by simp [X, H]; rw [e, e2]⟩
    · exact ⟨3, by omega, by omega, by simp [X, H]; rw [e, e3]⟩
end close

/-- The η=F obligation reduced to coprimality and the chain property (refinability) of the atoms. -/
def RefineHyp116N : Prop := ∀ T : NS, T.Five → T.NG → ¬ T.Bound 4 → ∀ c k g η θ n m : Int,
  T.AlignedNG c k g η θ n m → η = T.F →
  (∀ p, T.ExternalNG g p → ¬ (T.Missing p ∧ T.Missing (η-p))) →
  Nat.gcd k.toNat c.toNat = 1 ∧ ∃ X H : Nat → Nat, AtomItems T c k X H ∧ Items X H 3

theorem walkHypOfRefine (R : RefineHyp116N) : WalkHyp116N := by
  intro T five ng b c k g η θ n m t h v
  obtain ⟨cop, X, H, A, I⟩ := R T five ng b c k g η θ n m t h v
  exact ⟨cop, noWrapOfItems t h cop A I⟩

theorem alignedVisibleOfRefine (R : RefineHyp116N) : AlignedVisible107 :=
  alignedVisibleOfWalk (walkHypOfRefine R)
end P20.NS
