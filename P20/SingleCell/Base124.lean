module

public import P20.Owned.Count120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS)

/-!
# E124P Base: Primitives for E120-P (Paired-cell exclusion)

Reusable arithmetic, critical-multiple, surplus/exclusive-column, and counting lemmas
on top of `Count120` (E120A), plus the symmetric `Paired124` configuration.
-/

/-! ## 1. Basic atom, membership, and critical-multiple helpers -/

theorem atomNoSum124 {d u v : Int} (hd : S.Atom d) (hu : S.mem u) (hv : S.mem v)
    (pu : 0 < u) (pv : 0 < v) (e : d = u + v) : False := by
  have := hd.2.2 u v hu hv e
  omega

theorem atomNoDiffMult124 {a b d m : Int} (ha : S.Atom a) (hb : S.Atom b) (hd : S.Atom d)
    (ne : a ≠ b) (e : a - b = m * d) : False := by
  have pd := hd.2.1
  by_cases h : 0 ≤ m
  · have hm : 1 ≤ m := by
      by_cases z : m = 0
      · subst z; simp at e; omega
      · omega
    have mpos : 0 < m * d := by
      have := Int.mul_le_mul_of_nonneg_right hm (by omega : (0 : Int) ≤ d)
      simp at this; omega
    exact S.atomNoSum124 ha hb.1 (S.scaleMem hd.1 h) hb.2.1 mpos (by omega)
  · have hm : 1 ≤ -m := by omega
    have mpos : 0 < (-m) * d := by
      have := Int.mul_le_mul_of_nonneg_right hm (by omega : (0 : Int) ≤ d)
      simp at this; omega
    exact S.atomNoSum124 hb ha.1 (S.scaleMem hd.1 (by omega : 0 ≤ -m)) ha.2.1 mpos
      (by have : (-m) * d = -(m * d) := Int.neg_mul m d; omega)

theorem usesOfScale124 {v y u c : Int} (hy : S.Atom y) (hc : 1 ≤ c) (hu : S.mem u)
    (e : v = c * y + u) : S.Uses v y := by
  unfold Uses
  exact S.via (S.add (S.scaleMem hy.1 (n := c - 1) (by omega)) hu)
    (by rw [Int.sub_mul, Int.one_mul]; omega)

theorem usesOfAdd124 {v y u : Int} (hu : S.mem u) (e : v = u + y) : S.Uses v y := by
  unfold Uses
  exact S.via hu (by omega)

theorem critGeTwo124 {z : Int} {α : Nat} (hz : S.Atom z) (c : S.Critical z α) : 2 ≤ α := by
  obtain ⟨hpos, w, hw, hnz⟩ := c.1
  by_cases h1 : α = 1
  · subst h1
    have mz1 : mult z 1 = z := by rw [multValue]; simp
    rw [mz1] at hw
    cases w with
    | nil => have : (0 : Int) = z := hw.2; have := hz.2.1; omega
    | cons b w' =>
      have hb := hw.1 b (by simp)
      have ub : S.Uses z b := (S.fullSupport hb).mpr ⟨b :: w', hw, by simp⟩
      have eq := S.atomOnly hz b hb ub
      subst eq; exact (hnz (by simp)).elim
  · omega

theorem critExistsNat124 {z y : Int} (hz : S.Atom z) (hy : S.Atom y) (ne : y ≠ z) :
    ∃ β : Nat, 1 ≤ β ∧ S.Critical z (β + 1) := by
  obtain ⟨α, c⟩ := S.criticalExists hz hy ne
  have h2 := S.critGeTwo124 hz c
  refine ⟨α - 1, by omega, ?_⟩
  rwa [show α - 1 + 1 = α by omega]

theorem critUsesOther124 {z : Int} {α : Nat} (hz : S.Atom z) (c : S.Critical z α) :
    ∃ y, S.Atom y ∧ y ≠ z ∧ S.Uses (mult z α) y := by
  obtain ⟨hpos, w, hw, hnz⟩ := c.1
  cases w with
  | nil =>
    have e : mult z α = 0 := hw.2.symm
    rw [multValue] at e
    have pz := hz.2.1
    have : (1 : Int) ≤ (α : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_right this (by omega : (0 : Int) ≤ z)
    simp at this; omega
  | cons b w' =>
    have hb := hw.1 b (by simp)
    have ne : b ≠ z := fun h => hnz (by simp [h])
    exact ⟨b, hb, ne, (S.fullSupport hb).mpr ⟨b :: w', hw, by simp⟩⟩

theorem critGeOfUses124 {z y m : Int} {α : Nat} (_hz : S.Atom z) (hy : S.Atom y) (ne : y ≠ z)
    (c : S.Critical z α) (hm : 0 ≤ m) (u : S.Uses (m * z) y) : (α : Int) ≤ m := by
  by_cases hlt : m < (α : Int)
  · exfalso
    have mt : m.toNat < α := by omega
    have eq : mult z m.toNat = m * z := by
      rw [multValue]; rw [show (m.toNat : Int) = m by omega]
    have s := S.shortSingle c mt y hy (eq ▸ u)
    exact ne s
  · omega

theorem critSubUses124 {z m u v y : Int} {α : Nat} (hz : S.Atom z)
    (hm : (α : Int) ≤ m) (hu : S.mem u) (e : v = m * z + u)
    (uy : S.Uses (mult z α) y) : S.Uses v y := by
  unfold Uses at uy ⊢
  have diff : S.mem ((m - (α : Int)) * z) := S.scaleMem hz.1 (by omega)
  have mv := multValue z α
  exact S.via (S.add (S.add uy diff) hu) (by rw [Int.sub_mul] at *; omega)

theorem critPureWord124 {z l : Int} {α : Nat} (hz : S.Atom z) (hl : S.Atom l)
    (c : S.Critical z α)
    (only : ∀ y, S.Atom y → S.Uses (mult z α) y → y = z ∨ y = l) :
    ∃ u : Nat, 0 < u ∧ mult z α = mult l u := by
  obtain ⟨hpos, w, hw, hnz⟩ := c.1
  have allL : ∀ b ∈ w, b = l := by
    intro b hb
    have ab := hw.1 b hb
    have ub : S.Uses (mult z α) b := (S.fullSupport ab).mpr ⟨w, hw, hb⟩
    rcases only b ab ub with rfl | rfl
    · exact absurd hb hnz
    · rfl
  have sumL : ∀ v : List Int, (∀ b ∈ v, b = l) → v.sum = mult l v.length := by
    intro v
    induction v with
    | nil => intro _; rfl
    | cons a t ih =>
      intro h
      have ha : a = l := h a (by simp)
      have ht := ih (fun b hb => h b (by simp [hb]))
      rw [List.sum_cons, List.length_cons, nextMult, ha, ht]
      omega
  have eq := hw.2.symm.trans (sumL w allL)
  have uPos : 0 < w.length := by
    cases w with
    | nil =>
      rw [List.length_nil, zeroMult, multValue] at eq
      have pz := hz.2.1
      have : (1 : Int) ≤ (α : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_right this (by omega : (0 : Int) ≤ z)
      simp at this; omega
    | cons _ _ => simp
  exact ⟨w.length, uPos, eq⟩

/-- Two-support critical multiple lemma (E88 paired_x_v3 §1):
    if `U(C_z) ⊆ {z, l}` with `l ≠ z`, then `C_z = C_l`. -/
theorem critTwo124 {z l : Int} {α β : Nat} (hz : S.Atom z) (hl : S.Atom l) (ne : z ≠ l)
    (cz : S.Critical z α) (cl : S.Critical l β)
    (only : ∀ y, S.Atom y → S.Uses (mult z α) y → y = z ∨ y = l) :
    mult z α = mult l β := by
  obtain ⟨u, uPos, eqZ⟩ := S.critPureWord124 hz hl cz only
  have uz : S.Uses (mult l u) z := by
    rw [← eqZ]
    have h2 := S.critGeTwo124 hz cz
    exact S.usesOfScale124 hz (c := (α : Int)) (u := 0) (by omega) S.zero
      (by rw [multValue]; omega)
  have uGe : β ≤ u := by
    have := S.critGeOfUses124 hl hz ne cl (by omega : (0 : Int) ≤ (u : Int))
      (by rwa [← multValue l u])
    omega
  have onlyL : ∀ y, S.Atom y → S.Uses (mult l β) y → y = l ∨ y = z := by
    intro y hy uy
    have uy' : S.Uses (mult z α) y := by
      rw [eqZ]
      unfold Uses at uy ⊢
      exact S.via (S.add uy (S.diffMult hl.1 uGe)) (by omega)
    exact (only y hy uy').symm
  obtain ⟨v, vPos, eqL⟩ := S.critPureWord124 hl hz cl onlyL
  have ul : S.Uses (mult z v) l := by
    rw [← eqL]
    have h2 := S.critGeTwo124 hl cl
    exact S.usesOfScale124 hl (c := (β : Int)) (u := 0) (by omega) S.zero
      (by rw [multValue]; omega)
  have vGe : α ≤ v := by
    have := S.critGeOfUses124 hz hl (Ne.symm ne) cz (by omega : (0 : Int) ≤ (v : Int))
      (by rwa [← multValue z v])
    omega
  have le1 : mult l β ≤ mult z α := by
    rw [eqZ]
    have := S.pos (S.diffMult hl.1 uGe)
    omega
  have le2 : mult z α ≤ mult l β := by
    rw [eqL]
    have := S.pos (S.diffMult hz.1 vGe)
    omega
  omega

theorem critNotTwo124 {z l : Int} {α β : Nat} (hz : S.Atom z) (hl : S.Atom l) (ne : z ≠ l)
    (cz : S.Critical z α) (cl : S.Critical l β)
    (ex : ∃ y, S.Atom y ∧ y ≠ z ∧ y ≠ l ∧ S.Uses (mult z α) y) :
    ¬ (∀ y, S.Atom y → S.Uses (mult l β) y → y = l ∨ y = z) := by
  intro only
  have eq := S.critTwo124 hl hz (Ne.symm ne) cl cz only
  obtain ⟨y, hy, yz, yl, uy⟩ := ex
  rw [← eq] at uy
  rcases only y hy uy with rfl | rfl
  · exact yl rfl
  · exact yz rfl

/-- If `C_x` uses two distinct atoms `a, b` besides `x`, then no value with support `{x, h}`
    can be a pure power of `x` or of `h`. -/
theorem noPureWithX124 {x a b h v : Int} {α β : Nat}
    (hx : S.Atom x) (ha : S.Atom a) (hb : S.Atom b) (hh : S.Atom h)
    (ax : a ≠ x) (bx : b ≠ x) (ab : a ≠ b) (hxne : h ≠ x)
    (cx : S.Critical x α) (ch : S.Critical h β)
    (uxa : S.Uses (mult x α) a) (uxb : S.Uses (mult x α) b)
    (only : ∀ y, S.Atom y → S.Uses v y → y = x ∨ y = h)
    (ux : S.Uses v x) (uh : S.Uses v h) :
    (∀ n : Int, v = n * x → 0 ≤ n → False) ∧ (∀ n : Int, v = n * h → 0 ≤ n → False) := by
  have exC : ∃ y, S.Atom y ∧ y ≠ x ∧ y ≠ h ∧ S.Uses (mult x α) y := by
    by_cases ha' : a = h
    · exact ⟨b, hb, bx, by omega, uxb⟩
    · exact ⟨a, ha, ax, ha', uxa⟩
  constructor
  · intro n ev hn
    have ge : (α : Int) ≤ n := S.critGeOfUses124 hx hh hxne cx hn (ev ▸ uh)
    obtain ⟨y, hy, yx, yh, uy⟩ := exC
    have uyv : S.Uses v y := S.critSubUses124 hx ge S.zero (by omega) uy
    rcases only y hy uyv with rfl | rfl
    · exact yx rfl
    · exact yh rfl
  · intro n ev hn
    have ge : (β : Int) ≤ n := S.critGeOfUses124 hh hx (Ne.symm hxne) ch hn (ev ▸ ux)
    have onlyH : ∀ y, S.Atom y → S.Uses (mult h β) y → y = h ∨ y = x := by
      intro y hy uy
      exact (only y hy (S.critSubUses124 hh ge S.zero (by omega) uy)).symm
    exact S.critNotTwo124 hx hh (Ne.symm hxne) cx ch exC onlyH

/-! ## 2. Support cardinality, surplus, and three-colour exclusive-column counting -/

theorem occGeThree124 {g : List Int} {v a b c : Int} (nd : g.Nodup)
    (ma : a ∈ g) (mb : b ∈ g) (mc : c ∈ g)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ua : S.Uses v a) (ub : S.Uses v b) (uc : S.Uses v c) :
    3 ≤ S.occ g v := by
  have e := numExact (l := g) (d := [a, b, c]) (q := fun z => z = a ∨ z = b ∨ z = c) nd (by
    intro z; constructor
    · intro m; simp at m; rcases m with rfl | rfl | rfl
      · exact ⟨ma, .inl rfl⟩
      · exact ⟨mb, .inr (.inl rfl)⟩
      · exact ⟨mc, .inr (.inr rfl)⟩
    · rintro ⟨_, h⟩; simp; exact h) (by simp [ab, ac, bc])
  have m := numMono (l := g) (q := fun z => z = a ∨ z = b ∨ z = c) (r := S.Uses v)
    (fun z _ h => by rcases h with rfl | rfl | rfl <;> assumption)
  simp at e; unfold occ; omega

theorem occGeFour124 {g : List Int} {v a b c d : Int} (nd : g.Nodup)
    (ma : a ∈ g) (mb : b ∈ g) (mc : c ∈ g) (md : d ∈ g)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ua : S.Uses v a) (ub : S.Uses v b) (uc : S.Uses v c) (ud : S.Uses v d) :
    4 ≤ S.occ g v := by
  have e := numExact (l := g) (d := [a, b, c, d])
    (q := fun z => z = a ∨ z = b ∨ z = c ∨ z = d) nd (by
    intro z; constructor
    · intro m; simp at m; rcases m with rfl | rfl | rfl | rfl
      · exact ⟨ma, .inl rfl⟩
      · exact ⟨mb, .inr (.inl rfl)⟩
      · exact ⟨mc, .inr (.inr (.inl rfl))⟩
      · exact ⟨md, .inr (.inr (.inr rfl))⟩
    · rintro ⟨_, h⟩; simp; exact h) (by simp [ab, ac, ad, bc, bd, cd])
  have m := numMono (l := g) (q := fun z => z = a ∨ z = b ∨ z = c ∨ z = d) (r := S.Uses v)
    (fun z _ h => by rcases h with rfl | rfl | rfl | rfl <;> assumption)
  simp at e; unfold occ; omega

theorem valGeTwiceOcc124 (g : List Int) (r i : Int) :
    2 * S.occ g (r + i) ≤ S.val113 g r i := by
  unfold occ num val113
  rw [← totMul]
  apply totLe
  intro j _
  unfold weight113
  have := bitBounds (S.pureReturn r i ∧ i ≠ j ∧ S.P (r + i - j))
  have := bitBounds (S.pureReturn r i ∧ i ≠ j ∧ S.P (r + i - j) ∧ r + i - j ≠ S.F - r)
  omega

theorem surplusGeOneRow124 {g : List Int} {r i : Int} (_nd : g.Nodup) (mi : i ∈ g) :
    max 0 (S.val113 g r i - 4) ≤ S.surplus113 g r := by
  unfold surplus113
  rw [totPerm (List.perm_cons_erase mi), totCons]
  have rest : 0 ≤ tot (g.erase i) (fun j => max 0 (S.val113 g r j - 4)) := by
    have := totLe (l := g.erase i) (w := fun _ => (0 : Int))
      (v := fun j => max 0 (S.val113 g r j - 4)) (fun _ _ => Int.le_max_left _ _)
    rw [totConst] at this; omega
  omega

theorem surplusGeTwoRows124 {g : List Int} {r i1 i2 : Int} (_nd : g.Nodup)
    (m1 : i1 ∈ g) (m2 : i2 ∈ g) (ne : i1 ≠ i2) :
    max 0 (S.val113 g r i1 - 4) + max 0 (S.val113 g r i2 - 4) ≤ S.surplus113 g r := by
  unfold surplus113
  have p1 := List.perm_cons_erase m1
  have m2' : i2 ∈ g.erase i1 := (List.mem_erase_of_ne (Ne.symm ne)).mpr m2
  have p2 := (List.perm_cons_erase m2').cons i1
  rw [totPerm (p1.trans p2), totCons, totCons]
  have rest : 0 ≤ tot ((g.erase i1).erase i2) (fun j => max 0 (S.val113 g r j - 4)) := by
    have := totLe (l := (g.erase i1).erase i2) (w := fun _ => (0 : Int))
      (v := fun j => max 0 (S.val113 g r j - 4)) (fun _ _ => Int.le_max_left _ _)
    rw [totConst] at this; omega
  omega

theorem exGeTwoOfFour124 {l g : List Int} {r i : Int} (t : S.LargeAS l g) (nc : S.NoCross)
    (hr : S.P r) (mi : i ∈ g) (h4 : 4 ≤ S.occ g (r + i)) :
    2 ≤ num g (S.exclusive113 r) := by
  obtain ⟨idE, hs⟩ := S.identity117 t nc hr
  have hv := S.valGeTwiceOcc124 g r i
  have h1 := S.surplusGeOneRow124 t.nd mi (r := r)
  have hq := S.surplusNonneg117 g (S.F - r)
  by_cases mid : r = S.F - r
  · rw [if_pos mid] at idE; omega
  · rw [if_neg mid] at idE; omega

theorem exGeTwoOfTwoThree124 {l g : List Int} {r i1 i2 : Int} (t : S.LargeAS l g) (nc : S.NoCross)
    (hr : S.P r) (m1 : i1 ∈ g) (m2 : i2 ∈ g) (ne : i1 ≠ i2)
    (h1 : 3 ≤ S.occ g (r + i1)) (h2 : 3 ≤ S.occ g (r + i2)) :
    2 ≤ num g (S.exclusive113 r) := by
  obtain ⟨idE, hs⟩ := S.identity117 t nc hr
  have hv1 := S.valGeTwiceOcc124 g r i1
  have hv2 := S.valGeTwiceOcc124 g r i2
  have hrow := S.surplusGeTwoRows124 t.nd m1 m2 ne (r := r)
  have hq := S.surplusNonneg117 g (S.F - r)
  by_cases mid : r = S.F - r
  · rw [if_pos mid] at idE; omega
  · rw [if_neg mid] at idE; omega

theorem exGeThreeOfSameColour124 {l g : List Int} {r1 r2 i1 i2 : Int}
    (t : S.LargeAS l g) (nc : S.NoCross)
    (hr1 : S.P r1) (same : r2 = r1 ∨ r2 = S.F - r1)
    (m1 : i1 ∈ g) (m2 : i2 ∈ g) (ne : i1 ≠ i2)
    (h4 : 4 ≤ S.occ g (r1 + i1)) (h3 : 3 ≤ S.occ g (r2 + i2)) :
    3 ≤ num g (S.exclusive113 r1) := by
  obtain ⟨idE, hs⟩ := S.identity117 t nc hr1
  have hv1 := S.valGeTwiceOcc124 g r1 i1
  have hv2 := S.valGeTwiceOcc124 g r2 i2
  have hq := S.surplusNonneg117 g (S.F - r1)
  rcases same with e | e
  · rw [e] at hv2 h3
    have hrow := S.surplusGeTwoRows124 t.nd m1 m2 ne (r := r1)
    by_cases mid : r1 = S.F - r1
    · rw [if_pos mid] at idE; omega
    · rw [if_neg mid] at idE; omega
  · rw [e] at hv2 h3
    by_cases mid : r1 = S.F - r1
    · rw [← mid] at hv2 h3
      have hrow := S.surplusGeTwoRows124 t.nd m1 m2 ne (r := r1)
      rw [if_pos mid] at idE; omega
    · have ha := S.surplusGeOneRow124 t.nd m1 (r := r1)
      have hb := S.surplusGeOneRow124 t.nd m2 (r := S.F - r1)
      rw [if_neg mid] at idE; omega

theorem exclusiveDisjoint124 {r1 r2 z : Int}
    (e1 : S.exclusive113 r1 z) (e2 : S.exclusive113 r2 z) :
    r2 = r1 ∨ r2 = S.F - r1 := by
  obtain ⟨_, ⟨q, i, oq, eq⟩, _⟩ := e2
  have h := e1.2.2 q i eq
  rcases oq with rfl | rfl
  · exact h
  · rcases h with h | h
    · right; omega
    · left; omega

theorem exclusiveOwned124 {l g : List Int} {r : Int} (t : S.LargeAS l g) (nc : S.NoCross)
    (hr : S.P r) : 1 ≤ num g (S.exclusive113 r) := by
  have o := S.owned120 t nc
  by_cases le : r + r ≤ S.F
  · exact o r ((t.complete.2 r).mpr hr) le
  · have hr' := S.reflect t.asym hr
    have o' := o (S.F - r) ((t.complete.2 _).mpr hr') (by omega)
    have eq : num g (S.exclusive113 (S.F - r)) = num g (S.exclusive113 r) := by
      unfold num; apply totEq; intro z _
      congr 1; exact propext (S.exclusiveFlip117 z)
    omega

/-- Given any two labels `r1, r2`, there is a label in `l` belonging to a third colour. -/
theorem thirdColour124 {l g : List Int} {r1 r2 : Int} (t : S.LargeAS l g) :
    ∃ r3, S.P r3 ∧ r3 ≠ r1 ∧ r3 ≠ S.F - r1 ∧ r3 ≠ r2 ∧ r3 ≠ S.F - r2 := by
  have sub : num l (fun r => r = r1 ∨ r = S.F - r1 ∨ r = r2 ∨ r = S.F - r2) ≤ 4 := by
    have bound (c : Int) : num l (fun r => r = c) ≤ 1 :=
      numOne t.complete.1 (fun _ _ _ _ a b => a.trans b.symm)
    have le := totLe (l := l)
      (w := fun r => bit (r = r1 ∨ r = S.F - r1 ∨ r = r2 ∨ r = S.F - r2))
      (v := fun r => bit (r = r1) + bit (r = S.F - r1) + bit (r = r2) + bit (r = S.F - r2)) (by
      intro r _
      try dsimp only
      have b1 := bitBounds (r = r1)
      have b2 := bitBounds (r = S.F - r1)
      have b3 := bitBounds (r = r2)
      have b4 := bitBounds (r = S.F - r2)
      by_cases h : r = r1 ∨ r = S.F - r1 ∨ r = r2 ∨ r = S.F - r2
      · rw [hit h]
        rcases h with h1 | h2 | h3 | h4
        · rw [hit h1]; omega
        · rw [hit h2]; omega
        · rw [hit h3]; omega
        · rw [hit h4]; omega
      · rw [miss h]; omega)
    rw [totAdd, totAdd, totAdd] at le
    have b1 := bound r1; have b2 := bound (S.F - r1); have b3 := bound r2; have b4 := bound (S.F - r2)
    dsimp only [num] at b1 b2 b3 b4 ⊢
    omega
  have pos : 0 < num l (fun r => ¬ (r = r1 ∨ r = S.F - r1 ∨ r = r2 ∨ r = S.F - r2)) := by
    have split := totEq (l := l)
      (w := fun r => bit (r = r1 ∨ r = S.F - r1 ∨ r = r2 ∨ r = S.F - r2) +
        bit (¬ (r = r1 ∨ r = S.F - r1 ∨ r = r2 ∨ r = S.F - r2)))
      (v := fun _ => 1) (by
      intro r _; by_cases h : r = r1 ∨ r = S.F - r1 ∨ r = r2 ∨ r = S.F - r2 <;> simp [bit, h])
    rw [totAdd, totConst] at split
    dsimp only [num] at sub ⊢
    have := t.big
    omega
  obtain ⟨r3, mr3, nr3⟩ := (numPos t.complete.1).mp pos
  have h1 : r3 ≠ r1 := fun h => nr3 (.inl h)
  have h2 : r3 ≠ S.F - r1 := fun h => nr3 (.inr (.inl h))
  have h3 : r3 ≠ r2 := fun h => nr3 (.inr (.inr (.inl h)))
  have h4 : r3 ≠ S.F - r2 := fun h => nr3 (.inr (.inr (.inr h)))
  exact ⟨r3, (t.complete.2 r3).mp mr3, h1, h2, h3, h4⟩

/-- Exclusive columns of three distinct colours are pairwise disjoint and all non-empty. -/
theorem sumExclusiveThree124 {g : List Int} {r1 r2 r3 : Int}
    (d12 : r2 ≠ r1 ∧ r2 ≠ S.F - r1)
    (d13 : r3 ≠ r1 ∧ r3 ≠ S.F - r1)
    (d23 : r3 ≠ r2 ∧ r3 ≠ S.F - r2) :
    num g (S.exclusive113 r1) + num g (S.exclusive113 r2) + num g (S.exclusive113 r3) ≤
      num g S.FullAt := by
  unfold num
  rw [← totAdd, ← totAdd]
  apply totLe
  intro z _
  try dsimp only
  by_cases h1 : S.exclusive113 r1 z
  · have h2 : ¬ S.exclusive113 r2 z := fun e => by
      rcases S.exclusiveDisjoint124 h1 e with h | h
      · exact d12.1 h
      · exact d12.2 h
    have h3 : ¬ S.exclusive113 r3 z := fun e => by
      rcases S.exclusiveDisjoint124 h1 e with h | h
      · exact d13.1 h
      · exact d13.2 h
    have hf : S.FullAt z := by obtain ⟨_, ⟨q, i, _, eq⟩, _⟩ := h1; exact ⟨q, i, eq⟩
    rw [hit h1, miss h2, miss h3, hit hf]; omega
  · by_cases h2 : S.exclusive113 r2 z
    · have h3 : ¬ S.exclusive113 r3 z := fun e => by
        rcases S.exclusiveDisjoint124 h2 e with h | h
        · exact d23.1 h
        · exact d23.2 h
      have hf : S.FullAt z := by obtain ⟨_, ⟨q, i, _, eq⟩, _⟩ := h2; exact ⟨q, i, eq⟩
      rw [miss h1, hit h2, miss h3, hit hf]; omega
    · by_cases h3 : S.exclusive113 r3 z
      · have hf : S.FullAt z := by obtain ⟨_, ⟨q, i, _, eq⟩, _⟩ := h3; exact ⟨q, i, eq⟩
        rw [miss h1, miss h2, hit h3, hit hf]; omega
      · have := bitBounds (S.FullAt z)
        rw [miss h1, miss h2, miss h3]; omega

theorem fullAtBoundEmpty124 {g : List Int} {d : Int} (_t_nd : g.Nodup) (t_len : g.length = 5)
    (md : d ∈ g) (hd : ¬ S.FullAt d) : num g S.FullAt ≤ 4 := by
  unfold num
  rw [totPerm (List.perm_cons_erase md), totCons, miss hd, Int.zero_add]
  have le := (numBounds (g.erase d) S.FullAt).2
  unfold num at le
  have l' : (g.erase d).length = 4 := by rw [List.length_erase_of_mem md]; omega
  omega

theorem fullAtBoundThreeEmpty124 {g : List Int} {d1 d2 d3 : Int}
    (_nd : g.Nodup) (len : g.length = 5)
    (m1 : d1 ∈ g) (m2 : d2 ∈ g) (m3 : d3 ∈ g)
    (ne12 : d1 ≠ d2) (ne13 : d1 ≠ d3) (ne23 : d2 ≠ d3)
    (h1 : ¬ S.FullAt d1) (h2 : ¬ S.FullAt d2) (h3 : ¬ S.FullAt d3) :
    num g S.FullAt ≤ 2 := by
  have p1 := List.perm_cons_erase m1
  have m2' : d2 ∈ g.erase d1 := (List.mem_erase_of_ne (Ne.symm ne12)).mpr m2
  have p2 := (List.perm_cons_erase m2').cons d1
  have m3' : d3 ∈ (g.erase d1).erase d2 :=
    (List.mem_erase_of_ne (Ne.symm ne23)).mpr ((List.mem_erase_of_ne (Ne.symm ne13)).mpr m3)
  have p3 := ((List.perm_cons_erase m3').cons d2).cons d1
  have perm := p1.trans (p2.trans p3)
  unfold num
  rw [totPerm perm, totCons, totCons, totCons, miss h1, miss h2, miss h3]
  have le := (numBounds (((g.erase d1).erase d2).erase d3) S.FullAt).2
  unfold num at le
  have l' : (((g.erase d1).erase d2).erase d3).length = 2 := by
    have e := perm.length_eq
    simp at e; omega
  omega

theorem fullAtBoundTwoEmpty124 {g : List Int} {d1 d2 : Int}
    (_nd : g.Nodup) (len : g.length = 5)
    (m1 : d1 ∈ g) (m2 : d2 ∈ g) (ne12 : d1 ≠ d2)
    (h1 : ¬ S.FullAt d1) (h2 : ¬ S.FullAt d2) :
    num g S.FullAt ≤ 3 := by
  have p1 := List.perm_cons_erase m1
  have m2' : d2 ∈ g.erase d1 := (List.mem_erase_of_ne (Ne.symm ne12)).mpr m2
  have p2 := (List.perm_cons_erase m2').cons d1
  have perm := p1.trans p2
  unfold num
  rw [totPerm perm, totCons, totCons, miss h1, miss h2]
  have le := (numBounds ((g.erase d1).erase d2) S.FullAt).2
  unfold num at le
  have l' : ((g.erase d1).erase d2).length = 3 := by
    have e := perm.length_eq
    simp at e; omega
  omega

/-! ## 3. Symmetric paired-cell configuration `Paired124` -/

/-- A non-midpoint colour `{p, q}` appearing only in column `x`, with both complementary
    entries `p + a = q + b = mult x k = D_x` in column `x`.
    Completely symmetric in `(p, a) ↔ (q, b)` and in `c ↔ d`. -/
structure Paired124 (l g : List Int) (p q x a b c d : Int) (k : Nat) : Prop where
  t : S.LargeAS l g
  nc : S.NoCross
  fr : S.Frame x a b c d
  hp : S.P p
  hq : S.P q
  pq : p + q = S.F
  ne : p ≠ q
  onlyCol : ∀ z, S.Atom z → (∃ h, S.Entry p h z) ∨ (∃ h, S.Entry q h z) → z = x
  exX : S.exclusive113 p x
  ea : S.Entry p a x
  eb : S.Entry q b x
  critX : S.Critical x (k + 1)
  hA : p + a = mult x k
  kGe : 2 ≤ k

variable {S}

namespace Paired124
variable {l g : List Int} {p q x a b c d : Int} {k : Nat}

theorem qEq (P : S.Paired124 l g p q x a b c d k) : q = S.F - p := by
  have := P.pq; omega

theorem pEq (P : S.Paired124 l g p q x a b c d k) : p = S.F - q := by
  have := P.pq; omega

theorem hB (P : S.Paired124 l g p q x a b c d k) : q + b = mult x k := by
  rw [← P.hA]
  exact S.sameColumn P.fr.ha P.eb P.ea

theorem memG (P : S.Paired124 l g p q x a b c d k) :
    x ∈ g ∧ a ∈ g ∧ b ∈ g ∧ c ∈ g ∧ d ∈ g :=
  ⟨(P.t.atoms x).mpr P.fr.ha, (P.t.atoms a).mpr P.fr.hx, (P.t.atoms b).mpr P.fr.hi,
   (P.t.atoms c).mpr P.fr.hj, (P.t.atoms d).mpr P.fr.hk⟩

theorem neAtoms (P : S.Paired124 l g p q x a b c d k) :
    (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) ∧
    (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧
    (b ≠ c ∧ b ≠ d) ∧ (c ≠ d) := by
  have nd := P.fr.nd
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at nd
  exact ⟨nd.1, nd.2.1, nd.2.2.1, nd.2.2.2.1⟩

/-- Swap `(p, a) ↔ (q, b)`. -/
theorem swapPQ (P : S.Paired124 l g p q x a b c d k) :
    S.Paired124 l g q p x b a c d k := by
  have fr' : S.Frame x b a c d := by
    refine ⟨P.fr.ha, P.fr.hi, P.fr.hx, P.fr.hj, P.fr.hk, ?_, ?_⟩
    · intro z hz
      rcases P.fr.gen z hz with h | h | h | h | h <;> simp [h]
    · exact (((List.Perm.swap b a [c, d]).cons x).nodup_iff.mp P.fr.nd)
  have ex' : S.exclusive113 q x := by
    rw [P.qEq]; exact (S.exclusiveFlip117 x).mpr P.exX
  exact ⟨P.t, P.nc, fr', P.hq, P.hp, by have := P.pq; omega, Ne.symm P.ne,
    fun z hz h => P.onlyCol z hz h.symm, ex', P.eb, P.ea, P.critX, P.hB, P.kGe⟩

/-- Swap `c ↔ d`. -/
theorem swapCD (P : S.Paired124 l g p q x a b c d k) :
    S.Paired124 l g p q x a b d c k := by
  have fr' : S.Frame x a b d c := by
    refine ⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hk, P.fr.hj, ?_, ?_⟩
    · intro z hz
      rcases P.fr.gen z hz with h | h | h | h | h <;> simp [h]
    · exact (((((List.Perm.swap d c []).cons b).cons a).cons x).nodup_iff.mp P.fr.nd)
  exact ⟨P.t, P.nc, fr', P.hp, P.hq, P.pq, P.ne, P.onlyCol, P.exX, P.ea, P.eb, P.critX, P.hA, P.kGe⟩

/-- Opposite uses `(p+i, j)` and `(q+j, i)` are mutually exclusive for `j ≠ i`. -/
theorem noBothUses (P : S.Paired124 l g p q x a b c d k) {i j : Int} (ne : j ≠ i)
    (u1 : S.Uses (p + i) j) (u2 : S.Uses (q + j) i) : False := by
  have b := S.pairBit120 P.t P.hp ne
  rw [← P.qEq] at b
  have := bitBounds (S.P (p + i - j))
  rw [hit u1, hit u2] at b
  omega

/-- If neither `p+i` uses `j` nor `q+j` uses `i` (`j ≠ i`), then `p+i-j ∈ P`. -/
theorem missingPF (P : S.Paired124 l g p q x a b c d k) {i j : Int} (ne : j ≠ i)
    (n1 : ¬ S.Uses (p + i) j) (n2 : ¬ S.Uses (q + j) i) : S.P (p + i - j) := by
  have b := S.pairBit120 P.t P.hp ne
  rw [← P.qEq, miss n1, miss n2] at b
  by_cases h : S.P (p + i - j)
  · exact h
  · rw [miss h] at b; omega

/-- Every row other than `p+a` is mixed (`2 ≤ occ`). -/
theorem occGeTwoP (P : S.Paired124 l g p q x a b c d k) {i : Int} (hi : S.Atom i) (ne : i ≠ a) :
    2 ≤ S.occ g (p + i) := by
  have rb := S.rowBit120 P.t P.hp hi
  have npr : ¬ S.pureReturn p i := by
    rintro ⟨z, hz, sg⟩
    have e : S.Entry p i z := ⟨P.hp, hi, sg⟩
    have zx := P.onlyCol z hz (.inl ⟨i, e⟩)
    subst zx
    have eq := S.sameColumn P.fr.ha e P.ea
    omega
  rw [miss npr] at rb; omega

/-- Every row other than `q+b` is mixed (`2 ≤ occ`). -/
theorem occGeTwoQ (P : S.Paired124 l g p q x a b c d k) {i : Int} (hi : S.Atom i) (ne : i ≠ b) :
    2 ≤ S.occ g (q + i) :=
  P.swapPQ.occGeTwoP hi ne

/-- If `2 ≤ occ g v` and three atoms `u1, u2, u3` of the five-atom list are excluded,
    then the remaining two atoms `y1, y2` are both used and exhaust the support of `v`. -/
theorem twoSupportOfForbid {v u1 u2 u3 y1 y2 : Int}
    (P : S.Paired124 l g p q x a b c d k)
    (nd5 : [u1, u2, u3, y1, y2].Nodup)
    (cov : ∀ z, z ∈ [u1, u2, u3, y1, y2] ↔ S.Atom z)
    (hge : 2 ≤ S.occ g v)
    (n1 : ¬ S.Uses v u1) (n2 : ¬ S.Uses v u2) (n3 : ¬ S.Uses v u3) :
    S.Uses v y1 ∧ S.Uses v y2 ∧ ∀ z, S.Atom z → S.Uses v z → z = y1 ∨ z = y2 := by
  have teq : tot g (fun z => bit (S.Uses v z)) =
      tot [u1, u2, u3, y1, y2] (fun z => bit (S.Uses v z)) := by
    have h := totBijection P.t.nd nd5 id (fun _ _ e => e) (by
      intro z
      rw [cov z]
      constructor
      · intro hz; exact ⟨z, (P.t.atoms z).mpr hz, rfl⟩
      · rintro ⟨w, mw, rfl⟩; exact (P.t.atoms w).mp mw) (fun z => bit (S.Uses v z))
    exact h
  unfold occ num at hge
  rw [teq, totCons, totCons, totCons, totCons, totCons, totNil,
    miss n1, miss n2, miss n3] at hge
  have b1 := bitBounds (S.Uses v y1)
  have b2 := bitBounds (S.Uses v y2)
  have uy1 : S.Uses v y1 := by
    by_cases h : S.Uses v y1; exact h; rw [miss h] at hge; omega
  have uy2 : S.Uses v y2 := by
    by_cases h : S.Uses v y2; exact h; rw [miss h] at hge; omega
  refine ⟨uy1, uy2, ?_⟩
  intro z hz uz
  have mz := (cov z).mpr hz
  simp at mz
  rcases mz with rfl | rfl | rfl | rfl | rfl
  · exact absurd uz n1
  · exact absurd uz n2
  · exact absurd uz n3
  · exact .inl rfl
  · exact .inr rfl

/-- Helper: any 5-element reordering of `{x, a, b, c, d}` covers `S.Atom`. -/
theorem covFrame (P : S.Paired124 l g p q x a b c d k) {u1 u2 u3 u4 u5 : Int}
    (hsub : ∀ z, z ∈ [u1, u2, u3, u4, u5] ↔ z ∈ [x, a, b, c, d]) :
    ∀ z, z ∈ [u1, u2, u3, u4, u5] ↔ S.Atom z := by
  intro z
  rw [hsub z]
  constructor
  · intro m; simp at m; rcases m with rfl | rfl | rfl | rfl | rfl
    · exact P.fr.ha
    · exact P.fr.hx
    · exact P.fr.hi
    · exact P.fr.hj
    · exact P.fr.hk
  · intro hz; rcases P.fr.gen z hz with rfl | rfl | rfl | rfl | rfl <;> simp

/-- Exact counting budget from `Count120.defect120`:
    missing pairs + total support excess = 2 (with `(a, b)` already contributing 1). -/
theorem budgetRaw (P : S.Paired124 l g p q x a b c d k) :
    tot g (fun i => num g (fun j => j ≠ i ∧ S.P (p + i - j))) +
      tot g (fun i => max 0 (S.occ g (p + i) - 2) + max 0 (S.occ g (q + i) - 2)) = 2 := by
  have d := S.defect120 P.t P.hp
  rw [← P.qEq] at d
  have lp := S.labelCols120 P.t P.hp
  have lq := S.labelCols120 P.t P.hq
  have mx := P.memG.1
  have colP : tot g (fun z => bit (∃ h, S.Entry p h z)) = 1 := by
    rw [totPerm (List.perm_cons_erase mx), totCons, hit ⟨a, P.ea⟩]
    have z0 := totEq (l := g.erase x) (w := fun z => bit (∃ h, S.Entry p h z)) (v := fun _ => 0) (by
      intro z mz
      have hne := ((List.Nodup.mem_erase_iff P.t.nd).mp mz).1
      have hz := (P.t.atoms z).mp ((List.Nodup.mem_erase_iff P.t.nd).mp mz).2
      exact miss (fun ex => hne (P.onlyCol z hz (.inl ex))))
    rw [z0, totConst]; omega
  have colQ : tot g (fun z => bit (∃ h, S.Entry q h z)) = 1 := by
    rw [totPerm (List.perm_cons_erase mx), totCons, hit ⟨b, P.eb⟩]
    have z0 := totEq (l := g.erase x) (w := fun z => bit (∃ h, S.Entry q h z)) (v := fun _ => 0) (by
      intro z mz
      have hne := ((List.Nodup.mem_erase_iff P.t.nd).mp mz).1
      have hz := (P.t.atoms z).mp ((List.Nodup.mem_erase_iff P.t.nd).mp mz).2
      exact miss (fun ex => hne (P.onlyCol z hz (.inr ex))))
    rw [z0, totConst]; omega
  rw [totAdd g (fun i => bit (S.pureReturn p i)) (fun i => bit (S.pureReturn q i)),
    lp, lq, colP, colQ] at d
  omega

/-- Excess-only sum over all 10 rows is at most 1; and if a non-`(a,b)` pair is missing, it is 0. -/
theorem totalExcessLeOne (P : S.Paired124 l g p q x a b c d k) :
    tot g (fun i => max 0 (S.occ g (p + i) - 2) + max 0 (S.occ g (q + i) - 2)) ≤ 1 := by
  have br := P.budgetRaw
  have ma := P.memG.2.1
  have mb := P.memG.2.2.1
  have ab := P.neAtoms.2.1.1
  have hab : b ≠ a ∧ S.P (p + a - b) := ⟨Ne.symm ab, by
    have : p + a - b = q := by have := P.hA; have := P.hB; omega
    rw [this]; exact P.hq⟩
  have mp1 : 1 ≤ tot g (fun i => num g (fun j => j ≠ i ∧ S.P (p + i - j))) := by
    rw [totPerm (List.perm_cons_erase ma), totCons]
    have h1 : 1 ≤ num g (fun j => j ≠ a ∧ S.P (p + a - j)) :=
      (numPos P.t.nd).mpr ⟨b, mb, hab⟩
    have h2 : 0 ≤ tot (g.erase a) (fun i => num g (fun j => j ≠ i ∧ S.P (p + i - j))) := by
      have := totLe (l := g.erase a) (w := fun _ => (0 : Int))
        (v := fun i => num g (fun j => j ≠ i ∧ S.P (p + i - j)))
        (fun i _ => (numBounds g _).1)
      rw [totConst] at this; omega
    omega
  omega

/-- Two distinct rows cannot both have `occ ≥ 3`. -/
theorem noTwoThreeRows (P : S.Paired124 l g p q x a b c d k) :
    (∀ i, i ∈ g → 3 ≤ S.occ g (p + i) → 3 ≤ S.occ g (q + i) → False) ∧
    (∀ i1 i2, i1 ∈ g → i2 ∈ g → i1 ≠ i2 → 3 ≤ S.occ g (p + i1) → 3 ≤ S.occ g (p + i2) → False) ∧
    (∀ i1 i2, i1 ∈ g → i2 ∈ g → i1 ≠ i2 → 3 ≤ S.occ g (q + i1) → 3 ≤ S.occ g (q + i2) → False) ∧
    (∀ i1 i2, i1 ∈ g → i2 ∈ g → i1 ≠ i2 → 3 ≤ S.occ g (p + i1) → 3 ≤ S.occ g (q + i2) → False) := by
  have ex := P.totalExcessLeOne
  have nn : ∀ i, 0 ≤ max 0 (S.occ g (p + i) - 2) + max 0 (S.occ g (q + i) - 2) := fun i => by omega
  have oneSum (i : Int) (mi : i ∈ g) :
      max 0 (S.occ g (p + i) - 2) + max 0 (S.occ g (q + i) - 2) ≤ 1 := by
    rw [totPerm (List.perm_cons_erase mi), totCons] at ex
    have r := totLe (l := g.erase i) (w := fun _ => (0 : Int))
      (v := fun j => max 0 (S.occ g (p + j) - 2) + max 0 (S.occ g (q + j) - 2)) (fun j _ => nn j)
    rw [totConst] at r; omega
  have twoSum (i1 i2 : Int) (m1 : i1 ∈ g) (m2 : i2 ∈ g) (ne : i1 ≠ i2) :
      (max 0 (S.occ g (p + i1) - 2) + max 0 (S.occ g (q + i1) - 2)) +
      (max 0 (S.occ g (p + i2) - 2) + max 0 (S.occ g (q + i2) - 2)) ≤ 1 := by
    have p1 := List.perm_cons_erase m1
    have m2' : i2 ∈ g.erase i1 := (List.mem_erase_of_ne (Ne.symm ne)).mpr m2
    have p2 := (List.perm_cons_erase m2').cons i1
    rw [totPerm (p1.trans p2), totCons, totCons] at ex
    have r := totLe (l := (g.erase i1).erase i2) (w := fun _ => (0 : Int))
      (v := fun j => max 0 (S.occ g (p + j) - 2) + max 0 (S.occ g (q + j) - 2)) (fun j _ => nn j)
    rw [totConst] at r; omega
  refine ⟨fun i mi h1 h2 => ?_, fun i1 i2 m1 m2 ne h1 h2 => ?_,
    fun i1 i2 m1 m2 ne h1 h2 => ?_, fun i1 i2 m1 m2 ne h1 h2 => ?_⟩
  · have := oneSum i mi; omega
  · have := twoSum i1 i2 m1 m2 ne; omega
  · have := twoSum i1 i2 m1 m2 ne; omega
  · have := twoSum i1 i2 m1 m2 ne; omega

/-- If some row has `occ ≥ 3`, then there is NO other missing pair besides `(a, b)`. -/
theorem noOtherMissingOfExcess (P : S.Paired124 l g p q x a b c d k)
    (he : ∃ i ∈ g, 3 ≤ S.occ g (p + i) ∨ 3 ≤ S.occ g (q + i))
    {i j : Int} (mi : i ∈ g) (mj : j ∈ g) (ne : j ≠ i) (nab : ¬ (i = a ∧ j = b)) :
    ¬ S.P (p + i - j) := by
  intro hpij
  have br := P.budgetRaw
  obtain ⟨r, mr, hr⟩ := he
  have hEx : 1 ≤ tot g (fun t => max 0 (S.occ g (p + t) - 2) + max 0 (S.occ g (q + t) - 2)) := by
    rw [totPerm (List.perm_cons_erase mr), totCons]
    have rest := totLe (l := g.erase r) (w := fun _ => (0 : Int))
      (v := fun t => max 0 (S.occ g (p + t) - 2) + max 0 (S.occ g (q + t) - 2))
      (fun _ _ => by omega)
    rw [totConst] at rest; omega
  have ma := P.memG.2.1
  have mb := P.memG.2.2.1
  have ab := P.neAtoms.2.1.1
  have hab : b ≠ a ∧ S.P (p + a - b) := ⟨Ne.symm ab, by
    have : p + a - b = q := by have := P.hA; have := P.hB; omega
    rw [this]; exact P.hq⟩
  have hM : 2 ≤ tot g (fun t => num g (fun s => s ≠ t ∧ S.P (p + t - s))) := by
    by_cases ia : i = a
    · subst i
      have jb : j ≠ b := fun h => nab ⟨rfl, h⟩
      rw [totPerm (List.perm_cons_erase ma), totCons]
      have h2 := twoLeNum120 (q := fun s => s ≠ a ∧ S.P (p + a - s)) P.t.nd mb mj hab ⟨ne, hpij⟩ (Ne.symm jb)
      have rest := totLe (l := g.erase a) (w := fun _ => (0 : Int))
        (v := fun t => num g (fun s => s ≠ t ∧ S.P (p + t - s))) (fun _ _ => (numBounds g _).1)
      rw [totConst] at rest; omega
    · have p1 := List.perm_cons_erase ma
      have mi' : i ∈ g.erase a := (List.mem_erase_of_ne ia).mpr mi
      have p2 := (List.perm_cons_erase mi').cons a
      rw [totPerm (p1.trans p2), totCons, totCons]
      have h1 : 1 ≤ num g (fun s => s ≠ a ∧ S.P (p + a - s)) := (numPos P.t.nd).mpr ⟨b, mb, hab⟩
      have h2 : 1 ≤ num g (fun s => s ≠ i ∧ S.P (p + i - s)) := (numPos P.t.nd).mpr ⟨j, mj, ⟨ne, hpij⟩⟩
      have rest := totLe (l := (g.erase a).erase i) (w := fun _ => (0 : Int))
        (v := fun t => num g (fun s => s ≠ t ∧ S.P (p + t - s))) (fun _ _ => (numBounds g _).1)
      rw [totConst] at rest; omega
  omega

/-- Two distinct non-`(a,b)` pairs cannot both be missing. -/
theorem noTwoOtherMissing (P : S.Paired124 l g p q x a b c d k)
    {i1 j1 i2 j2 : Int} (mi1 : i1 ∈ g) (mj1 : j1 ∈ g) (mi2 : i2 ∈ g) (mj2 : j2 ∈ g)
    (ne1 : j1 ≠ i1) (ne2 : j2 ≠ i2)
    (nab1 : ¬ (i1 = a ∧ j1 = b)) (nab2 : ¬ (i2 = a ∧ j2 = b))
    (diff : ¬ (i1 = i2 ∧ j1 = j2))
    (h1 : S.P (p + i1 - j1)) (h2 : S.P (p + i2 - j2)) : False := by
  have br := P.budgetRaw
  have exNN : 0 ≤ tot g (fun t => max 0 (S.occ g (p + t) - 2) + max 0 (S.occ g (q + t) - 2)) := by
    have := totLe (l := g) (w := fun _ => (0 : Int))
      (v := fun t => max 0 (S.occ g (p + t) - 2) + max 0 (S.occ g (q + t) - 2))
      (fun _ _ => by omega)
    rw [totConst] at this; omega
  have ma := P.memG.2.1
  have mb := P.memG.2.2.1
  have ab := P.neAtoms.2.1.1
  have hab : b ≠ a ∧ S.P (p + a - b) := ⟨Ne.symm ab, by
    have : p + a - b = q := by have := P.hA; have := P.hB; omega
    rw [this]; exact P.hq⟩
  -- Lower bound the sum by 3 using distinct elements
  have ge3 : 3 ≤ tot g (fun t => num g (fun s => s ≠ t ∧ S.P (p + t - s))) := by
    have row1 (t s : Int) (ms : s ∈ g) (h : s ≠ t ∧ S.P (p + t - s)) :
        1 ≤ num g (fun r => r ≠ t ∧ S.P (p + t - r)) := (numPos P.t.nd).mpr ⟨s, ms, h⟩
    have row2 (t s1 s2 : Int) (ms1 : s1 ∈ g) (ms2 : s2 ∈ g) (ds : s1 ≠ s2)
        (hs1 : s1 ≠ t ∧ S.P (p + t - s1)) (hs2 : s2 ≠ t ∧ S.P (p + t - s2)) :
        2 ≤ num g (fun r => r ≠ t ∧ S.P (p + t - r)) :=
      twoLeNum120 (q := fun r => r ≠ t ∧ S.P (p + t - r)) P.t.nd ms1 ms2 hs1 hs2 ds
    have row3 (t s1 s2 s3 : Int) (ms1 : s1 ∈ g) (ms2 : s2 ∈ g) (ms3 : s3 ∈ g)
        (d12 : s1 ≠ s2) (d13 : s1 ≠ s3) (d23 : s2 ≠ s3)
        (hs1 : s1 ≠ t ∧ S.P (p + t - s1)) (hs2 : s2 ≠ t ∧ S.P (p + t - s2))
        (hs3 : s3 ≠ t ∧ S.P (p + t - s3)) :
        3 ≤ num g (fun r => r ≠ t ∧ S.P (p + t - r)) := by
      have e := numExact (l := g) (d := [s1, s2, s3]) (q := fun r => r = s1 ∨ r = s2 ∨ r = s3)
        P.t.nd (by
          intro z; constructor
          · intro m; simp at m; rcases m with rfl | rfl | rfl
            · exact ⟨ms1, .inl rfl⟩
            · exact ⟨ms2, .inr (.inl rfl)⟩
            · exact ⟨ms3, .inr (.inr rfl)⟩
          · rintro ⟨_, h⟩; simp; exact h) (by simp [d12, d13, d23])
      have m := numMono (l := g) (q := fun r => r = s1 ∨ r = s2 ∨ r = s3)
        (r := fun r => r ≠ t ∧ S.P (p + t - r))
        (fun z _ h => by rcases h with rfl | rfl | rfl <;> assumption)
      simp at e; omega
    have nnRest (l' : List Int) : 0 ≤ tot l' (fun t => num g (fun s => s ≠ t ∧ S.P (p + t - s))) := by
      have := totLe (l := l') (w := fun _ => (0 : Int))
        (v := fun t => num g (fun s => s ≠ t ∧ S.P (p + t - s))) (fun _ _ => (numBounds g _).1)
      rw [totConst] at this; omega
    by_cases e1 : i1 = a
    · subst i1
      have jb1 : j1 ≠ b := fun h => nab1 ⟨rfl, h⟩
      by_cases e2 : i2 = a
      · subst i2
        have jb2 : j2 ≠ b := fun h => nab2 ⟨rfl, h⟩
        have j12 : j1 ≠ j2 := fun h => diff ⟨rfl, h⟩
        rw [totPerm (List.perm_cons_erase ma), totCons]
        have := row3 a b j1 j2 mb mj1 mj2 (Ne.symm jb1) (Ne.symm jb2) j12 hab ⟨ne1, h1⟩ ⟨ne2, h2⟩
        have := nnRest (g.erase a); omega
      · have p1 := List.perm_cons_erase ma
        have m2' : i2 ∈ g.erase a := (List.mem_erase_of_ne e2).mpr mi2
        have p2 := (List.perm_cons_erase m2').cons a
        rw [totPerm (p1.trans p2), totCons, totCons]
        have := row2 a b j1 mb mj1 (Ne.symm jb1) hab ⟨ne1, h1⟩
        have := row1 i2 j2 mj2 ⟨ne2, h2⟩
        have := nnRest ((g.erase a).erase i2); omega
    · by_cases e2 : i2 = a
      · subst i2
        have jb2 : j2 ≠ b := fun h => nab2 ⟨rfl, h⟩
        have p1 := List.perm_cons_erase ma
        have m1' : i1 ∈ g.erase a := (List.mem_erase_of_ne e1).mpr mi1
        have p2 := (List.perm_cons_erase m1').cons a
        rw [totPerm (p1.trans p2), totCons, totCons]
        have := row2 a b j2 mb mj2 (Ne.symm jb2) hab ⟨ne2, h2⟩
        have := row1 i1 j1 mj1 ⟨ne1, h1⟩
        have := nnRest ((g.erase a).erase i1); omega
      · by_cases e12 : i1 = i2
        · subst i2
          have j12 : j1 ≠ j2 := fun h => diff ⟨rfl, h⟩
          have p1 := List.perm_cons_erase ma
          have m1' : i1 ∈ g.erase a := (List.mem_erase_of_ne e1).mpr mi1
          have p2 := (List.perm_cons_erase m1').cons a
          rw [totPerm (p1.trans p2), totCons, totCons]
          have := row1 a b mb hab
          have := row2 i1 j1 j2 mj1 mj2 j12 ⟨ne1, h1⟩ ⟨ne2, h2⟩
          have := nnRest ((g.erase a).erase i1); omega
        · have p1 := List.perm_cons_erase ma
          have m1' : i1 ∈ g.erase a := (List.mem_erase_of_ne e1).mpr mi1
          have p2 := (List.perm_cons_erase m1').cons a
          have m2' : i2 ∈ (g.erase a).erase i1 :=
            (List.mem_erase_of_ne (Ne.symm e12)).mpr ((List.mem_erase_of_ne e2).mpr mi2)
          have p3 := ((List.perm_cons_erase m2').cons i1).cons a
          rw [totPerm (p1.trans (p2.trans p3)), totCons, totCons, totCons]
          have := row1 a b mb hab
          have := row1 i1 j1 mj1 ⟨ne1, h1⟩
          have := row1 i2 j2 mj2 ⟨ne2, h2⟩
          have := nnRest (((g.erase a).erase i1).erase i2); omega
  omega

/-- External residue `W_i = mult x k - a - b + i` for `i ∈ {c, d}`. -/
def W (x : Int) (k : Nat) (a b i : Int) : Int := mult x k - a - b + i

theorem wRel (P : S.Paired124 l g p q x a b c d k) (i : Int) :
    p + i = b + W x k a b i ∧ q + i = a + W x k a b i ∧ W x k a b i = S.F - mult x k + i := by
  have ha := P.hA; have hb := P.hB; have hpq := P.pq
  unfold W; omega

theorem wProps (P : S.Paired124 l g p q x a b c d k) {i : Int} (hi : S.Atom i)
    (ix : i ≠ x) (ia : i ≠ a) (ib : i ≠ b) :
    S.mem (W x k a b i) ∧ 0 < W x k a b i ∧ ¬ S.Uses (W x k a b i) i := by
  have ⟨ep, eq, ef⟩ := P.wRel i
  have nmem : ¬ S.mem (mult x k - i) := by
    intro hm
    have u : S.Uses (p + a) i := by unfold Uses; rw [P.hA]; exact hm
    exact ix (P.ea.2.2 i hi u)
  have npf : ¬ S.P (mult x k - i) := by
    intro hpi
    have e' : S.Entry (mult x k - i) i x :=
      ⟨hpi, hi, by rw [show mult x k - i + i = p + a by rw [P.hA]; omega]; exact P.ea.2.2⟩
    rcases P.exX.2.2 _ _ e' with h | h
    · have := P.hA; exact ia (by omega)
    · have := P.hB; have := P.pq; exact ib (by omega)
  have nF : mult x k - i ≠ S.F := by
    intro hF
    have : q = a - i := by have := P.hA; have := P.pq; omega
    exact P.t.no a i P.fr.hx hi (this ▸ P.hq)
  have wmem : S.mem (W x k a b i) := by
    rw [ef]
    by_cases hneg : mult x k - i < 0
    · exact S.tail (by omega)
    · apply Classical.byContradiction
      intro nw
      have hpf : S.PF (mult x k - i) := P.t.asym (mult x k - i) nmem (by
        intro hm; exact nw (S.via hm (by omega)))
      exact npf ⟨hpf, nF⟩
  have wpos : 0 < W x k a b i := by
    have h0 := S.pos wmem
    by_cases hz : W x k a b i = 0
    · exfalso
      have : p = b - i := by omega
      exact P.t.no b i P.fr.hi hi (this ▸ P.hp)
    · omega
  have nui : ¬ S.Uses (W x k a b i) i := by
    intro ui
    exact S.noLoop P.hp.1 i (by unfold Uses at ui ⊢; exact S.via (S.add P.fr.hi.1 ui) (by omega))
  exact ⟨wmem, wpos, nui⟩

theorem critXUsesAB (P : S.Paired124 l g p q x a b c d k) :
    S.Uses (mult x (k + 1)) a ∧ S.Uses (mult x (k + 1)) b := by
  have hp := P.hp.1.2 x P.fr.ha.1 P.fr.ha.2.1
  have hq := P.hq.1.2 x P.fr.ha.1 P.fr.ha.2.1
  have ha := P.hA; have hb := P.hB
  constructor
  · unfold Uses; exact S.via hp (by rw [nextMult]; omega)
  · unfold Uses; exact S.via hq (by rw [nextMult]; omega)

end Paired124

end
end P20.NS
