module

public import P20.Owned.Lat120

@[expose] public section

namespace P20.Wheel

theorem mulLeNeg {a w : Int} (ha : 1 ≤ a) (hw : w < 0) : a*w ≤ -a := by
  have : a*w ≤ a*(-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega
theorem mulNonpos {b u : Int} (hb : 0 ≤ b) (hu : u ≤ 0) : b*u ≤ 0 := by
  have : b*u ≤ b*0 := Int.mul_le_mul_of_nonneg_left hu hb
  omega
theorem mulNonneg' {b u : Int} (hb : 0 ≤ b) (hu : 0 ≤ u) : 0 ≤ b*u := Int.mul_nonneg hb hu
theorem mulMono {b x y : Int} (hb : 0 ≤ b) (h : x ≤ y) : b*x ≤ b*y :=
  Int.mul_le_mul_of_nonneg_left h hb
theorem mulMonoL {a b w : Int} (h : b ≤ a) (hw : w ≤ 0) : a*w ≤ b*w := by
  have := Int.mul_le_mul_of_nonpos_right h hw
  exact this

/-- Linear consequences of one nonnegativity constraint `t ≤ a w + b u + e`. -/
theorem loc {a b u w t e : Int} (hb : 0 ≤ b) (hab : b ≤ a) (ha : 1 ≤ a) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) (h : t ≤ a*w + b*u + e) :
    (w < 0 → 0 < t → 0 < u ∧ 0 ≤ u + w ∧ (u + w = 0 → e = 1 ∧ a = b ∧ t = 1)) ∧
    (w = 0 → u < 0 → t ≤ e ∧ (t = e → b = 0)) ∧
    (w = 0 → u = 0 → t ≤ e) ∧
    (t = 0 → w < 0 → (e = 0 → b < a → -w < u) ∧ (u = -w → b < a → e = 1)) ∧
    (w < 0 → (u = 1 → t ≤ e + b - a)) := by
  have h5 (hw : w < 0) : (a-b)*w ≤ -(a-b) := by
    rcases (by omega : a - b = 0 ∨ 1 ≤ a - b) with e|e
    · rw [e]; simp
    · exact mulLeNeg e hw
  have h6 : (a-b)*w = a*w - b*w := Int.sub_mul _ _ _
  have h4 : b*(-w) = -(b*w) := Int.mul_neg _ _
  refine ⟨fun hw ht => ?_, fun hw hu => ⟨?_,fun ht => ?_⟩, fun hw hu => ?_,
    fun ht hw => ⟨fun he hab' => ?_, fun hu hab' => ?_⟩, fun hw hu => ?_⟩
  · have h1 := mulLeNeg ha hw
    have u0 : 0 < u := by
      apply Classical.byContradiction; intro c
      have := mulNonpos hb (by omega : u ≤ 0); omega
    have s0 : 0 ≤ u + w := by
      apply Classical.byContradiction; intro c
      have h3 : b*u ≤ b*(-w-1) := mulMono hb (by omega)
      have h7 : b*(-w-1) = -(b*w) - b := by simp only [Int.mul_sub, Int.mul_neg, Int.mul_one]
      have := h5 hw
      omega
    refine ⟨u0,s0,fun hs => ?_⟩
    have : u = -w := by omega
    subst this
    have := h5 hw
    omega
  · subst hw; have := mulNonpos hb (by omega : u ≤ 0); simp at h; omega
  · subst hw; subst ht
    rcases (by omega : b = 0 ∨ 1 ≤ b) with e|e
    · exact e
    · have := mulLeNeg e hu; simp at h; omega
  · subst hw hu; simp at h; omega
  · subst ht; subst he
    apply Classical.byContradiction; intro c
    have h3 : b*u ≤ b*(-w) := mulMono hb (by omega)
    have h5 : (a-b)*w ≤ -(a-b) := mulLeNeg (by omega) hw
    omega
  · subst ht hu
    have h5 : (a-b)*w ≤ -(a-b) := mulLeNeg (by omega) hw
    omega
  · subst hu; have := mulLeNeg ha hw; simp at h; omega

namespace Wh
variable (W : Wh)

def rot : Wh :=
  ⟨W.a1,W.a2,W.a3,W.a4,W.a0,W.b1,W.b2,W.b3,W.b4,W.b0,W.n1,W.n2,W.n3,W.n4,W.n0,W.f⟩

set_option maxHeartbeats 4000000 in
/-- **Positive orientation, one forcing word.**  (E119R-M §3, (2) for `j = 1`.) -/
theorem posCore (ok : W.Ok)
    (g0 : W.b0 ≤ W.a0) (g1 : W.b1 ≤ W.a1) (g2 : W.b2 ≤ W.a2) (g3 : W.b3 ≤ W.a3) (g4 : W.b4 ≤ W.a4)
    (p0 : 1 ≤ W.a0) (p1 : 1 ≤ W.a1) (p2 : 1 ≤ W.a2) (p3 : 1 ≤ W.a3) (p4 : 1 ≤ W.a4)
    (_m0 : W.b1 = 0 → W.b0 < W.a0) (m1 : W.b2 = 0 → W.b1 < W.a1) (m2 : W.b3 = 0 → W.b2 < W.a2)
    (m3 : W.b4 = 0 → W.b3 < W.a3) (m4 : W.b0 = 0 → W.b4 < W.a4)
    (z : V5) (z0 : 0 ≤ z.c0) (z1 : 0 ≤ z.c1) (z3 : 0 ≤ z.c3) (z4 : 0 ≤ z.c4)
    (hz : W.dot z = W.f + W.n0 + W.n3) (big : W.b2 < z.c2) :
    (W.a0 = W.b0 ∧ W.a3 = W.b3) ∨ W.b4 = 0 := by
  obtain ⟨t,ht,hs⟩ := W.lattice ok ⟨z.c0-1,z.c1,z.c2,z.c3-1,z.c4⟩ (by
    simp only [dot] at hz ⊢; simp only [Int.sub_mul, Int.one_mul]; omega)
  have e0 := congrArg V5.c0 ht
  have e1 := congrArg V5.c1 ht
  have e2 := congrArg V5.c2 ht
  have e3 := congrArg V5.c3 ht
  have e4 := congrArg V5.c4 ht
  simp only [cell] at e0 e1 e2 e3 e4
  simp only [V5.sum] at hs
  obtain ⟨t0,t1,t2,t3,t4⟩ := t
  simp only at e0 e1 e2 e3 e4 hs
  have q0 := ok.b0; have q1 := ok.b1; have q2 := ok.b2; have q3 := ok.b3; have q4 := ok.b4
  have l0 := loc ok.b0 g0 p0 (by decide : (0:Int) ≤ 1) (by decide) (by omega : t0 ≤ W.a0*t4 + W.b0*t3 + 1)
  have l1 := loc ok.b1 g1 p1 (by decide : (0:Int) ≤ 0) (by decide) (by omega : t1 ≤ W.a1*t0 + W.b1*t4 + 0)
  have l2 := loc ok.b2 g2 p2 (by decide : (0:Int) ≤ 0) (by decide) (by omega : t2 ≤ W.a2*t1 + W.b2*t0 + 0)
  have l3 := loc ok.b3 g3 p3 (by decide : (0:Int) ≤ 1) (by decide) (by omega : t3 ≤ W.a3*t2 + W.b3*t1 + 1)
  have l4 := loc ok.b4 g4 p4 (by decide : (0:Int) ≤ 0) (by decide) (by omega : t4 ≤ W.a4*t3 + W.b4*t2 + 0)
  have y1 : t1 = 0 → W.a2*t1 = 0 := fun h => by subst h; simp
  have y2 : t0 = 1 → W.b2*t0 = W.b2 := fun h => by subst h; simp
  have y3 : t0 = 0 → W.b2*t0 = 0 := fun h => by subst h; simp
  clear ht e0 e1 e3 e4 z0 z1 z3 z4 hz
  rcases (by omega : t0 < 0 ∨ t0 = 0 ∨ 0 < t0) with c0|c0|c0 <;>
  rcases (by omega : t1 < 0 ∨ t1 = 0 ∨ 0 < t1) with c1|c1|c1 <;>
  rcases (by omega : t2 < 0 ∨ t2 = 0 ∨ 0 < t2) with c2|c2|c2 <;>
  rcases (by omega : t3 < 0 ∨ t3 = 0 ∨ 0 < t3) with c3|c3|c3 <;>
  rcases (by omega : t4 < 0 ∨ t4 = 0 ∨ 0 < t4) with c4|c4|c4
  all_goals (
    try have := l0.1 (by assumption) (by assumption)
    try have := l0.2.1 (by assumption) (by assumption)
    try have := l0.2.2.1 (by assumption) (by assumption)
    try have := l0.2.2.2.1 (by assumption) (by assumption)
    try have := l0.2.2.2.2 (by assumption)
    try have := l1.1 (by assumption) (by assumption)
    try have := l1.2.1 (by assumption) (by assumption)
    try have := l1.2.2.1 (by assumption) (by assumption)
    try have := l1.2.2.2.1 (by assumption) (by assumption)
    try have := l1.2.2.2.2 (by assumption)
    try have := l2.1 (by assumption) (by assumption)
    try have := l2.2.1 (by assumption) (by assumption)
    try have := l2.2.2.1 (by assumption) (by assumption)
    try have := l2.2.2.2.1 (by assumption) (by assumption)
    try have := l2.2.2.2.2 (by assumption)
    try have := l3.1 (by assumption) (by assumption)
    try have := l3.2.1 (by assumption) (by assumption)
    try have := l3.2.2.1 (by assumption) (by assumption)
    try have := l3.2.2.2.1 (by assumption) (by assumption)
    try have := l3.2.2.2.2 (by assumption)
    try have := l4.1 (by assumption) (by assumption)
    try have := l4.2.1 (by assumption) (by assumption)
    try have := l4.2.2.1 (by assumption) (by assumption)
    try have := l4.2.2.2.1 (by assumption) (by assumption)
    try have := l4.2.2.2.2 (by assumption)
    clear l0 l1 l2 l3 l4
    omega)

end Wh
end P20.Wheel
