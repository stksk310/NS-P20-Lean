module


@[expose] public section

/-! Integer lattice lemma for a five-term wheel `f+n_i = a_{i+1} n_{i+1} + b_{i+2} n_{i+2}`.
Pure integer arithmetic; no semigroup.  The rational argument of E91-P2 / E119R-M §3
("fractional parts") is carried out with integer remainders, and the rational solution is
obtained by a two-unknown recurrence and 2×2 Cramer, so no determinant of the 5×5 matrix
is ever expanded. -/
namespace P20.Wheel

structure Wh where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  b0 : Int
  b1 : Int
  b2 : Int
  b3 : Int
  b4 : Int
  n0 : Int
  n1 : Int
  n2 : Int
  n3 : Int
  n4 : Int
  f : Int

structure V5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int

namespace Wh
variable (W : Wh)

/-- The row vector `tR` where `R_i = -e_i + a_{i+1} e_{i+1} + b_{i+2} e_{i+2}`. -/
def cell (t : V5) : V5 :=
  ⟨-t.c0 + W.a0*t.c4 + W.b0*t.c3, -t.c1 + W.a1*t.c0 + W.b1*t.c4,
   -t.c2 + W.a2*t.c1 + W.b2*t.c0, -t.c3 + W.a3*t.c2 + W.b3*t.c1,
   -t.c4 + W.a4*t.c3 + W.b4*t.c2⟩

def dot (v : V5) : Int := v.c0*W.n0 + v.c1*W.n1 + v.c2*W.n2 + v.c3*W.n3 + v.c4*W.n4

structure Ok : Prop where
  r0 : W.f + W.n0 = W.a1*W.n1 + W.b2*W.n2
  r1 : W.f + W.n1 = W.a2*W.n2 + W.b3*W.n3
  r2 : W.f + W.n2 = W.a3*W.n3 + W.b4*W.n4
  r3 : W.f + W.n3 = W.a4*W.n4 + W.b0*W.n0
  r4 : W.f + W.n4 = W.a0*W.n0 + W.b1*W.n1
  a0 : 0 ≤ W.a0
  a1 : 0 ≤ W.a1
  a2 : 0 ≤ W.a2
  a3 : 0 ≤ W.a3
  a4 : 0 ≤ W.a4
  b0 : 0 ≤ W.b0
  b1 : 0 ≤ W.b1
  b2 : 0 ≤ W.b2
  b3 : 0 ≤ W.b3
  b4 : 0 ≤ W.b4
  p0 : 0 < W.n0
  /-- neither `f` nor `2f` is a nonnegative combination of the `n_i` -/
  hole : ∀ w : V5, 0 ≤ w.c0 → 0 ≤ w.c1 → 0 ≤ w.c2 → 0 ≤ w.c3 → 0 ≤ w.c4 →
    W.dot w ≠ W.f ∧ W.dot w ≠ 2*W.f

end Wh

def V5.sum (v : V5) : Int := v.c0+v.c1+v.c2+v.c3+v.c4
def V5.lin (x y z : Int) (p q r : V5) : V5 :=
  ⟨x*p.c0+y*q.c0+z*r.c0, x*p.c1+y*q.c1+z*r.c1, x*p.c2+y*q.c2+z*r.c2,
   x*p.c3+y*q.c3+z*r.c3, x*p.c4+y*q.c4+z*r.c4⟩
def V5.smul (d : Int) (p : V5) : V5 := ⟨d*p.c0,d*p.c1,d*p.c2,d*p.c3,d*p.c4⟩
def V5.add (p q : V5) : V5 := ⟨p.c0+q.c0,p.c1+q.c1,p.c2+q.c2,p.c3+q.c3,p.c4+q.c4⟩
def V5.neg (p : V5) : V5 := ⟨-p.c0,-p.c1,-p.c2,-p.c3,-p.c4⟩
theorem V5.ext' {p q : V5} (h0 : p.c0 = q.c0) (h1 : p.c1 = q.c1) (h2 : p.c2 = q.c2)
    (h3 : p.c3 = q.c3) (h4 : p.c4 = q.c4) : p = q := by
  cases p; cases q; simp only [V5.mk.injEq]; exact ⟨h0,h1,h2,h3,h4⟩

namespace Wh
variable (W : Wh)

theorem mm (a w n : Int) : a*w*n = w*(a*n) := by
  rw [Int.mul_comm a w, Int.mul_assoc]

/-- degree identity: `deg(tR) = (Σ t) f`. -/
theorem degree (ok : W.Ok) (t : V5) : W.dot (W.cell t) = t.sum * W.f := by
  have e0 := congrArg (t.c0 * ·) ok.r0
  have e1 := congrArg (t.c1 * ·) ok.r1
  have e2 := congrArg (t.c2 * ·) ok.r2
  have e3 := congrArg (t.c3 * ·) ok.r3
  have e4 := congrArg (t.c4 * ·) ok.r4
  simp only [Int.mul_add] at e0 e1 e2 e3 e4
  simp only [dot, cell, V5.sum, Int.add_mul, Int.neg_mul, mm]
  omega

theorem cellLin (x y z : Int) (p q r : V5) :
    W.cell (V5.lin x y z p q r) = V5.lin x y z (W.cell p) (W.cell q) (W.cell r) := by
  simp only [cell, V5.lin, V5.mk.injEq, Int.mul_add, Int.neg_add, Int.mul_neg,
    Int.mul_left_comm _ x, Int.mul_left_comm _ y, Int.mul_left_comm _ z]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem cellSmul (d : Int) (p : V5) : W.cell (V5.smul d p) = V5.smul d (W.cell p) := by
  simp only [cell, V5.smul, V5.mk.injEq, Int.mul_add, Int.mul_neg, Int.mul_left_comm _ d]

theorem cellAdd (p q : V5) : W.cell (V5.add p q) = V5.add (W.cell p) (W.cell q) := by
  simp only [cell, V5.add, V5.mk.injEq, Int.mul_add]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem cellNeg (p : V5) : W.cell (V5.neg p) = V5.neg (W.cell p) := by
  simp only [cell, V5.neg, V5.mk.injEq, Int.mul_neg]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- `D ∣ x` and `x > -D` give `x ≥ 0`, with the quotient. -/
theorem divNonneg {D x : Int} (hD : 0 < D) (h : D ∣ x) (l : -D < x) : ∃ y, 0 ≤ y ∧ x = D*y := by
  obtain ⟨y,rfl⟩ := h
  refine ⟨y,?_,rfl⟩
  apply Classical.byContradiction
  intro c
  have : D*y ≤ D*(-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem cancelPos {D x y : Int} (hD : 0 < D) (h : D*x = D*y) : x = y :=
  Int.eq_of_mul_eq_mul_left (by omega) h

theorem mulNonneg {a x : Int} (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ a*x := Int.mul_nonneg ha hx

/-- Remainders of a vector whose `R`-image and sum are divisible by `D` give a
representation of a multiple `m f` with `D m = Σ r`. -/
theorem remainder (ok : W.Ok) {D : Int} (hD : 0 < D) (s : V5)
    (c0 : D ∣ (W.cell s).c0) (c1 : D ∣ (W.cell s).c1) (c2 : D ∣ (W.cell s).c2)
    (c3 : D ∣ (W.cell s).c3) (c4 : D ∣ (W.cell s).c4) (cs : D ∣ s.sum) :
    ∃ m, 0 ≤ m ∧ D*m = (s.c0%D)+(s.c1%D)+(s.c2%D)+(s.c3%D)+(s.c4%D) ∧
      ∃ w : V5, 0 ≤ w.c0 ∧ 0 ≤ w.c1 ∧ 0 ≤ w.c2 ∧ 0 ≤ w.c3 ∧ 0 ≤ w.c4 ∧ W.dot w = m*W.f := by
  let r : V5 := ⟨s.c0%D,s.c1%D,s.c2%D,s.c3%D,s.c4%D⟩
  let q : V5 := ⟨s.c0/D,s.c1/D,s.c2/D,s.c3/D,s.c4/D⟩
  have hs : s = V5.add r (V5.smul D q) := by
    have e0 := Int.emod_add_mul_ediv s.c0 D
    have e1 := Int.emod_add_mul_ediv s.c1 D
    have e2 := Int.emod_add_mul_ediv s.c2 D
    have e3 := Int.emod_add_mul_ediv s.c3 D
    have e4 := Int.emod_add_mul_ediv s.c4 D
    cases s; simp only [V5.add, V5.smul, r, q] at *; simp only [V5.mk.injEq]; omega
  have ec := W.cellAdd r (V5.smul D q)
  rw [W.cellSmul, ←hs] at ec
  have nr (x : Int) : 0 ≤ x % D ∧ x % D < D :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hD⟩
  have d0 := nr s.c0
  have d1 := nr s.c1
  have d2 := nr s.c2
  have d3 := nr s.c3
  have d4 := nr s.c4
  -- each coordinate of `rR` is divisible by `D` and `> -D`
  have dv (x y z : Int) (hx : D ∣ x) (e : x = y + D*z) : D ∣ y := by
    have : y = x - D*z := by omega
    rw [this]; exact Int.dvd_sub hx (Int.dvd_mul_right _ _)
  have g := congrArg V5.c0 ec
  have g1 := congrArg V5.c1 ec
  have g2 := congrArg V5.c2 ec
  have g3 := congrArg V5.c3 ec
  have g4 := congrArg V5.c4 ec
  simp only [V5.add, V5.smul] at g g1 g2 g3 g4
  have l0 : -D < (W.cell r).c0 := by
    have := mulNonneg ok.a0 d4.1; have := mulNonneg ok.b0 d3.1
    simp only [cell, r]; omega
  obtain ⟨w0,w0p,hw0⟩ := divNonneg hD (dv _ _ _ c0 g) l0
  have l1 : -D < (W.cell r).c1 := by
    have := mulNonneg ok.a1 d0.1; have := mulNonneg ok.b1 d4.1
    simp only [cell, r]; omega
  obtain ⟨w1,w1p,hw1⟩ := divNonneg hD (dv _ _ _ c1 g1) l1
  have l2 : -D < (W.cell r).c2 := by
    have := mulNonneg ok.a2 d1.1; have := mulNonneg ok.b2 d0.1
    simp only [cell, r]; omega
  obtain ⟨w2,w2p,hw2⟩ := divNonneg hD (dv _ _ _ c2 g2) l2
  have l3 : -D < (W.cell r).c3 := by
    have := mulNonneg ok.a3 d2.1; have := mulNonneg ok.b3 d1.1
    simp only [cell, r]; omega
  obtain ⟨w3,w3p,hw3⟩ := divNonneg hD (dv _ _ _ c3 g3) l3
  have l4 : -D < (W.cell r).c4 := by
    have := mulNonneg ok.a4 d3.1; have := mulNonneg ok.b4 d2.1
    simp only [cell, r]; omega
  obtain ⟨w4,w4p,hw4⟩ := divNonneg hD (dv _ _ _ c4 g4) l4
  -- the sum of remainders is a multiple of `D`
  have sr : D ∣ r.sum := by
    have : r.sum = s.sum - D*q.sum := by
      have := congrArg V5.sum hs
      simp only [V5.sum, V5.add, V5.smul] at this ⊢
      simp only [Int.mul_add]; omega
    rw [this]; exact Int.dvd_sub cs (Int.dvd_mul_right _ _)
  obtain ⟨m,hm⟩ := sr
  have mpos : 0 ≤ m := by
    apply Classical.byContradiction
    intro c
    have : D*m ≤ D*(-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    simp only [V5.sum, r] at hm
    omega
  refine ⟨m,mpos,?_,⟨w0,w1,w2,w3,w4⟩,w0p,w1p,w2p,w3p,w4p,?_⟩
  · simp only [V5.sum, r] at hm; omega
  · have dg := W.degree ok r
    have e : W.cell r = V5.smul D ⟨w0,w1,w2,w3,w4⟩ := by
      simp only [V5.smul]; rw [← hw0, ← hw1, ← hw2, ← hw3, ← hw4]
    rw [e, hm] at dg
    apply cancelPos hD
    rw [Int.mul_assoc] at dg
    rw [← dg]
    simp only [dot, V5.smul, Int.mul_add, Int.mul_assoc]

theorem twoCases {D k : Int} (hD : 0 < D) (l : 0 ≤ D*k) (u : D*k < 2*D) : k = 0 ∨ k = 1 := by
  rcases (by omega : k < 0 ∨ 0 ≤ k) with h|h
  · have : D*k ≤ D*(-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  rcases (by omega : k < 2 ∨ 2 ≤ k) with h'|h'
  · omega
  have : D*2 ≤ D*k := Int.mul_le_mul_of_nonneg_left h' (by omega)
  omega

theorem pairMod {D : Int} (hD : 0 < D) (x : Int) :
    ∃ k, (k = 0 ∨ k = 1) ∧ x%D + (-x)%D = D*k ∧ (x%D = 0 → (-x)%D = 0) := by
  have e := Int.emod_add_mul_ediv x D
  have e' := Int.emod_add_mul_ediv (-x) D
  have n0 : 0 ≤ x % D := Int.emod_nonneg _ (by omega)
  have n1 : x % D < D := Int.emod_lt_of_pos _ hD
  have n2 : 0 ≤ (-x) % D := Int.emod_nonneg _ (by omega)
  have n3 : (-x) % D < D := Int.emod_lt_of_pos _ hD
  have q : x%D + (-x)%D = D*(-(x/D)-(-x)/D) := by
    rw [Int.mul_sub, Int.mul_neg]; omega
  obtain h|h := twoCases hD (by omega) (by omega : D*(-(x/D)-(-x)/D) < 2*D)
  · refine ⟨0,.inl rfl,?_,fun _ => ?_⟩ <;> rw [h] at q <;> simp at q <;> omega
  · refine ⟨1,.inr rfl,?_,fun z => ?_⟩ <;> rw [h] at q <;> simp at q <;> omega

theorem sumNeg (s : V5) : (V5.neg s).sum = -s.sum := by
  simp only [V5.sum, V5.neg]; omega

theorem mulPos {D m : Int} (_hD : 0 < D) (hm : 0 ≤ m) (l : 0 < D*m) : 1 ≤ m := by
  apply Classical.byContradiction
  intro c
  have : m = 0 := by omega
  subst this; simp at l

theorem holeTwo (ok : W.Ok) {m m' : Int} (u : 1 ≤ m) (u' : 1 ≤ m') (b : m + m' ≤ 5)
    (w w' : V5) (w0 : 0 ≤ w.c0) (w1 : 0 ≤ w.c1) (w2 : 0 ≤ w.c2) (w3 : 0 ≤ w.c3) (w4 : 0 ≤ w.c4)
    (w0' : 0 ≤ w'.c0) (w1' : 0 ≤ w'.c1) (w2' : 0 ≤ w'.c2) (w3' : 0 ≤ w'.c3) (w4' : 0 ≤ w'.c4)
    (hw : W.dot w = m*W.f) (hw' : W.dot w' = m'*W.f) : False := by
  rcases (by omega : m < 3 ∨ 3 ≤ m) with l|l
  · have := ok.hole w w0 w1 w2 w3 w4
    rcases (by omega : m = 1 ∨ m = 2) with rfl|rfl
    · exact this.1 (by rw [hw]; simp)
    · exact this.2 (by rw [hw])
  · have := ok.hole w' w0' w1' w2' w3' w4'
    rcases (by omega : m' = 1 ∨ m' = 2) with rfl|rfl
    · exact this.1 (by rw [hw']; simp)
    · exact this.2 (by rw [hw'])

theorem bit01 {k : Int} (h : k = 0 ∨ k = 1) : 0 ≤ k ∧ k ≤ 1 := by
  rcases h with rfl|rfl <;> decide

/-- Integrality: if `D` divides every coordinate of `sR` and the sum of `s`, it divides `s`. -/
theorem integral (ok : W.Ok) {D : Int} (hD : 0 < D) (s : V5)
    (c0 : D ∣ (W.cell s).c0) (c1 : D ∣ (W.cell s).c1) (c2 : D ∣ (W.cell s).c2)
    (c3 : D ∣ (W.cell s).c3) (c4 : D ∣ (W.cell s).c4) (cs : D ∣ s.sum) :
    D ∣ s.c0 ∧ D ∣ s.c1 ∧ D ∣ s.c2 ∧ D ∣ s.c3 ∧ D ∣ s.c4 := by
  obtain ⟨m,mp,hm,w,w0,w1,w2,w3,w4,hw⟩ := W.remainder ok hD s c0 c1 c2 c3 c4 cs
  have cn := W.cellNeg s
  obtain ⟨m',mp',hm',w',w0',w1',w2',w3',w4',hw'⟩ := W.remainder ok hD (V5.neg s)
    (by rw [cn]; exact Int.dvd_neg.mpr c0) (by rw [cn]; exact Int.dvd_neg.mpr c1)
    (by rw [cn]; exact Int.dvd_neg.mpr c2) (by rw [cn]; exact Int.dvd_neg.mpr c3)
    (by rw [cn]; exact Int.dvd_neg.mpr c4) (by rw [sumNeg]; exact Int.dvd_neg.mpr cs)
  simp only [V5.neg] at hm'
  clear c0 c1 c2 c3 c4 cs cn
  obtain ⟨k0,h0,e0,-⟩ := pairMod hD s.c0
  obtain ⟨k1,h1,e1,-⟩ := pairMod hD s.c1
  obtain ⟨k2,h2,e2,-⟩ := pairMod hD s.c2
  obtain ⟨k3,h3,e3,-⟩ := pairMod hD s.c3
  obtain ⟨k4,h4,e4,-⟩ := pairMod hD s.c4
  have q0 := bit01 h0
  have q1 := bit01 h1
  have q2 := bit01 h2
  have q3 := bit01 h3
  have q4 := bit01 h4
  clear h0 h1 h2 h3 h4
  have nn (x : Int) : 0 ≤ x % D := Int.emod_nonneg _ (by omega)
  have back (x : Int) : (-x)%D = 0 → x%D = 0 := by
    intro h; have := (pairMod hD (-x)).choose_spec.2.2; rw [Int.neg_neg] at this; exact this h
  have tot : m + m' ≤ 5 := by
    have : m + m' = k0+k1+k2+k3+k4 := by
      apply cancelPos hD
      simp only [Int.mul_add]
      generalize s.c0 % D = r0 at *
      generalize s.c1 % D = r1 at *
      generalize s.c2 % D = r2 at *
      generalize s.c3 % D = r3 at *
      generalize s.c4 % D = r4 at *
      generalize (-s.c0) % D = r0' at *
      generalize (-s.c1) % D = r1' at *
      generalize (-s.c2) % D = r2' at *
      generalize (-s.c3) % D = r3' at *
      generalize (-s.c4) % D = r4' at *
      omega
    omega
  have pos (x : Int) (hx : ¬ x % D = 0) : 0 < x % D ∧ 0 < (-x) % D :=
    ⟨by have := nn x; omega, by have := nn (-x); have := back x; omega⟩
  have a0 := nn s.c0; have a1 := nn s.c1; have a2 := nn s.c2; have a3 := nn s.c3
  have a4 := nn s.c4; have b0 := nn (-s.c0); have b1 := nn (-s.c1); have b2 := nn (-s.c2)
  have b3 := nn (-s.c3); have b4 := nn (-s.c4)
  have fin (p : 0 < D*m ∧ 0 < D*m') : False :=
    W.holeTwo ok (mulPos hD mp p.1) (mulPos hD mp' p.2) tot w w' w0 w1 w2 w3 w4
      w0' w1' w2' w3' w4' hw hw'
  clear e0 e1 e2 e3 e4 q0 q1 q2 q3 q4 hw hw' w0 w1 w2 w3 w4 w0' w1' w2' w3' w4'
  have key : s.c0 % D = 0 ∧ s.c1 % D = 0 ∧ s.c2 % D = 0 ∧ s.c3 % D = 0 ∧ s.c4 % D = 0 := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> apply Classical.byContradiction <;> intro c <;>
      obtain ⟨u,v⟩ := pos _ c <;> exact fin ⟨by omega, by omega⟩
  exact ⟨Int.dvd_of_emod_eq_zero key.1, Int.dvd_of_emod_eq_zero key.2.1,
    Int.dvd_of_emod_eq_zero key.2.2.1, Int.dvd_of_emod_eq_zero key.2.2.2.1,
    Int.dvd_of_emod_eq_zero key.2.2.2.2⟩

theorem dvdSmall {D x : Int} (hD : 0 < D) (h : D ∣ x) (l : -D < x) (u : x < D) : x = 0 := by
  obtain ⟨y,rfl⟩ := h
  rcases (by omega : y < 0 ∨ 0 ≤ y) with c|c
  · have : D*y ≤ D*(-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  rcases (by omega : y < 1 ∨ 1 ≤ y) with c'|c'
  · have : y = 0 := by omega
    subst this; simp
  · have : D*1 ≤ D*y := Int.mul_le_mul_of_nonneg_left c' (by omega)
    omega

/-- The matrix `R` has trivial (integer) kernel among vectors of sum zero. -/
theorem kernel (ok : W.Ok) (s : V5) (h0 : (W.cell s).c0 = 0) (h1 : (W.cell s).c1 = 0)
    (h2 : (W.cell s).c2 = 0) (h3 : (W.cell s).c3 = 0) (h4 : (W.cell s).c4 = 0)
    (hs : s.sum = 0) : s.c0 = 0 ∧ s.c1 = 0 ∧ s.c2 = 0 ∧ s.c3 = 0 ∧ s.c4 = 0 := by
  have big (x : Int) (hx : x = s.c0 ∨ x = s.c1 ∨ x = s.c2 ∨ x = s.c3 ∨ x = s.c4) : x = 0 := by
    let D := (if 0 ≤ x then x else -x) + 1
    have hD : 0 < D := by simp only [D]; split <;> omega
    have := W.integral ok hD s (by rw [h0]; exact Int.dvd_zero _) (by rw [h1]; exact Int.dvd_zero _)
      (by rw [h2]; exact Int.dvd_zero _) (by rw [h3]; exact Int.dvd_zero _)
      (by rw [h4]; exact Int.dvd_zero _) (by rw [hs]; exact Int.dvd_zero _)
    have dx : D ∣ x := by
      rcases hx with rfl|rfl|rfl|rfl|rfl
      · exact this.1
      · exact this.2.1
      · exact this.2.2.1
      · exact this.2.2.2.1
      · exact this.2.2.2.2
    exact dvdSmall hD dx (by simp only [D]; split <;> omega) (by simp only [D]; split <;> omega)
  exact ⟨big _ (.inl rfl), big _ (.inr (.inl rfl)), big _ (.inr (.inr (.inl rfl))),
    big _ (.inr (.inr (.inr (.inl rfl)))), big _ (.inr (.inr (.inr (.inr rfl))))⟩

/-- the recurrence solving coordinates 2,3,4 of `tR = v` from `t_0 = x`, `t_1 = y` -/
def recur (v : V5) (x y : Int) : V5 :=
  ⟨x, y, W.a2*y + W.b2*x - v.c2, W.a3*(W.a2*y + W.b2*x - v.c2) + W.b3*y - v.c3,
   W.a4*(W.a3*(W.a2*y + W.b2*x - v.c2) + W.b3*y - v.c3) + W.b4*(W.a2*y + W.b2*x - v.c2) - v.c4⟩

theorem recCell (v : V5) (x y : Int) :
    (W.cell (W.recur v x y)).c2 = v.c2 ∧ (W.cell (W.recur v x y)).c3 = v.c3 ∧
    (W.cell (W.recur v x y)).c4 = v.c4 := by
  simp only [cell, recur]; omega

theorem sumLin (x y z : Int) (p q r : V5) :
    (V5.lin x y z p q r).sum = x*p.sum + y*q.sum + z*r.sum := by
  simp only [V5.sum, V5.lin, Int.mul_add]; omega

theorem cramer (A B C D E F : Int) :
    A*(E*D - B*F) + B*(A*F - E*C) = E*(A*D - B*C) ∧
    C*(E*D - B*F) + D*(A*F - E*C) = F*(A*D - B*C) := by
  constructor <;> simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm] <;> omega

theorem combine (sg A B C D E F Δ c1 v1 cs : Int) (hΔ : Δ = A*D - B*C) (hE : E = v1 - c1)
    (hF : F = 1 - cs) :
    (sg*(E*D - B*F))*A + (sg*(A*F - E*C))*B + (sg*Δ)*c1 = (sg*Δ)*v1 ∧
    (sg*(E*D - B*F))*C + (sg*(A*F - E*C))*D + (sg*Δ)*cs = sg*Δ := by
  subst hΔ hE hF
  constructor <;> simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul] <;> omega

def zero5 : V5 := ⟨0,0,0,0,0⟩

/-- coordinate 0 of `tR = v` follows from the others and the sums, by the degree identity -/
theorem lastCoord (ok : W.Ok) (s v : V5) (k : Int) (hv : W.dot v = W.f)
    (h1 : (W.cell s).c1 = k*v.c1) (h2 : (W.cell s).c2 = k*v.c2) (h3 : (W.cell s).c3 = k*v.c3)
    (h4 : (W.cell s).c4 = k*v.c4) (hs : s.sum = k) : (W.cell s).c0 = k*v.c0 := by
  have d := W.degree ok s
  rw [hs, ← hv] at d
  unfold dot at d hv
  rw [h1,h2,h3,h4] at d
  have e : (W.cell s).c0 * W.n0 = (k*v.c0) * W.n0 := by
    simp only [Int.mul_add, Int.mul_assoc] at d ⊢; omega
  exact Int.eq_of_mul_eq_mul_right (by have := ok.p0; omega) e

/-- A scaled solution: `sR = Δ v`, `Σ s = Δ`, with `Δ > 0`. -/
theorem scaled (ok : W.Ok) (v : V5) (hv : W.dot v = W.f) :
    ∃ s Δ, 0 < Δ ∧ W.cell s = V5.smul Δ v ∧ s.sum = Δ := by
  let p := W.recur zero5 1 0
  let q := W.recur zero5 0 1
  let c := W.recur v 0 0
  have cp := W.recCell zero5 1 0
  have cq := W.recCell zero5 0 1
  have cc := W.recCell v 0 0
  have hp : p = W.recur zero5 1 0 := rfl
  have hq : q = W.recur zero5 0 1 := rfl
  have hc : c = W.recur v 0 0 := rfl
  rw [← hp] at cp
  rw [← hq] at cq
  rw [← hc] at cc
  have z2 : zero5.c2 = 0 := rfl
  have z3 : zero5.c3 = 0 := rfl
  have z4 : zero5.c4 = 0 := rfl
  rw [z2,z3,z4] at cp cq
  let A := (W.cell p).c1
  let B := (W.cell q).c1
  let C := p.sum
  let D := q.sum
  let E := v.c1 - (W.cell c).c1
  let F := 1 - c.sum
  -- general combination
  have gen (X Y Z : Int) :
      (W.cell (V5.lin X Y Z p q c)).c1 = X*A + Y*B + Z*(W.cell c).c1 ∧
      (W.cell (V5.lin X Y Z p q c)).c2 = Z*v.c2 ∧ (W.cell (V5.lin X Y Z p q c)).c3 = Z*v.c3 ∧
      (W.cell (V5.lin X Y Z p q c)).c4 = Z*v.c4 ∧
      (V5.lin X Y Z p q c).sum = X*C + Y*D + Z*c.sum := by
    rw [W.cellLin, Wh.sumLin]
    simp only [V5.lin, cp.1, cp.2.1, cp.2.2, cq.1, cq.2.1, cq.2.2, cc.1, cc.2.1, cc.2.2]
    refine ⟨rfl,?_,?_,?_,rfl⟩ <;> simp
  have kz := W.kernel ok
  by_cases hΔ : A*D - B*C = 0
  · exfalso
    -- a nonzero kernel vector
    have use (X Y : Int) (h1 : X*A + Y*B = 0) (h2 : X*C + Y*D = 0) (nz : X ≠ 0 ∨ Y ≠ 0) : False := by
      obtain ⟨g1,g2,g3,g4,g5⟩ := gen X Y 0
      simp only [Int.zero_mul, Int.add_zero] at g1 g2 g3 g4 g5
      rw [h1] at g1
      rw [h2] at g5
      have g0 := W.lastCoord ok _ v 0 hv (by rw [g1]; simp) (by rw [g2]; simp) (by rw [g3]; simp)
        (by rw [g4]; simp) g5
      simp only [Int.zero_mul] at g0
      have := kz _ g0 g1 g2 g3 g4 g5
      simp only [V5.lin, p, q, c, recur] at this
      omega
    by_cases n1 : D = 0 ∧ C = 0
    · by_cases n2 : B = 0 ∧ A = 0
      · exact use 1 0 (by omega) (by omega) (by omega)
      · exact use B (-A) (by simp only [Int.neg_mul, Int.mul_comm B A]; omega)
          (by rw [Int.neg_mul]; omega) (by omega)
    · exact use D (-C) (by rw [Int.neg_mul, Int.mul_comm D A, Int.mul_comm C B]; omega)
        (by rw [Int.neg_mul, Int.mul_comm D C]; omega) (by omega)
  · have cr := cramer A B C D E F
    let Δ := A*D - B*C
    have build (sg : Int) (hs : sg = 1 ∨ sg = -1) (pos : 0 < sg*Δ) :
        ∃ s Δ, 0 < Δ ∧ W.cell s = V5.smul Δ v ∧ s.sum = Δ := by
      let X := sg*(E*D - B*F)
      let Y := sg*(A*F - E*C)
      let Z := sg*Δ
      obtain ⟨g1,g2,g3,g4,g5⟩ := gen X Y Z
      have cb := combine sg A B C D E F Δ (W.cell c).c1 v.c1 c.sum rfl rfl rfl
      have e1 : X*A + Y*B + Z*(W.cell c).c1 = Z*v.c1 := cb.1
      have e5 : X*C + Y*D + Z*c.sum = Z := cb.2
      rw [e1] at g1
      rw [e5] at g5
      have g0 := W.lastCoord ok _ v Z hv g1 g2 g3 g4 g5
      refine ⟨_,Z,pos,?_,g5⟩
      simp only [V5.smul]
      rw [← g0, ← g1, ← g2, ← g3, ← g4]
    rcases (by omega : 0 < Δ ∨ Δ < 0) with h|h
    · exact build 1 (.inl rfl) (by simp [Δ] at h ⊢; omega)
    · exact build (-1) (.inr rfl) (by simp only [Int.neg_mul, Int.one_mul]; omega)

/-- **Lattice lemma.** Every integer vector of degree `f` is `tR` with `Σ t = 1`. -/
theorem lattice (ok : W.Ok) (v : V5) (hv : W.dot v = W.f) :
    ∃ t : V5, W.cell t = v ∧ t.sum = 1 := by
  obtain ⟨s,Δ,hΔ,hs,hsum⟩ := W.scaled ok v hv
  have c (k k' : Int) (e : k = Δ * k') : Δ ∣ k := ⟨k',e⟩
  have d := W.integral ok hΔ s (c _ _ (congrArg V5.c0 hs)) (c _ _ (congrArg V5.c1 hs))
    (c _ _ (congrArg V5.c2 hs)) (c _ _ (congrArg V5.c3 hs)) (c _ _ (congrArg V5.c4 hs)) ⟨1,by omega⟩
  obtain ⟨⟨t0,e0⟩,⟨t1,e1⟩,⟨t2,e2⟩,⟨t3,e3⟩,⟨t4,e4⟩⟩ := d
  have st : s = V5.smul Δ ⟨t0,t1,t2,t3,t4⟩ := by
    cases s; simp only [V5.smul] at *; simp only [V5.mk.injEq]; exact ⟨e0,e1,e2,e3,e4⟩
  rw [st, W.cellSmul] at hs
  refine ⟨⟨t0,t1,t2,t3,t4⟩,?_,?_⟩
  · have h0 := congrArg V5.c0 hs
    have h1 := congrArg V5.c1 hs
    have h2 := congrArg V5.c2 hs
    have h3 := congrArg V5.c3 hs
    have h4 := congrArg V5.c4 hs
    simp only [V5.smul] at h0 h1 h2 h3 h4
    have q := fun {x y : Int} (h : Δ*x = Δ*y) => cancelPos hΔ h
    exact V5.ext' (q h0) (q h1) (q h2) (q h3) (q h4)
  · rw [st] at hsum
    simp only [V5.sum, V5.smul] at hsum ⊢
    apply cancelPos hΔ
    simp only [Int.mul_add, Int.mul_one]; omega

end Wh
end P20.Wheel
