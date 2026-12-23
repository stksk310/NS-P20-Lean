module

public import P20.NonAS.Aligned.Bridge116N
public import P20.NonAS.Aligned.Unique116N

@[expose] public section

namespace P20.NS
variable (S : NS)

/-! η=g aligned case: the depth model.  Modulus `k`, step `δ = k-c`.
Pure elements are Apéry elements (mod `k`) not using `c`. -/

/-- The data of the η=g aligned case used by the depth model. -/
structure GSet (c k g : Int) (L : Nat) : Prop where
  hc : S.Atom c
  hk : S.Atom k
  lt : c < k
  L2 : 2 ≤ L
  top : S.F + k = (L:Int)*c
  gK : S.F + c - k = g
  gPF : S.PF g
  part : ∀ w, S.mem w → (S.Ap k w ↔ S.mem (S.F+c-w) ∨ S.ExternalNG g (w-k) ∨
      ∃ j : Nat, 1 ≤ j ∧ j ≤ L ∧ w = (j:Int)*c)
  shift : ∀ w, S.mem w → ¬ S.mem (w+c-k) → ∃ j : Nat, w = (j:Int)*c
  refl : ∀ p, S.ExternalNG g p → S.ExternalNG g (g-p)
  cop : Int.gcd c (k-c) = 1
  excl : ∀ w, S.mem (S.F+c-w) → ¬ S.ExternalNG g (w-k)
  extC : ∀ p, S.ExternalNG g p → ¬ S.Uses (p+k) c

theorem gSet (t : S.AlignedNG c k g η θ n m) (h : η = g) : ∃ L, S.GSet c k g L := by
  obtain ⟨a, b, d⟩ := S.labelG t h
  obtain ⟨L, l, e, part⟩ := S.aperyPartition t
  have e1 := t.first
  refine ⟨L, t.left, t.right, t.lt, l, ?_, by subst a; subst h; omega, t.label.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [multValue] at e; subst a b d; omega
  · intro w hw; have := part w hw; subst a b; simpa [multValue] using this
  · intro w hw no
    obtain ⟨j, ej, _⟩ := S.generalShift t hw (by subst a b; exact no)
    exact ⟨j, by rw [ej, multValue, b]⟩
  · intro p hp; have := (S.reflectExternal t hp).1; rw [h] at this; exact this
  · exact S.gCoprime t h
  · intro w hw hx; apply S.pureExclusive t hw; subst a; exact hx
  · intro p hp; have := (S.extraCK t hp).1; subst a; exact this

variable {S} {c k g : Int} {L : Nat}

theorem euclidNat {a b : Nat} (h : Nat.gcd a b = 1) {t : Nat} (d : a ∣ b * t) : a ∣ t := by
  have h1 : a ∣ Nat.gcd (a*t) (b*t) := Nat.dvd_gcd (Nat.dvd_mul_right a t) d
  rw [Nat.gcd_mul_right, h, Nat.one_mul] at h1; exact h1

/-- cancellation of the step `δ = k-c` modulo `k`. -/
theorem classEq0 {a z : Int} (cop : Int.gcd c (k-c) = 1) (hc : 0 < c) (hck : c < k)
    (h1 : -k < a) (h2 : a < k) (e : a*(k-c) = z*k) : a = 0 := by
  have dv : k ∣ (k-c)*a := ⟨z, by rw [Int.mul_comm (k-c), e, Int.mul_comm]⟩
  have dn : k.natAbs ∣ (k-c).natAbs * a.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr dv
  have gc : Nat.gcd k.natAbs (k-c).natAbs = 1 := by
    have : Nat.gcd c.natAbs (k-c).natAbs = 1 := cop
    rw [show k.natAbs = (k-c).natAbs * 1 + c.natAbs by omega, Nat.gcd_comm,
      Nat.gcd_mul_left_add_right, Nat.gcd_comm]; exact this
  have da := euclidNat gc dn
  rcases Nat.eq_zero_or_pos a.natAbs with h | h
  · omega
  · have := Nat.le_of_dvd h da; omega


def Pure (S : NS) (c k w : Int) : Prop := S.Ap k w ∧ ¬ S.Uses w c

/-- the pure element of depth `t` (junk outside the box). -/
noncomputable def pt (S : NS) (c k : Int) (t : Nat) : Int :=
  open Classical in
  if h : ∃ w, Pure S c k w ∧ ∃ z : Int, w = (t:Int)*(k-c) + z*k then Classical.choose h else 0

namespace GSet
variable (G : S.GSet c k g L)
include G

theorem kpos : 0 < k := G.hk.2.1
theorem cpos : 0 < c := G.hc.2.1

/-- two Apéry elements in the same class coincide. -/
theorem apEq {u v z : Int} (hu : S.Ap k u) (hv : S.Ap k v) (e : v = u + z*k) : u = v := by
  have kp := G.kpos
  rcases Int.lt_trichotomy z 0 with h | h | h
  · exfalso; apply hu.2
    have := S.natMul G.hk.1 (-z-1).toNat
    rw [show u - k = v + ((-z-1).toNat : Int)*k by rw [Int.toNat_of_nonneg (by omega), e]; rw [Int.sub_mul, Int.neg_mul, Int.one_mul]; omega]
    exact S.add hv.1 this
  · subst h; simp at e; exact e.symm
  · exfalso; apply hv.2
    have := S.natMul G.hk.1 (z-1).toNat
    rw [show v - k = u + ((z-1).toNat : Int)*k by rw [Int.toNat_of_nonneg (by omega), e]; rw [Int.sub_mul, Int.one_mul]; omega]
    exact S.add hu.1 this

/-- an Apéry element is below every element of its class. -/
theorem apLe {u v z : Int} (hu : S.Ap k u) (hv : S.mem v) (e : v = u + z*k) : 0 ≤ z := by
  have kp := G.kpos
  refine Int.not_lt.mp fun h => hu.2 ?_
  have := S.natMul G.hk.1 (-z-1).toNat
  rw [show u - k = v + ((-z-1).toNat : Int)*k by rw [Int.toNat_of_nonneg (by omega), e]; rw [Int.sub_mul, Int.neg_mul, Int.one_mul]; omega]
  exact S.add hv this

/-- every element has an Apéry element below it in its class. -/
theorem apExists {v : Int} (hv : S.mem v) : ∃ u, ∃ z : Nat, S.Ap k u ∧ v = u + (z:Int)*k := by
  have kp := G.kpos
  suffices H : ∀ N : Nat, ∀ v, v.toNat ≤ N → S.mem v → ∃ u, ∃ z : Nat, S.Ap k u ∧ v = u + (z:Int)*k from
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
    by_cases d : S.mem (v-k)
    · have := S.pos d
      obtain ⟨u, z, hu, e⟩ := ih (v-k) (by omega) d
      exact ⟨u, z+1, hu, by push_cast; rw [Int.add_mul, Int.one_mul]; omega⟩
    · exact ⟨v, 0, ⟨hv, d⟩, by simp⟩

theorem pureZero : Pure S c k 0 := by
  refine ⟨⟨S.zero, fun h => ?_⟩, fun h => ?_⟩
  · have := S.pos h; have := G.kpos; omega
  · have := S.pos h; have := G.cpos; omega

omit G in
/-- pure elements are closed under divisors. -/
theorem pureDown {w u : Int} (hw : Pure S c k w) (hu : S.mem u) (d : S.mem (w-u)) :
    Pure S c k (w-u) := by
  refine ⟨⟨d, fun h => hw.1.2 ?_⟩, fun h => hw.2 ?_⟩
  · rw [show w-k = w-u-k+u by omega]; exact S.add h hu
  · unfold Uses at *; rw [show w-c = w-u-c+u by omega]; exact S.add h hu

omit G in
/-- a pure element does not use `k`. -/
theorem pureNoK {w : Int} (hw : Pure S c k w) : ¬ S.Uses w k := hw.1.2

/-- the descent step: a nonzero pure `w` has `w-δ` above a pure element of the next class. -/
theorem step {w : Int} (hw : Pure S c k w) (w0 : w ≠ 0) :
    ∃ w', ∃ z : Nat, Pure S c k w' ∧ w - (k-c) = w' + (z:Int)*k := by
  have kp := G.kpos
  have cp := G.cpos
  have m : S.mem (w + c - k) := by
    refine Classical.byContradiction fun no => ?_
    obtain ⟨j, ej⟩ := G.shift w hw.1.1 no
    cases j with
    | zero => simp at ej; exact w0 ej
    | succ j =>
      apply hw.2; unfold Uses
      rw [ej, show ((j+1:Nat):Int)*c - c = (j:Int)*c by push_cast; rw [Int.add_mul, Int.one_mul]; omega]
      exact S.natMul G.hc.1 j
  obtain ⟨u, z, hu, e⟩ := G.apExists m
  refine ⟨u, z, ⟨hu, fun uc => ?_⟩, by omega⟩
  -- `u` uses `c`: then `w-k` would lie in `S`
  apply hw.1.2
  rw [show w - k = (u - c) + (z:Int)*k by omega]
  exact S.add uc (S.natMul G.hk.1 z)

/-- every pure element has a representation `d·δ + J·k`. -/
theorem anyDepth {w : Int} (hw : Pure S c k w) : ∃ d J : Nat, w = (d:Int)*(k-c) + (J:Int)*k := by
  have kp := G.kpos
  have cp := G.cpos
  have lt := G.lt
  suffices H : ∀ N : Nat, ∀ w, w.toNat ≤ N → Pure S c k w → ∃ d J : Nat, w = (d:Int)*(k-c) + (J:Int)*k from
    H _ w (Nat.le_refl _) hw
  intro N
  induction N with
  | zero =>
    intro w l hw
    have := S.pos hw.1.1
    exact ⟨0, 0, by simp; omega⟩
  | succ N ih =>
    intro w l hw
    have := S.pos hw.1.1
    by_cases w0 : w = 0
    · exact ⟨0, 0, by simp; omega⟩
    obtain ⟨w', z, hw', e⟩ := G.step hw w0
    have := S.pos hw'.1.1
    have zk : 0 ≤ (z:Int)*k := Int.mul_nonneg (by omega) (by omega)
    obtain ⟨d, J, e'⟩ := ih w' (by omega) hw'
    refine ⟨d+1, J+z, ?_⟩
    push_cast; rw [Int.add_mul, Int.add_mul, Int.one_mul]; omega

/-- the chain classes are not pure: a pure `w = d·δ + z·k` with `0 ≤ d < k` has `d ≤ k-L-1`. -/
theorem depthBound {w d z : Int} (hw : Pure S c k w) (_d0 : 0 ≤ d) (dk : d < k)
    (e : w = d*(k-c) + z*k) : d ≤ k - L - 1 := by
  refine Int.not_lt.mp fun h => ?_
  have kp := G.kpos
  have cp := G.cpos
  obtain ⟨j, hj⟩ : ∃ j : Nat, (j:Int) = k - d := ⟨(k-d).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hjc : S.mem ((j:Int)*c) := S.natMul G.hc.1 j
  have ap : S.Ap k ((j:Int)*c) := (G.part _ hjc).mpr (.inr (.inr ⟨j, by omega, by omega, rfl⟩))
  have eq := G.apEq ap hw.1 (z := d - c + z) (by
    rw [e, hj, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.mul_comm k c]
    omega)
  apply hw.2; unfold Uses
  obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j-1, by omega⟩
  rw [← eq, show ((j0+1:Nat):Int)*c - c = (j0:Int)*c by push_cast; rw [Int.add_mul, Int.one_mul]; omega]
  exact S.natMul G.hc.1 j0

theorem classEq {a z : Int} (h1 : -k < a) (h2 : a < k) (e : a*(k-c) = z*k) : a = 0 :=
  classEq0 G.cop G.cpos G.lt h1 h2 e

theorem nBound : 0 ≤ k - L - 1 :=
  G.depthBound G.pureZero (Int.le_refl 0) G.kpos (z := 0) (by simp)

/-- every pure element sits in a class `d·δ` with `d ≤ k-L-1`. -/
theorem pureDepth {w : Int} (hw : Pure S c k w) :
    ∃ d : Nat, (d:Int) ≤ k - L - 1 ∧ ∃ z : Int, w = (d:Int)*(k-c) + z*k := by
  have kp := G.kpos
  obtain ⟨d, J, e⟩ := G.anyDepth hw
  have hk : ((k.toNat : Nat) : Int) = k := Int.toNat_of_nonneg (by omega)
  have hd : (d:Int) = k * ((d / k.toNat : Nat) : Int) + ((d % k.toNat : Nat) : Int) := by
    have := Nat.div_add_mod d k.toNat
    rw [← hk]; exact_mod_cast this.symm
  have lt : ((d % k.toNat : Nat) : Int) < k := by
    have := Nat.mod_lt d (show 0 < k.toNat by omega); omega
  refine ⟨d % k.toNat, ?_, (J:Int) + ((d / k.toNat : Nat):Int)*(k-c), ?_⟩
  · exact G.depthBound hw (by omega) lt (z := (J:Int) + ((d / k.toNat : Nat):Int)*(k-c)) (by
      rw [e, hd, Int.add_mul, Int.add_mul]
      have : k * ((d / k.toNat : Nat) : Int) * (k-c) = ((d / k.toNat : Nat):Int)*(k-c)*k := by
        rw [Int.mul_comm k, Int.mul_assoc, Int.mul_comm k, ← Int.mul_assoc]
      omega)
  · rw [e, hd, Int.add_mul, Int.add_mul]
    have : k * ((d / k.toNat : Nat) : Int) * (k-c) = ((d / k.toNat : Nat):Int)*(k-c)*k := by
      rw [Int.mul_comm k, Int.mul_assoc, Int.mul_comm k, ← Int.mul_assoc]
    omega

/-- `K = F+c` is pure, in the top class `(k-L-1)·δ`. -/
theorem topPure : Pure S c k (S.F+c) ∧ S.F + c = (k-L-1)*(k-c) + ((L:Int)-(k-c))*k := by
  refine ⟨⟨⟨S.tail (by have := G.cpos; omega), ?_⟩, ?_⟩, ?_⟩
  · rw [G.gK]; exact G.gPF.1
  · unfold Uses; rw [show S.F+c-c = S.F by omega]; exact S.gap
  · have := G.top
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_comm c k, Int.mul_comm (L:Int) k]
    omega

/-- every class `t·δ` with `t ≤ k-L-1` has a pure element (descent from `K`). -/
theorem exPure : ∀ t : Nat, (t:Int) ≤ k - L - 1 →
    ∃ w, Pure S c k w ∧ ∃ z : Int, w = (t:Int)*(k-c) + z*k := by
  have kp := G.kpos
  have cp := G.cpos
  have lt := G.lt
  have nb := G.nBound
  suffices H : ∀ i : Nat, ∀ t : Nat, (t:Int) + i = k - L - 1 →
      ∃ w, Pure S c k w ∧ ∃ z : Int, w = (t:Int)*(k-c) + z*k from
    fun t ht => H (k - L - 1 - t).toNat t (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  intro i
  induction i with
  | zero =>
    intro t ht
    obtain ⟨hK, eK⟩ := G.topPure
    exact ⟨_, hK, _, by rw [eK]; simp at ht; rw [ht]⟩
  | succ i ih =>
    intro t ht
    obtain ⟨w, hw, z, e⟩ := ih (t+1) (by push_cast at ht ⊢; omega)
    have w0 : w ≠ 0 := by
      intro w0
      have := G.classEq (a := (t:Int)+1) (z := -z) (by omega) (by omega) (by
        rw [Int.neg_mul]; push_cast at e; omega)
      omega
    obtain ⟨w', z', hw', e'⟩ := G.step hw w0
    refine ⟨w', hw', z - z', ?_⟩
    push_cast at e
    rw [Int.add_mul] at e
    rw [Int.sub_mul]
    omega

theorem ptSpec {t : Nat} (ht : (t:Int) ≤ k - L - 1) :
    Pure S c k (pt S c k t) ∧ ∃ z : Int, pt S c k t = (t:Int)*(k-c) + z*k := by
  have h := G.exPure t ht
  unfold pt
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- the pure element of a class is `pt`. -/
theorem ptEq {t : Nat} {w z : Int} (ht : (t:Int) ≤ k - L - 1) (hw : Pure S c k w)
    (e : w = (t:Int)*(k-c) + z*k) : w = pt S c k t := by
  obtain ⟨hp, z', e'⟩ := G.ptSpec ht
  exact G.apEq hw.1 hp.1 (z := z' - z) (by rw [Int.sub_mul]; omega)

theorem pt0 : pt S c k 0 = 0 :=
  (G.ptEq (t := 0) (z := 0) (by have := G.nBound; omega) G.pureZero (by simp)).symm

/-- the depth classes of the box are distinct. -/
theorem depthEq {a b : Nat} (ha : (a:Int) ≤ k - L - 1) (hb : (b:Int) ≤ k - L - 1)
    {za zb : Int} (e : (a:Int)*(k-c) + za*k = (b:Int)*(k-c) + zb*k) : a = b := by
  have := G.classEq (a := (a:Int) - b) (z := zb - za) (by omega) (by omega)
    (by rw [Int.sub_mul, Int.sub_mul]; omega)
  omega

/-- monotonicity step: `pt (t-1) + δ ≤ pt t`. -/
theorem ptStep {t : Nat} (ht : (t:Int) + 1 ≤ k - L - 1) :
    pt S c k t + (k-c) ≤ pt S c k (t+1) := by
  have kp := G.kpos
  obtain ⟨hp, z, e⟩ := G.ptSpec (t := t+1) (by push_cast; omega)
  have e1 : pt S c k (t+1) = (t:Int)*(k-c) + (k-c) + z*k := by
    rw [e]; push_cast; rw [Int.add_mul, Int.one_mul]
  have w0 : pt S c k (t+1) ≠ 0 := by
    intro w0
    have := G.depthEq (a := t+1) (b := 0) (za := z) (zb := 0) (by push_cast; omega)
      (by have := G.nBound; omega) (by rw [← e, w0]; simp)
    omega
  obtain ⟨w', z', hw', e'⟩ := G.step hp w0
  have h1 := G.ptEq (t := t) (z := z - z') (by omega) hw' (by rw [Int.sub_mul]; omega)
  have h2 : 0 ≤ (z':Int)*k := Int.mul_nonneg (by omega) (by omega)
  omega

theorem ptMono {s t : Nat} (hst : s < t) (ht : (t:Int) ≤ k - L - 1) :
    pt S c k s + (k-c) ≤ pt S c k t := by
  induction t with
  | zero => omega
  | succ t ih =>
    have := G.ptStep (t := t) (by push_cast at ht; omega)
    rcases Nat.lt_or_ge s t with h | h
    · have := ih h (by push_cast at ht; omega)
      have := G.lt; omega
    · rw [show s = t by omega]; exact this

theorem ptInj {a b : Nat} (ha : (a:Int) ≤ k - L - 1) (hb : (b:Int) ≤ k - L - 1)
    (e : pt S c k a = pt S c k b) : a = b := by
  have := G.lt
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := G.ptMono h hb; omega
  · exact h
  · have := G.ptMono h ha; omega

/-- every pure element is some `pt d` with `d` in the box. -/
theorem depOf {w : Int} (hw : Pure S c k w) : ∃ d : Nat, (d:Int) ≤ k - L - 1 ∧ w = pt S c k d := by
  obtain ⟨d, hd, z, e⟩ := G.pureDepth hw
  exact ⟨d, hd, G.ptEq hd hw e⟩

/-- additivity of depth. -/
theorem addDep {a b w : Nat} (ha : (a:Int) ≤ k - L - 1) (hb : (b:Int) ≤ k - L - 1)
    (hw : (w:Int) ≤ k - L - 1) (b0 : 0 < b)
    (e : pt S c k a + pt S c k b = pt S c k w) : a + b = w := by
  have kp := G.kpos
  have lt := G.lt
  obtain ⟨_, za, ea⟩ := G.ptSpec ha
  obtain ⟨_, zb, eb⟩ := G.ptSpec hb
  obtain ⟨_, zw, ew⟩ := G.ptSpec hw
  have p0 := G.pt0
  have mb := G.ptMono b0 hb
  -- w > a
  have wa : a < w := by
    refine Nat.not_le.mp fun h => ?_
    rcases Nat.lt_or_ge w a with h' | h'
    · have := G.ptMono h' ha; omega
    · rw [show w = a by omega] at e; omega
  have := G.classEq (a := (a:Int) + b - w) (z := zw - za - zb) (by omega) (by omega)
    (by rw [Int.sub_mul, Int.add_mul, Int.sub_mul, Int.sub_mul]; omega)
  omega

end GSet
end P20.NS
