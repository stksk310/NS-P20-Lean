module

public import P20.NonAS.Aligned.Sigma116N
public import P20.NonAS.Aligned.Walk125

@[expose] public section

/-!
# E116N: bridge from the walk model (modulus `k`) to `NoWrap` (E122F checkpoint 08 §3)

A pure `w = a·(n-m) + z·n` (depth `a`) sits at walk position `a + z` (`w = (a+z)·n - a·m`).
`PosNoWrap`: positions of pure summands whose sum is pure add below `m`.
`noWrapOfPos`: `PosNoWrap → NoWrap` (needs the coprimality field of `DSet`).
-/

namespace P20.NS
variable {S : NS} {n m g η K : Int} {L : Nat}

/-- positions of pure summands (with pure sum) add below `m`. -/
def PosNoWrap (S : NS) (n m : Int) (L : Nat) : Prop :=
  ∀ (a b : Nat) (u v za zb : Int), Pure S m n u → Pure S m n v → Pure S m n (u+v) →
    u = (a:Int)*(n-m) + za*n → v = (b:Int)*(n-m) + zb*n →
    (a:Int) ≤ n-L-1 → (b:Int) ≤ n-L-1 → ((a:Int) + za) + ((b:Int) + zb) < m

namespace DSet
variable (D : S.DSet n m g η K L)
include D

/-- a pure element has a nonnegative walk position. -/
theorem posNonneg {w t z : Int} (hw : Pure S m n w) (t0 : 0 ≤ t) (e : w = t*(n-m) + z*n)
    (mt : 0 < m) : 0 ≤ t + z := by
  have np := D.npos
  have w0 := S.pos hw.1.1
  have h1 : (t + z) * n = w + t*m := by rw [e, Int.add_mul, Int.mul_sub]; omega
  have h2 : 0 ≤ t*m := Int.mul_nonneg t0 (by omega)
  have h3 : 0 ≤ (t + z) * n := by omega
  by_cases h : t + z < 0
  · have : (t + z) * n < 0 := Int.mul_neg_of_neg_of_pos h np
    omega
  · omega

theorem noWrapOfPos (P : PosNoWrap S n m L) : NoWrap S n m L := by
  intro a b u v za zb hu hv huv eu ev ha hb
  have np := D.npos
  have mp := D.mpos
  have nb := D.nBound
  have lt := P a b u v za zb hu hv huv eu ev ha hb
  obtain ⟨t, ht, et⟩ := D.depOf huv
  obtain ⟨_, z, ez⟩ := D.ptSpec ht
  rw [← et] at ez
  -- (a+b-t)(n-m) = (z-za-zb) n
  have key : ((a:Int) + b - t)*(n-m) = (z - za - zb)*n := by
    have : u + v = ((a:Int)+b)*(n-m) + (za+zb)*n := by
      rw [eu, ev, Int.add_mul, Int.add_mul]; omega
    rw [Int.sub_mul, Int.add_mul, Int.sub_mul, Int.sub_mul]
    rw [Int.add_mul, Int.add_mul] at this
    omega
  push_cast
  by_cases h : (a:Int) + b - t < n
  · have := D.classEq (a := (a:Int) + b - t) (by omega) h key
    omega
  · exfalso
    have h0 := D.classEq (a := (a:Int) + b - t - n) (z := z - za - zb - (n-m)) (by omega) (by omega)
      (by rw [Int.sub_mul ((a:Int)+b-t) n, key, Int.mul_comm n (n-m)]; simp only [Int.sub_mul])
    have ez' : z - za - zb = n - m := by
      have e2 : n*(n-m) = (z - za - zb)*n := by rw [← key]; congr 1; omega
      rw [Int.mul_comm n (n-m)] at e2
      exact (Int.eq_of_mul_eq_mul_right (by omega) e2).symm
    have := D.posNonneg huv (t := (t:Int)) (z := z) (by omega) ez mp
    omega
end DSet

/-! ## The walk of `Ap(S,k)` in the η=F case -/

/-- `Ap k` elements differ from `S`-elements of the same class by a nonnegative multiple. -/
theorem apLeK (hk : S.Atom k) {v w z : Int} (hv : S.Ap k v) (hw : S.mem w) (e : w = v + z*k) :
    0 ≤ z := by
  have kp := hk.2.1
  apply Classical.byContradiction; intro h
  apply hv.2
  have := S.natMul hk.1 (-z-1).toNat
  rw [show v - k = w + ((-z-1).toNat : Int)*k by
    rw [Int.toNat_of_nonneg (by omega), e, Int.sub_mul, Int.neg_mul, Int.one_mul]; omega]
  exact S.add hw this

/-- depth of position `t`: `v_t = t·c - hW t·k` is the `Ap k` element of class `t·c`. -/
noncomputable def hW (S : NS) (c k : Int) (t : Nat) : Nat :=
  open Classical in
  if hh : ∃ j : Nat, S.Ap k ((t:Int)*c - (j:Int)*k) then Classical.choose hh else 0

theorem hWspec (hc : S.Atom c) (hk : S.Atom k) (t : Nat) :
    S.Ap k ((t:Int)*c - (hW S c k t : Int)*k) := by
  have ex : ∃ j : Nat, S.Ap k ((t:Int)*c - (j:Int)*k) := by
    obtain ⟨u, z, hu, e⟩ := apReduce hk.2.1 (S.natMul hc.1 t)
    exact ⟨z, by rw [show (t:Int)*c - (z:Int)*k = u by omega]; exact hu⟩
  unfold hW; rw [dif_pos ex]; exact Classical.choose_spec ex

theorem hWeq (hc : S.Atom c) (hk : S.Atom k) {t j : Nat} (hj : S.Ap k ((t:Int)*c - (j:Int)*k)) :
    j = hW S c k t := by
  have kp := hk.2.1
  have h1 := hWspec hc hk t
  have := apUnique hk hj h1 (z := (j:Int) - hW S c k t) (by rw [Int.sub_mul]; omega)
  have e : (j:Int)*k = (hW S c k t : Int)*k := by omega
  have := Int.eq_of_mul_eq_mul_right (by omega) e
  omega

/-- comparison: an element of `S` of class `t·c` lies above `v_t`. -/
theorem hWle (hc : S.Atom c) (hk : S.Atom k) {t : Nat} {w : Int} (hw : S.mem w) {j : Int}
    (e : w = (t:Int)*c - j*k) : j ≤ hW S c k t := by
  have := apLeK hk (hWspec hc hk t) hw (z := (hW S c k t : Int) - j) (by rw [e, Int.sub_mul]; omega)
  omega

section walk
variable {c k g η θ n m : Int}

/-- The η=F walk: `Walk k c L (hW S c k)`, plus the last step is a down. -/
theorem walkOf (t : S.AlignedNG c k g η θ n m) (h : η = S.F)
    (cop : Nat.gcd k.toNat c.toNat = 1) :
    ∃ L : Nat, 2 ≤ L ∧ g + c = (L:Int)*k ∧
      P20.Walk.Walk k.toNat c.toNat L (hW S c k) ∧
      hW S c k (k.toNat-2) + 1 = hW S c k (k.toNat-1) := by
  obtain ⟨L, l2, eL, chain⟩ := fChain t h
  have hc := t.left; have hk := t.right
  have cp := hc.2.1; have kp := hk.2.1; have lt := t.lt
  have eq := t.eq
  have gap := S.gap
  have gnot : ¬ S.mem g := t.label.1.1
  have kt : (k.toNat : Int) = k := Int.toNat_of_nonneg (by omega)
  have ct : (c.toNat : Int) = c := Int.toNat_of_nonneg (by omega)
  -- v_t + c and v_t + v_u comparisons
  have spec := hWspec hc hk
  -- k does not divide (s)·c for 0 < s < k
  have ndvd : ∀ s : Nat, 0 < s → s < k.toNat → ∀ j : Nat, (s:Int)*c ≠ (j:Int)*k := by
    intro s s0 sk j e
    have e' : s * c.toNat = j * k.toNat := by
      have : ((s * c.toNat : Nat) : Int) = ((j * k.toNat : Nat) : Int) := by push_cast; rw [kt, ct]; exact e
      exact_mod_cast this
    have d : k.toNat ∣ c.toNat * s := ⟨j, by rw [Nat.mul_comm c.toNat, e', Nat.mul_comm]⟩
    have := Nat.le_of_dvd s0 (euclidNat cop d)
    omega
  have monoF : ∀ s, s + 1 < k.toNat → hW S c k s ≤ hW S c k (s+1) := by
    intro s hs
    have := hWle hc hk (t := s+1) (S.add (spec s).1 hc.1) (j := hW S c k s) (by push_cast; rw [Int.add_mul, Int.one_mul]; omega)
    omega
  have stepF : ∀ s, s + 1 < k.toNat → hW S c k (s+1) ≤ hW S c k s + 1 := by
    intro s hs
    have v1 := spec (s+1)
    have mem1 : S.mem ((((s+1:Nat):Int))*c - (hW S c k (s+1) : Int)*k + k - c) := by
      apply Classical.byContradiction; intro no
      obtain ⟨j, _, ej⟩ := (chain _ v1.1).mp no
      cases j with
      | zero =>
        exact ndvd (s+1) (by omega) (by omega) (hW S c k (s+1)) (by
          have e0 : ((0:Nat):Int)*k = 0 := by simp
          rw [e0] at ej; omega)
      | succ j =>
        apply v1.2
        rw [ej, show ((j+1:Nat):Int)*k - k = (j:Int)*k by push_cast; rw [Int.add_mul, Int.one_mul]; omega]
        exact S.natMul hk.1 j
    have := hWle hc hk (t := s) mem1 (j := (hW S c k (s+1) : Int) - 1) (by push_cast; rw [Int.sub_mul, Int.add_mul, Int.one_mul]; omega)
    omega
  -- the top: v_{k-1} = K = F + c
  have KAp : S.Ap k (S.F + c) := ⟨S.tail (by omega), by rw [show S.F + c - k = g by omega]; exact gnot⟩
  have vK' : ((k.toNat-1 : Nat):Int)*c - (hW S c k (k.toNat-1) : Int)*k = S.F + c := by
    have h1 : ((k.toNat-1 : Nat):Int) = k - 1 := by omega
    have u := apUnique hk (spec (k.toNat-1)) KAp (z := (hW S c k (k.toNat-1) : Int) - (c - L - 1)) (by
      rw [h1]; simp only [Int.sub_mul, Int.add_mul, Int.one_mul]
      rw [show (L:Int)*k = g + c by omega, Int.mul_comm c k]; omega)
    exact u
  have vK : (hW S c k (k.toNat-1) : Int) = c - L - 1 := by
    have h1 : ((k.toNat-1 : Nat):Int) = k - 1 := by omega
    rw [h1, Int.sub_mul, Int.one_mul] at vK'
    have e2 : (hW S c k (k.toNat-1) : Int)*k = (c - L - 1)*k := by
      simp only [Int.sub_mul, Int.one_mul]
      rw [show (L:Int)*k = g + c by omega, Int.mul_comm c k]; omega
    exact Int.eq_of_mul_eq_mul_right (by omega) e2
  refine ⟨L, l2, eL, ⟨?two, ?h0, ?mono, ?step, ?sup, ?wrap, ?top⟩, ?last⟩
  · omega
  · exact (hWeq hc hk (t := 0) (j := 0) ⟨by simp; exact S.zero, by simp; intro m0; have := S.pos m0; omega⟩).symm
  · exact monoF
  · exact stepF
  · intro s u hsu
    have := hWle hc hk (t := s+u) (S.add (spec s).1 (spec u).1) (j := (hW S c k s : Int) + hW S c k u)
      (by push_cast; rw [Int.add_mul, Int.add_mul]; omega)
    omega
  · intro s u hs hu hsu
    have := hWle hc hk (t := s+u-k.toNat) (S.add (spec s).1 (spec u).1)
      (j := (hW S c k s : Int) + hW S c k u - c)
      (by
        have : ((s+u-k.toNat : Nat) : Int) = (s:Int) + u - k := by omega
        rw [this]; simp only [Int.sub_mul, Int.add_mul]; rw [Int.mul_comm k c]; omega)
    omega
  · have := vK; omega
  · have mo := hW S c k (k.toNat-2)
    have st : hW S c k (k.toNat-1) ≤ hW S c k (k.toNat-2) + 1 ∧ hW S c k (k.toNat-2) ≤ hW S c k (k.toNat-1) := by
      constructor
      · have := stepF (k.toNat-2) (by omega)
        rwa [show k.toNat - 2 + 1 = k.toNat - 1 by omega] at this
      · have := monoF (k.toNat-2) (by omega)
        rwa [show k.toNat - 2 + 1 = k.toNat - 1 by omega] at this
    rcases Nat.lt_or_ge (hW S c k (k.toNat-2)) (hW S c k (k.toNat-1)) with hl | hl
    · omega
    · exfalso
      apply gap
      have v2 := (spec (k.toNat-2)).1
      have e : hW S c k (k.toNat-2) = hW S c k (k.toNat-1) := by omega
      rw [show S.F = ((k.toNat-2 : Nat):Int)*c - (hW S c k (k.toNat-2) : Int)*k by
        have h2 : ((k.toNat-2 : Nat):Int) = k - 2 := by omega
        have h1 : ((k.toNat-1 : Nat):Int) = k - 1 := by omega
        rw [h2, e]; rw [h1] at vK'; rw [Int.sub_mul] at vK' ⊢; omega]
      exact v2
end walk

/-- walk position of a pure element of depth `a`. -/
theorem walkPos (hc : S.Atom c) (hk : S.Atom k) {u a z : Int} (hu : S.Ap k u)
    (a0 : 0 ≤ a) (ac : a < c) (s0 : 0 ≤ a + z) (e : u = a*(c-k) + z*c) :
    a + z < k ∧ (hW S c k (a+z).toNat : Int) = a := by
  have kp := hk.2.1
  have st : (((a+z).toNat : Nat) : Int) = a + z := Int.toNat_of_nonneg s0
  have eu : u = (((a+z).toNat : Nat) : Int)*c - a*k := by
    rw [st, e, Int.mul_sub, Int.add_mul]; rw [Int.mul_comm a c]; omega
  by_cases big : k ≤ a + z
  · exfalso
    apply hu.2
    have m1 := S.natMul hc.1 (a + z - k).toNat
    have m2 := S.natMul hk.1 (c - a - 1).toNat
    rw [show u - k = ((a + z - k).toNat : Int)*c + ((c - a - 1).toNat : Int)*k by
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), eu, st]
      simp only [Int.sub_mul, Int.add_mul, Int.one_mul]; rw [Int.mul_comm k c]; omega]
    exact S.add m1 m2
  · refine ⟨by omega, ?_⟩
    have ha : (((a.toNat : Nat) : Int)) = a := Int.toNat_of_nonneg a0
    have := hWeq hc hk (t := (a+z).toNat) (j := a.toNat) (by rw [ha, ← eu]; exact hu)
    rw [← this, ha]

/-- the walk statement "no wrap among pure elements" gives `PosNoWrap`. -/
theorem posNoWrapOfWalk {g η K : Int} {L : Nat} (D : S.DSet c k g η K L)
    (hc : S.Atom c) (hk : S.Atom k)
    (noW : ∀ y z t : Nat, P20.Walk.IsWrap k.toNat c.toNat (hW S c k) y z t →
      Pure S k c ((y:Int)*c - (hW S c k y : Int)*k) → Pure S k c ((z:Int)*c - (hW S c k z : Int)*k) →
      False) :
    PosNoWrap S c k L := by
  intro a b u v za zb hu hv huv eu ev ha hb
  have np := D.npos; have mp := D.mpos
  have nb := D.nBound
  have s1 := D.posNonneg hu (t := (a:Int)) (z := za) (by omega) eu mp
  have s2 := D.posNonneg hv (t := (b:Int)) (z := zb) (by omega) ev mp
  obtain ⟨p1, h1⟩ := walkPos hc hk ⟨hu.1.1, hu.2⟩ (by omega) (by omega) s1 eu
  obtain ⟨p2, h2⟩ := walkPos hc hk ⟨hv.1.1, hv.2⟩ (by omega) (by omega) s2 ev
  have t1 : (((a:Int) + za).toNat : Int) = a + za := Int.toNat_of_nonneg s1
  have t2 : (((b:Int) + zb).toNat : Int) = b + zb := Int.toNat_of_nonneg s2
  have kt : (k.toNat : Int) = k := Int.toNat_of_nonneg (by omega)
  have ct : (c.toNat : Int) = c := Int.toNat_of_nonneg (by omega)
  apply Classical.byContradiction; intro big
  obtain ⟨T, hT⟩ : ∃ T : Nat, (T:Int) = (a:Int) + za + (b + zb) - k := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have spec := hWspec hc hk T
  have uv : u + v = ((a:Int) + za + (b + zb))*c - ((a:Int) + b)*k := by
    rw [eu, ev]; simp only [Int.add_mul, Int.mul_sub]; rw [Int.mul_comm (a:Int) c, Int.mul_comm (b:Int) c]; omega
  have eqT := apUnique hk spec ⟨huv.1.1, huv.2⟩ (z := (hW S c k T : Int) - ((a:Int) + b - c)) (by
    rw [uv, hT]; simp only [Int.sub_mul, Int.add_mul]; rw [Int.mul_comm k c]; omega)
  have hTv : (hW S c k T : Int) = (a:Int) + b - c := by
    rw [uv, hT] at eqT
    have e2 : (hW S c k T : Int)*k = ((a:Int) + b - c)*k := by
      simp only [Int.sub_mul, Int.add_mul] at eqT ⊢; rw [Int.mul_comm k c] at eqT; omega
    exact Int.eq_of_mul_eq_mul_right (by omega) e2
  apply noW ((a:Int) + za).toNat ((b:Int) + zb).toNat T
  · refine ⟨by omega, by omega, by omega, ?_⟩
    have := h1; have := h2; omega
  · rw [t1, h1, show ((a:Int) + za)*c - (a:Int)*k = u by rw [eu]; simp only [Int.add_mul, Int.mul_sub]; rw [Int.mul_comm (a:Int) c]; omega]
    exact hu
  · rw [t2, h2, show ((b:Int) + zb)*c - (b:Int)*k = v by rw [ev]; simp only [Int.add_mul, Int.mul_sub]; rw [Int.mul_comm (b:Int) c]; omega]
    exact hv

theorem copEquiv {c k : Int} (cp : 0 < c) (lt : c < k) :
    Nat.gcd c.natAbs (c-k).natAbs = Nat.gcd k.toNat c.toNat := by
  have h1 : c.natAbs = c.toNat := by omega
  have h2 : (c-k).natAbs = k.toNat - c.toNat := by omega
  rw [h1, h2, Nat.gcd_sub_self_right (by omega), Nat.gcd_comm]

/-- The η=F obligation in walk form: coprimality and no wrap among pure elements of the walk. -/
def WalkHyp116N : Prop := ∀ T : NS, T.Five → T.NG → ¬ T.Bound 4 → ∀ c k g η θ n m : Int,
  T.AlignedNG c k g η θ n m → η = T.F →
  (∀ p, T.ExternalNG g p → ¬ (T.Missing p ∧ T.Missing (η-p))) →
  Nat.gcd k.toNat c.toNat = 1 ∧
  ∀ y z t : Nat, P20.Walk.IsWrap k.toNat c.toNat (hW T c k) y z t →
    Pure T k c ((y:Int)*c - (hW T c k y : Int)*k) → Pure T k c ((z:Int)*c - (hW T c k z : Int)*k) →
    False

theorem fHypNGOfWalk (H : WalkHyp116N) : FHypNG116N := by
  intro T five ng b c k g η θ n m t h v
  obtain ⟨cop', noW⟩ := H T five ng b c k g η θ n m t h v
  have cp := t.left.2.1; have lt := t.lt
  have cop : Nat.gcd c.natAbs (c-k).natAbs = 1 := by rw [copEquiv cp lt]; exact cop'
  refine ⟨cop, fun L eL => ?_⟩
  obtain ⟨L', D, eL'⟩ := fSet t h cop
  have kp := t.right.2.1
  have : (L:Int) = L' := Int.eq_of_mul_eq_mul_right (by omega) (show (L:Int)*k = (L':Int)*k by omega)
  have hL : L = L' := by omega
  subst hL
  exact D.noWrapOfPos (posNoWrapOfWalk D t.left t.right noW)

theorem alignedVisibleOfWalk (H : WalkHyp116N) : AlignedVisible107 :=
  alignedVisibleOfHypNG (fHypNGOfWalk H)
end P20.NS
