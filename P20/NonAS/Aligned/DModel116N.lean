module

public import P20.NonAS.Aligned.GClose116N

@[expose] public section

namespace P20.NS
open P20.Knap116N

/-! A depth model of the aligned case independent of the branch: modulus `n`, chain atom `m`,
step `σ = n-m`.  Pure elements `Ap n w ∧ ¬ Uses w m` sit in classes `t·σ` with `t ≤ n-L-1`. -/

theorem bezout : ∀ a b : Nat, ∃ x y : Int, x*a + y*b = Nat.gcd a b := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n _ ih =>
    obtain ⟨x, y, e⟩ := ih
    rw [Nat.gcd_rec]
    refine ⟨y - x*((n/m : Nat):Int), x, ?_⟩
    have h := Nat.mod_add_div n m
    have h' : ((n % m : Nat):Int) + (m:Int) * ((n/m : Nat):Int) = n := by exact_mod_cast h
    rw [← e, ← h']
    simp only [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm (m:Int)]
    omega

variable (S : NS)

structure DSet (n m g η K : Int) (L : Nat) : Prop where
  hn : S.Atom n
  hm : S.Atom m
  part : ∀ w, S.mem w → (S.Ap n w ↔ S.mem (K-w) ∨ S.ExternalNG g (w-n) ∨
      ∃ j : Nat, 1 ≤ j ∧ j ≤ L ∧ w = (j:Int)*m)
  Kmem : S.mem K
  Kap : ¬ S.mem (K-n)
  Kuse : ¬ S.Uses K m
  Kcls : K = (n-L-1)*(n-m) + ((L:Int)-(n-m))*n
  excl : ∀ w, S.mem (K-w) → ¬ S.ExternalNG g (w-n)
  extM : ∀ p, S.ExternalNG g p → ¬ S.Uses (p+n) m
  refl : ∀ p, S.ExternalNG g p → S.ExternalNG g (η-p)
  eK : K = η + n
  cop : Nat.gcd n.natAbs (n-m).natAbs = 1

/-- the depth-`t` pure element (junk outside the box). -/
noncomputable def ptD (S : NS) (n m : Int) (t : Nat) : Int :=
  open Classical in
  if h : ∃ w, Pure S m n w ∧ ∃ z : Int, w = (t:Int)*(n-m) + z*n then Classical.choose h else 0

/-- no wrap-around: depths of pure summands add inside the box. -/
def NoWrap (S : NS) (n m : Int) (L : Nat) : Prop :=
  ∀ (a b : Nat) (u v za zb : Int), Pure S m n u → Pure S m n v → Pure S m n (u+v) →
    u = (a:Int)*(n-m) + za*n → v = (b:Int)*(n-m) + zb*n →
    (a:Int) ≤ n-L-1 → (b:Int) ≤ n-L-1 → ((a+b : Nat):Int) ≤ n-L-1

variable {S} {n m g η K : Int} {L : Nat}
namespace DSet
variable (D : S.DSet n m g η K L)
include D

theorem npos : 0 < n := D.hn.2.1
theorem mpos : 0 < m := D.hm.2.1

theorem apEq {u v z : Int} (hu : S.Ap n u) (hv : S.Ap n v) (e : v = u + z*n) : u = v := by
  have kp := D.npos
  rcases Int.lt_trichotomy z 0 with h | h | h
  · exfalso; apply hu.2
    have := S.natMul D.hn.1 (-z-1).toNat
    rw [show u - n = v + ((-z-1).toNat : Int)*n by rw [Int.toNat_of_nonneg (by omega), e]; rw [Int.sub_mul, Int.neg_mul, Int.one_mul]; omega]
    exact S.add hv.1 this
  · subst h; simp at e; exact e.symm
  · exfalso; apply hv.2
    have := S.natMul D.hn.1 (z-1).toNat
    rw [show v - n = u + ((z-1).toNat : Int)*n by rw [Int.toNat_of_nonneg (by omega), e]; rw [Int.sub_mul, Int.one_mul]; omega]
    exact S.add hu.1 this

theorem apLe {u v z : Int} (hu : S.Ap n u) (hv : S.mem v) (e : v = u + z*n) : 0 ≤ z := by
  have kp := D.npos
  refine Int.not_lt.mp fun h => hu.2 ?_
  have := S.natMul D.hn.1 (-z-1).toNat
  rw [show u - n = v + ((-z-1).toNat : Int)*n by rw [Int.toNat_of_nonneg (by omega), e]; rw [Int.sub_mul, Int.neg_mul, Int.one_mul]; omega]
  exact S.add hv this

theorem apExists {v : Int} (hv : S.mem v) : ∃ u, ∃ z : Nat, S.Ap n u ∧ v = u + (z:Int)*n := by
  have kp := D.npos
  suffices H : ∀ N : Nat, ∀ v, v.toNat ≤ N → S.mem v → ∃ u, ∃ z : Nat, S.Ap n u ∧ v = u + (z:Int)*n from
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
    by_cases d : S.mem (v-n)
    · have := S.pos d
      obtain ⟨u, z, hu, e⟩ := ih (v-n) (by omega) d
      exact ⟨u, z+1, hu, by push_cast; rw [Int.add_mul, Int.one_mul]; omega⟩
    · exact ⟨v, 0, ⟨hv, d⟩, by simp⟩

/-- cancellation of the step modulo `n`. -/
theorem classEq {a z : Int} (h1 : -n < a) (h2 : a < n) (e : a*(n-m) = z*n) : a = 0 := by
  have np := D.npos
  have dv : n ∣ (n-m)*a := ⟨z, by rw [Int.mul_comm (n-m), e, Int.mul_comm]⟩
  have dn : n.natAbs ∣ (n-m).natAbs * a.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr dv
  have da := euclidNat D.cop dn
  rcases Nat.eq_zero_or_pos a.natAbs with h | h
  · omega
  · have := Nat.le_of_dvd h da; omega

theorem pureZero : Pure S m n 0 := by
  refine ⟨⟨S.zero, fun h => ?_⟩, fun h => ?_⟩
  · have := S.pos h; have := D.npos; omega
  · have := S.pos h; have := D.mpos; omega

/-- the Apéry element of a non-chain class is pure. -/
theorem apPure {u : Int} (hu : S.Ap n u) (nc : ¬ ∃ j : Nat, 1 ≤ j ∧ j ≤ L ∧ u = (j:Int)*m) :
    Pure S m n u := by
  refine ⟨hu, fun um => ?_⟩
  rcases (D.part u hu.1).mp hu with d | x | ch
  · apply D.Kuse; unfold Uses at *
    rw [show K - m = (K-u) + (u-m) by omega]; exact S.add d um
  · apply D.extM _ x; rw [show u - n + n = u by omega]; exact um
  · exact nc ch

/-- the chain classes `j·m` (`1 ≤ j ≤ L`) are not pure. -/
theorem depthBound {w d z : Int} (hw : Pure S m n w) (_d0 : 0 ≤ d) (dk : d < n)
    (e : w = d*(n-m) + z*n) : d ≤ n - L - 1 := by
  refine Int.not_lt.mp fun h => ?_
  have kp := D.npos
  obtain ⟨j, hj⟩ : ∃ j : Nat, (j:Int) = n - d := ⟨(n-d).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hjc : S.mem ((j:Int)*m) := S.natMul D.hm.1 j
  have ap : S.Ap n ((j:Int)*m) := (D.part _ hjc).mpr (.inr (.inr ⟨j, by omega, by omega, rfl⟩))
  have eq := D.apEq ap hw.1 (z := d - m + z) (by
    rw [e, hj, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.mul_comm n m]
    omega)
  apply hw.2; unfold Uses
  obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j-1, by omega⟩
  rw [← eq, show ((j0+1:Nat):Int)*m - m = (j0:Int)*m by push_cast; rw [Int.add_mul, Int.one_mul]; omega]
  exact S.natMul D.hm.1 j0

theorem nBound : 0 ≤ n - L - 1 :=
  D.depthBound D.pureZero (Int.le_refl 0) D.npos (z := 0) (by simp)

theorem kPure : Pure S m n K := ⟨⟨D.Kmem, D.Kap⟩, D.Kuse⟩

/-- every class `t·σ` with `t` in the box holds a pure element. -/
theorem exPure (t : Nat) (ht : (t:Int) ≤ n - L - 1) :
    ∃ w, Pure S m n w ∧ ∃ z : Int, w = (t:Int)*(n-m) + z*n := by
  have np := D.npos
  have mp := D.mpos
  obtain ⟨A, hA⟩ : ∃ A, A = (t:Int)*(n-m) := ⟨_, rfl⟩
  let z : Int := (A.natAbs : Int) + S.F + 1
  have hF := S.positive
  have zn : z ≤ z*n := by
    have : 0 ≤ z*(n-1) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_one] at this; omega
  have big : S.F < A + z*n := by omega
  obtain ⟨u, z', hu, e⟩ := D.apExists (S.tail big)
  refine ⟨u, D.apPure hu ?_, z - z', by rw [Int.sub_mul, ← hA]; omega⟩
  rintro ⟨j, j1, jL, ej⟩
  have := D.classEq (a := (t:Int) + j) (z := (j:Int) - z + z') (by omega) (by omega) (by
    rw [Int.add_mul, ← hA, Int.mul_sub, Int.add_mul, Int.sub_mul]
    omega)
  omega

theorem ptSpec {t : Nat} (ht : (t:Int) ≤ n - L - 1) :
    Pure S m n (ptD S n m t) ∧ ∃ z : Int, ptD S n m t = (t:Int)*(n-m) + z*n := by
  have h := D.exPure t ht
  unfold ptD
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem ptEq {t : Nat} {w z : Int} (ht : (t:Int) ≤ n - L - 1) (hw : Pure S m n w)
    (e : w = (t:Int)*(n-m) + z*n) : w = ptD S n m t := by
  obtain ⟨hp, z', e'⟩ := D.ptSpec ht
  exact D.apEq hw.1 hp.1 (z := z' - z) (by rw [Int.sub_mul]; omega)

theorem pt0 : ptD S n m 0 = 0 :=
  (D.ptEq (t := 0) (z := 0) (by have := D.nBound; omega) D.pureZero (by simp)).symm

theorem ptInj {a b : Nat} (ha : (a:Int) ≤ n - L - 1) (hb : (b:Int) ≤ n - L - 1)
    (e : ptD S n m a = ptD S n m b) : a = b := by
  obtain ⟨_, za, ea⟩ := D.ptSpec ha
  obtain ⟨_, zb, eb⟩ := D.ptSpec hb
  have := D.classEq (a := (a:Int) - b) (z := zb - za) (by omega) (by omega)
    (by rw [Int.sub_mul, Int.sub_mul]; omega)
  omega

/-- every pure element is some `ptD d` in the box (Bezout). -/
theorem depOf {w : Int} (hw : Pure S m n w) : ∃ d : Nat, (d:Int) ≤ n - L - 1 ∧ w = ptD S n m d := by
  have np := D.npos
  obtain ⟨x, y, e⟩ := bezout n.natAbs (n-m).natAbs
  rw [D.cop] at e
  have hn : (n.natAbs : Int) = n := Int.natAbs_of_nonneg (by omega)
  have habs : ((n-m).natAbs : Int) = n - m ∨ ((n-m).natAbs : Int) = -(n-m) := by omega
  obtain ⟨y', hy'⟩ : ∃ y' : Int, x*n + y'*(n-m) = 1 := by
    rcases habs with h | h
    · exact ⟨y, by rw [hn, h] at e; omega⟩
    · exact ⟨-y, by rw [hn, h, Int.mul_neg] at e; rw [Int.neg_mul]; omega⟩
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = (w*y') % n := ⟨_, rfl⟩
  have t0n := Int.emod_nonneg (w*y') (show n ≠ 0 by omega)
  have t0l := Int.emod_lt_of_pos (w*y') np
  have dm := Int.mul_ediv_add_emod (w*y') n
  obtain ⟨q, hq⟩ : ∃ q, q = (w*y')/n := ⟨_, rfl⟩
  have tq : t0 = w*y' - n*q := by rw [hq, ht0]; omega
  have e1 : t0*(n-m) = w*(y'*(n-m)) - (q*(n-m))*n := by
    rw [tq, Int.sub_mul, Int.mul_assoc w, Int.mul_assoc n, Int.mul_comm n]
  have e2 : w = w*(x*n) + w*(y'*(n-m)) := by rw [← Int.mul_add, hy', Int.mul_one]
  have ew : w = t0*(n-m) + (w*x + q*(n-m))*n := by
    rw [Int.add_mul, Int.mul_assoc w x n]; omega
  have bd := D.depthBound hw (by omega) (by omega) ew
  have tn : ((t0.toNat : Nat) : Int) = t0 := Int.toNat_of_nonneg (by omega)
  refine ⟨t0.toNat, by rw [tn]; exact bd, D.ptEq (z := w*x + q*(n-m)) (by rw [tn]; exact bd) hw ?_⟩
  rw [tn]; exact ew

/-- additivity under no wrap. -/
theorem addDep (nw : NoWrap S n m L) {a b w : Nat} (ha : (a:Int) ≤ n - L - 1) (hb : (b:Int) ≤ n - L - 1)
    (hw : (w:Int) ≤ n - L - 1) (e : ptD S n m a + ptD S n m b = ptD S n m w) : a + b = w := by
  obtain ⟨pa, za, ea⟩ := D.ptSpec ha
  obtain ⟨pb, zb, eb⟩ := D.ptSpec hb
  obtain ⟨pw, _, _⟩ := D.ptSpec hw
  have hab := nw a b _ _ za zb pa pb (by rw [e]; exact pw) ea eb ha hb
  have := D.ptEq (t := a+b) (w := ptD S n m a + ptD S n m b) (z := za + zb) hab (by rw [e]; exact pw) (by
    rw [ea, eb]; push_cast; rw [Int.add_mul, Int.add_mul]; omega)
  exact D.ptInj hab hw (by rw [← this]; exact e)

/-- residual atoms are pure. -/
theorem atomPure {a : Int} (ha : S.Atom a) (hc : a ≠ m) (hk : a ≠ n) : Pure S m n a := by
  refine ⟨⟨ha.1, fun h => ?_⟩, fun h => ?_⟩
  · rcases ha.2.2 _ _ h D.hn.1 (by omega) with e | e
    · exact hk (by omega)
    · have := D.npos; omega
  · unfold Uses at h
    rcases ha.2.2 _ _ h D.hm.1 (by omega) with e | e
    · exact hc (by omega)
    · have := D.mpos; omega

/-- adding a pure element of positive depth adds depths. -/
theorem addAtom {M a : Int} {D0 d : Nat} (nw : NoWrap S n m L) (hD : (D0:Int) ≤ n - L - 1) (hd : (d:Int) ≤ n - L - 1)
    (d1 : 0 < d) (eM : M = ptD S n m D0) (ea : a = ptD S n m d) (hp : Pure S m n (M + a)) :
    ((D0 + d : Nat) : Int) ≤ n - L - 1 ∧ M + a = ptD S n m (D0 + d) := by
  obtain ⟨w, hw, ew⟩ := D.depOf hp
  have := D.addDep nw hD hd hw (by rw [← eM, ← ea, ← ew])
  subst this
  exact ⟨hw, ew⟩

/-- depth of a monomial in three pure atoms. -/
theorem monoDep (nw : NoWrap S n m L) {a1 a2 a3 : Int} {d1 d2 d3 : Nat}
    (m1 : S.mem a1) (m2 : S.mem a2) (m3 : S.mem a3)
    (b1 : (d1:Int) ≤ n - L - 1) (b2 : (d2:Int) ≤ n - L - 1) (b3 : (d3:Int) ≤ n - L - 1)
    (p1 : 0 < d1) (p2 : 0 < d2) (p3 : 0 < d3)
    (e1 : a1 = ptD S n m d1) (e2 : a2 = ptD S n m d2) (e3 : a3 = ptD S n m d3) :
    ∀ i j l : Nat, Pure S m n ((i:Int)*a1+(j:Int)*a2+(l:Int)*a3) →
      ((i*d1 + j*d2 + l*d3 : Nat) : Int) ≤ n - L - 1 ∧
      (i:Int)*a1+(j:Int)*a2+(l:Int)*a3 = ptD S n m (i*d1 + j*d2 + l*d3) := by
  suffices H : ∀ q i j l : Nat, i + j + l = q → Pure S m n ((i:Int)*a1+(j:Int)*a2+(l:Int)*a3) →
      ((i*d1 + j*d2 + l*d3 : Nat) : Int) ≤ n - L - 1 ∧
      (i:Int)*a1+(j:Int)*a2+(l:Int)*a3 = ptD S n m (i*d1 + j*d2 + l*d3) from
    fun i j l => H _ i j l rfl
  intro q
  induction q with
  | zero =>
    intro i j l e hp
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ l = 0 := by omega
    simp only [Nat.zero_mul, Nat.add_zero, Int.natCast_zero, Int.zero_mul, Int.add_zero]
    exact ⟨by have := D.nBound; omega, D.pt0.symm⟩
  | succ q ih =>
    intro i j l e hp
    have mM := S.memRep m1 m2 m3
    by_cases hi : 0 < i
    · obtain ⟨i', rfl⟩ : ∃ i', i = i'+1 := ⟨i-1, by omega⟩
      have eq : ((i'+1:Nat):Int)*a1+(j:Int)*a2+(l:Int)*a3 = ((i':Int)*a1+(j:Int)*a2+(l:Int)*a3) + a1 := by
        push_cast; rw [Int.add_mul, Int.one_mul]; omega
      have hp' := GSet.pureDown hp m1 (by rw [eq, show (i':Int)*a1+(j:Int)*a2+(l:Int)*a3 + a1 - a1 = (i':Int)*a1+(j:Int)*a2+(l:Int)*a3 by omega]; exact mM i' j l)
      rw [eq, show (i':Int)*a1+(j:Int)*a2+(l:Int)*a3 + a1 - a1 = (i':Int)*a1+(j:Int)*a2+(l:Int)*a3 by omega] at hp'
      obtain ⟨b, e'⟩ := ih i' j l (by omega) hp'
      rw [eq] at hp ⊢
      have := D.addAtom nw b b1 p1 e' e1 hp
      rw [show (i'+1)*d1 + j*d2 + l*d3 = (i'*d1 + j*d2 + l*d3) + d1 by rw [Nat.succ_mul]; omega]
      exact this
    by_cases hj : 0 < j
    · obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
      have eq : (i:Int)*a1+((j'+1:Nat):Int)*a2+(l:Int)*a3 = ((i:Int)*a1+(j':Int)*a2+(l:Int)*a3) + a2 := by
        push_cast; rw [Int.add_mul, Int.one_mul]; omega
      have hp' := GSet.pureDown hp m2 (by rw [eq, show (i:Int)*a1+(j':Int)*a2+(l:Int)*a3 + a2 - a2 = (i:Int)*a1+(j':Int)*a2+(l:Int)*a3 by omega]; exact mM i j' l)
      rw [eq, show (i:Int)*a1+(j':Int)*a2+(l:Int)*a3 + a2 - a2 = (i:Int)*a1+(j':Int)*a2+(l:Int)*a3 by omega] at hp'
      obtain ⟨b, e'⟩ := ih i j' l (by omega) hp'
      rw [eq] at hp ⊢
      have := D.addAtom nw b b2 p2 e' e2 hp
      rw [show i*d1 + (j'+1)*d2 + l*d3 = (i*d1 + j'*d2 + l*d3) + d2 by rw [Nat.succ_mul]; omega]
      exact this
    have hl : 0 < l := by omega
    obtain ⟨l', rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
    have eq : (i:Int)*a1+(j:Int)*a2+((l'+1:Nat):Int)*a3 = ((i:Int)*a1+(j:Int)*a2+(l':Int)*a3) + a3 := by
      push_cast; rw [Int.add_mul, Int.one_mul]; omega
    have hp' := GSet.pureDown hp m3 (by rw [eq, show (i:Int)*a1+(j:Int)*a2+(l':Int)*a3 + a3 - a3 = (i:Int)*a1+(j:Int)*a2+(l':Int)*a3 by omega]; exact mM i j l')
    rw [eq, show (i:Int)*a1+(j:Int)*a2+(l':Int)*a3 + a3 - a3 = (i:Int)*a1+(j:Int)*a2+(l':Int)*a3 by omega] at hp'
    obtain ⟨b, e'⟩ := ih i j l' (by omega) hp'
    rw [eq] at hp ⊢
    have := D.addAtom nw b b3 p3 e' e3 hp
    rw [show i*d1 + j*d2 + (l'+1)*d3 = (i*d1 + j*d2 + l'*d3) + d3 by rw [Nat.succ_mul]; omega]
    exact this

/-- the knapsack value: `t·a1 = pt t + G t · n`. -/
noncomputable def gvalD (S : NS) (n m a1 : Int) (t : Nat) : Nat := (((t:Int)*a1 - ptD S n m t)/n).toNat

theorem gvalSpec {a1 : Int} (h1 : S.mem a1) (e1 : a1 = ptD S n m 1) {t : Nat}
    (ht : (t:Int) ≤ n - L - 1) (b1 : (1:Int) ≤ n - L - 1) :
    (t:Int)*a1 = ptD S n m t + (gvalD S n m a1 t : Int)*n := by
  have kp := D.npos
  obtain ⟨_, z1, ez1⟩ := D.ptSpec (t := 1) b1
  obtain ⟨hp, zt, ezt⟩ := D.ptSpec ht
  have eq : (t:Int)*a1 = ptD S n m t + ((t:Int)*z1 - zt)*n := by
    have : (t:Int)*(z1*n) = (t:Int)*z1*n := (Int.mul_assoc _ _ _).symm
    rw [e1, ez1, ezt]; simp only [Int.natCast_one, Int.one_mul, Int.mul_add, Int.sub_mul]; omega
  have nn := D.apLe hp.1 (S.natMul h1 t) eq
  have : ((t:Int)*a1 - ptD S n m t)/n = (t:Int)*z1 - zt := by
    rw [show (t:Int)*a1 - ptD S n m t = ((t:Int)*z1 - zt)*n by omega]
    exact Int.mul_ediv_cancel _ (by omega)
  unfold gvalD; rw [this, Int.toNat_of_nonneg nn]; omega

/-- strict gain: adding an item to an extra leaves the Apéry set. -/
theorem itemGain {a1 u p : Int} {a du v : Nat} (h1 : S.mem a1) (e1 : a1 = ptD S n m 1)
    (b1 : (1:Int) ≤ n - L - 1) (hu : S.mem u) (u0 : 0 < u)
    (eu : u = (du:Int)*a1 - (v:Int)*n) (hp : S.ExternalNG g p)
    (ha : (a:Int) ≤ n - L - 1) (ea : p + n = ptD S n m a) (hb : ((a+du : Nat):Int) ≤ n - L - 1) :
    gvalD S n m a1 a + v < gvalD S n m a1 (a+du) := by
  have kp := D.npos
  have ga := D.gvalSpec h1 e1 ha b1
  have gb := D.gvalSpec h1 e1 hb b1
  have hM : S.mem (ptD S n m a + u) := by rw [← ea]; exact S.add (hp.1.1.2 n D.hn.1 kp) hu
  have eqM : ptD S n m a + u = ptD S n m (a+du) +
      ((gvalD S n m a1 (a+du) : Int) - gvalD S n m a1 a - v)*n := by
    push_cast at gb; rw [Int.add_mul] at gb; rw [Int.sub_mul, Int.sub_mul]; omega
  have nn := D.apLe (D.ptSpec hb).1.1 hM eqM
  refine Nat.lt_of_le_of_ne (by omega) fun hne => ?_
  have e0 : ptD S n m a + u = ptD S n m (a+du) := by
    rw [eqM, show (gvalD S n m a1 (a+du) : Int) - gvalD S n m a1 a - v = 0 by omega]; simp
  have hpure := (D.ptSpec hb).1
  rw [← e0] at hpure
  rcases (D.part _ hM).mp hpure.1 with d | x | ⟨j, j1, _, ej⟩
  · apply D.excl (p+n) (by rw [show K-(p+n) = K-(ptD S n m a+u) + u by omega]; exact S.add d hu)
    rw [show p+n-n = p by omega]; exact hp
  · apply S.excludes hp.1.1 x.1.1 (by omega)
    rw [show ptD S n m a + u - n - p = u by omega]; exact hu
  · apply hpure.2; unfold Uses
    obtain ⟨j0, rfl⟩ : ∃ j0, j = j0+1 := ⟨j-1, by omega⟩
    rw [ej, show ((j0+1:Nat):Int)*m - m = (j0:Int)*m by push_cast; rw [Int.add_mul, Int.one_mul]; omega]
    exact S.natMul D.hm.1 j0

/-- the external depth (junk off the externals). -/
noncomputable def edepD (S : NS) (n m : Int) (L : Nat) (p : Int) : Nat :=
  open Classical in
  if h : ∃ d : Nat, (d:Int) ≤ n - L - 1 ∧ p + n = ptD S n m d then Classical.choose h else 0

theorem edepSpec {p : Int} (hp : S.ExternalNG g p) :
    (edepD S n m L p : Int) ≤ n - L - 1 ∧ p + n = ptD S n m (edepD S n m L p) := by
  have kp := D.npos
  have hm : S.mem (p+n) := hp.1.1.2 n D.hn.1 kp
  have pure : Pure S m n (p+n) :=
    ⟨(D.part _ hm).mpr (.inr (.inl (by rw [show p+n-n = p by omega]; exact hp))), D.extM p hp⟩
  have h := D.depOf pure
  unfold edepD; rw [dif_pos h]; exact Classical.choose_spec h

omit D in
/-- monomial identity for the knapsack. -/
theorem monoId {a1 a2 a3 : Int} {r s β γ i j l : Nat}
    (e2 : a2 = (r:Int)*a1 - (β:Int)*n) (e3 : a3 = (s:Int)*a1 - (γ:Int)*n) :
    (i:Int)*a1 + (j:Int)*a2 + (l:Int)*a3 = ((i + j*r + l*s : Nat):Int)*a1 - ((j*β + l*γ : Nat):Int)*n := by
  rw [e2, e3]; push_cast
  simp only [Int.mul_sub, Int.add_mul, Int.mul_assoc]; omega

/-- **The η=g envelope.** With residual atoms `a1, a2, a3` at depths `1 < r < s`,
the aligned case satisfies the knapsack interface. -/
theorem envelope (nw : NoWrap S n m L) {a1 a2 a3 : Int} {r s : Nat}
    (cover : ∀ z, S.Atom z → z=m ∨ z=n ∨ z=a1 ∨ z=a2 ∨ z=a3)
    (h1 : S.Atom a1) (h2 : S.Atom a2) (h3 : S.Atom a3)
    (e1 : a1 = ptD S n m 1) (e2 : a2 = ptD S n m r) (e3 : a3 = ptD S n m s)
    (hr : 1 < r) (hrs : r < s) (bs : (s:Int) ≤ n - L - 1) : S.EnvelopeNG g η := by
  have kp := D.npos
  have cp := D.mpos
  have nb := D.nBound
  have b1 : (1:Int) ≤ n - L - 1 := by omega
  have br : (r:Int) ≤ n - L - 1 := by omega
  obtain ⟨N, hN⟩ : ∃ N : Nat, (N:Int) = n - L - 1 := ⟨(n-L-1).toNat, Int.toNat_of_nonneg nb⟩
  have box : ∀ t : Nat, t ≤ N ↔ (t:Int) ≤ n - L - 1 := fun t => by omega
  have gs := fun t (ht : t ≤ N) => D.gvalSpec h1.1 e1 ((box t).mp ht) b1
  obtain ⟨β, hβ⟩ : ∃ β, β = gvalD S n m a1 r := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = gvalD S n m a1 s := ⟨_, rfl⟩
  have ea2 : a2 = (r:Int)*a1 - (β:Int)*n := by have := gs r (by omega); rw [hβ, e2]; omega
  have ea3 : a3 = (s:Int)*a1 - (γ:Int)*n := by have := gs s (by omega); rw [hγ, e3]; omega
  have ea1 : a1 = ((1:Nat):Int)*a1 - ((0:Nat):Int)*n := by simp
  refine ⟨r, s, β, γ, N, gvalD S n m a1, edepD S n m L, ⟨?_, ?_⟩, by omega, hrs, ?_, ?_, ?_⟩
  · -- le
    intro t ht j l hw
    have mm := S.memRep h1.1 h2.1 h3.1 (t - j*r - l*s) j l
    rw [monoId ea2 ea3, show t - j*r - l*s + j*r + l*s = t by omega] at mm
    have g := gs t ht
    have := D.apLe (D.ptSpec ((box t).mp ht)).1.1 mm (z := (gvalD S n m a1 t : Int) - ((j*β + l*γ : Nat) : Int))
      (by rw [Int.sub_mul]; omega)
    push_cast at this ⊢; omega
  · -- ach
    intro t ht
    have hp := (D.ptSpec ((box t).mp ht)).1
    obtain ⟨i, j, l, e⟩ := S.pureRepr cover hp.1.1 hp.2 (GSet.pureNoK hp)
    obtain ⟨bb, ee⟩ := D.monoDep nw (d1 := 1) (d2 := r) (d3 := s) h1.1 h2.1 h3.1 (by simpa using b1) br bs (by omega) (by omega) (by omega) e1 e2 e3 i j l
      (by rw [← e]; exact hp)
    have tt := D.ptInj ((box t).mp ht) bb (by rw [← ee, ← e])
    simp only [Nat.mul_one] at tt bb
    refine ⟨j, l, by omega, ?_⟩
    have g := gs t ht
    have := monoId (i := i) (j := j) (l := l) ea2 ea3
    rw [← e, ← tt] at this
    have hk : (gvalD S n m a1 t : Int) * n = ((j*β + l*γ : Nat) : Int) * n := by omega
    have := Int.eq_of_mul_eq_mul_right (by omega) hk
    omega
  · -- β > 0
    refine Nat.pos_of_ne_zero fun b0 => ?_
    rw [b0] at ea2; simp at ea2
    have := h2.2.2 a1 (((r-1 : Nat):Int)*a1) h1.1 (S.natMul h1.1 _) (by
      rw [ea2, show r = (r-1)+1 by omega]; push_cast; rw [Int.add_mul, Int.one_mul]; omega)
    have p1 := h1.2.1
    have : 0 < ((r-1 : Nat):Int)*a1 := Int.mul_pos (by omega) p1
    omega
  · -- externals
    intro p hp
    obtain ⟨ba, ea⟩ := D.edepSpec hp
    obtain ⟨bb, eb⟩ := D.edepSpec (D.refl p hp)
    have hK := D.kPure
    have eK := D.Kcls
    have pN : K = ptD S n m N := D.ptEq (t := N) (z := (L:Int) - (n-m)) (by omega) hK (by rw [hN]; exact eK)
    obtain ⟨_, za, eza⟩ := D.ptSpec ba
    obtain ⟨_, zb, ezb⟩ := D.ptSpec bb
    obtain ⟨_, zN, ezN⟩ := D.ptSpec (t := N) (by omega)
    have gK := D.eK
    have sum : edepD S n m L p + edepD S n m L (η-p) = N := by
      have := D.classEq (a := (edepD S n m L p : Int) + edepD S n m L (η-p) - N) (z := zN + 1 - za - zb)
        (by omega) (by omega) (by simp only [Int.sub_mul, Int.add_mul, Int.one_mul]; omega)
      omega
    have aN : edepD S n m L p ≤ N := by omega
    refine ⟨aN, by omega, ?_, ?_⟩
    · -- deficiency one
      have g1 := gs _ aN
      have g2 := gs (N - edepD S n m L p) (by omega)
      have g3 := gs N (Nat.le_refl _)
      rw [show N - edepD S n m L p = edepD S n m L (η-p) by omega] at g2 ⊢
      have hs : ((edepD S n m L p : Nat) : Int)*a1 + ((edepD S n m L (η-p) : Nat) : Int)*a1 = (N:Int)*a1 := by
        rw [← Int.add_mul]; push_cast; rw [← sum]; push_cast; rfl
      have hk : ((gvalD S n m a1 N : Nat) : Int) * n =
          ((gvalD S n m a1 (edepD S n m L p) + gvalD S n m a1 (edepD S n m L (η-p)) + 1 : Nat) : Int) * n := by
        push_cast; rw [Int.add_mul, Int.add_mul, Int.one_mul]; omega
      have := Int.eq_of_mul_eq_mul_right (by omega) hk
      omega
    · -- maximality
      refine ⟨fun hb => ?_, fun hb => ?_, fun hb => ?_⟩
      · have := D.itemGain h1.1 e1 b1 h1.1 h1.2.1 ea1 hp ba ea (by push_cast; omega)
        omega
      · exact D.itemGain h1.1 e1 b1 h2.1 h2.2.1 ea2 hp ba ea (by push_cast; omega)
      · exact D.itemGain h1.1 e1 b1 h3.1 h3.2.1 ea3 hp ba ea (by push_cast; omega)
  · -- injectivity
    intro p q hp hq e
    have := (D.edepSpec hp).2
    have := (D.edepSpec hq).2
    rw [e] at *
    omega

/-- the depth-one element is a residual atom, and the other two have larger distinct depths. -/
theorem labels (nw : NoWrap S n m L) {x y z : Int} (hx : S.Atom x) (hy : S.Atom y) (hz : S.Atom z)
    (xc : x ≠ m) (xk : x ≠ n) (yc : y ≠ m) (yk : y ≠ n) (zc : z ≠ m) (zk : z ≠ n)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (cover : ∀ w, S.Atom w → w=m ∨ w=n ∨ w=x ∨ w=y ∨ w=z) :
    S.EnvelopeNG g η := by
  have kp := D.npos
  obtain ⟨dx, bx, ex⟩ := D.depOf (D.atomPure hx xc xk)
  obtain ⟨dy, by', ey⟩ := D.depOf (D.atomPure hy yc yk)
  obtain ⟨dz, bz, ez⟩ := D.depOf (D.atomPure hz zc zk)
  have p0 := D.pt0
  have px : 0 < dx := Nat.pos_of_ne_zero fun h => by rw [h, p0] at ex; have := hx.2.1; omega
  have py : 0 < dy := Nat.pos_of_ne_zero fun h => by rw [h, p0] at ey; have := hy.2.1; omega
  have pz : 0 < dz := Nat.pos_of_ne_zero fun h => by rw [h, p0] at ez; have := hz.2.1; omega
  have b1 : (1:Int) ≤ n - L - 1 := by omega
  have hp1 := (D.ptSpec (t := 1) (by simpa using b1)).1
  obtain ⟨i, j, l, e⟩ := S.pureRepr cover hp1.1.1 hp1.2 (GSet.pureNoK hp1)
  obtain ⟨bb, ee⟩ := D.monoDep nw hx.1 hy.1 hz.1 bx by' bz px py pz ex ey ez i j l (by rw [← e]; exact hp1)
  have one := D.ptInj (a := 1) (by simpa using b1) bb (by rw [← ee, ← e])
  have li := Nat.le_mul_of_pos_right i px
  have lj := Nat.le_mul_of_pos_right j py
  have ll := Nat.le_mul_of_pos_right l pz
  -- distinct depths
  have dxy : dx ≠ dy := fun h => xy (by rw [ex, ey, h])
  have dxz : dx ≠ dz := fun h => xz (by rw [ex, ez, h])
  have dyz : dy ≠ dz := fun h => yz (by rw [ey, ez, h])
  have perm : ∀ a1 a2 a3 : Int, (∀ w, w=x ∨ w=y ∨ w=z → w=a1 ∨ w=a2 ∨ w=a3) →
      ∀ w, S.Atom w → w=m ∨ w=n ∨ w=a1 ∨ w=a2 ∨ w=a3 := by
    intro a1 a2 a3 hperm w hw
    rcases cover w hw with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hperm w h))
  have depthOne : (dx = 1) ∨ (dy = 1) ∨ (dz = 1) := by
    have : (i = 1 ∧ j = 0 ∧ l = 0) ∨ (i = 0 ∧ j = 1 ∧ l = 0) ∨ (i = 0 ∧ j = 0 ∧ l = 1) ∨
        (i = 0 ∧ j = 0 ∧ l = 0) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp at one <;> omega
  rcases depthOne with h1 | h1 | h1
  · rcases Nat.lt_or_ge dy dz with h | h
    · exact D.envelope nw (perm x y z (fun w h => h)) hx hy hz (by rw [ex, h1]) ey ez (by omega) h bz
    · exact D.envelope nw (perm x z y (fun w h => by rcases h with h|h|h <;> simp [h])) hx hz hy
        (by rw [ex, h1]) ez ey (by omega) (by omega) by'
  · rcases Nat.lt_or_ge dx dz with h | h
    · exact D.envelope nw (perm y x z (fun w h => by rcases h with h|h|h <;> simp [h])) hy hx hz
        (by rw [ey, h1]) ex ez (by omega) h bz
    · exact D.envelope nw (perm y z x (fun w h => by rcases h with h|h|h <;> simp [h])) hy hz hx
        (by rw [ey, h1]) ez ex (by omega) (by omega) bx
  · rcases Nat.lt_or_ge dx dy with h | h
    · exact D.envelope nw (perm z x y (fun w h => by rcases h with h|h|h <;> simp [h])) hz hx hy
        (by rw [ez, h1]) ex ey (by omega) h by'
    · exact D.envelope nw (perm z y x (fun w h => by rcases h with h|h|h <;> simp [h])) hz hy hx
        (by rw [ez, h1]) ey ex (by omega) (by omega) bx

end DSet
end P20.NS

namespace P20.NS
open P20.Knap116N
variable {S : NS} {c k g η θ n m : Int}

/-- the η=F aligned case gives a depth set (modulus `c`, chain atom `k`), given coprimality. -/
theorem fSet (t : S.AlignedNG c k g η θ n m) (h : η = S.F)
    (cop : Nat.gcd c.natAbs (c-k).natAbs = 1) :
    ∃ L : Nat, S.DSet c k g η (S.F+c) L ∧ g + c = (L:Int)*k := by
  rcases t.order with ⟨a, b, _, d⟩ | ⟨a, b, e, _⟩
  · subst n m θ
    obtain ⟨L, _, e, part⟩ := S.aperyPartition t
    rw [multValue] at e
    have eq := t.eq
    refine ⟨L, ⟨t.left, t.right, ?_, S.tail (by have := t.left.2.1; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, cop⟩, e⟩
    · intro w hw; simpa [multValue] using part w hw
    · rw [show S.F+c-c = S.F by omega]; exact S.gap
    · unfold Uses; rw [show S.F+c-k = g by omega]; exact t.label.1.1
    · simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.one_mul, Int.mul_comm k c,
        Int.mul_comm (L:Int) c, Int.mul_comm k (L:Int)]
      omega
    · intro w hw hx; exact S.pureExclusive t hw hx
    · intro p hp; exact (S.extraCK t hp).2
    · intro p hp; exact (S.reflectExternal t hp).1
    · exact t.first.symm
  · exfalso; subst e; have := t.label.2; omega

/-- The η=F residual hypotheses: coprimality of the cores and no wrap-around of depths. -/
def FHyp116N : Prop := ∀ T : NS, T.Five → ∀ c k g η θ n m : Int,
  T.AlignedNG c k g η θ n m → η = T.F →
  Nat.gcd c.natAbs (c-k).natAbs = 1 ∧ ∀ L : Nat, g + c = (L:Int)*k → NoWrap T c k L

theorem fEnvelopeOfHyp (H : FHyp116N) : FEnvelope116N := by
  intro T five c k g η θ n m t h
  obtain ⟨cop, nw⟩ := H T five c k g η θ n m t h
  obtain ⟨L, D, eL⟩ := fSet t h cop
  obtain ⟨x, y, z, hx, hy, hz, xc, xk, yc, yk, zc, zk, xy, xz, yz, cover⟩ :=
    residual3 five t.right t.left (by have := t.lt; omega)
  exact D.labels (nw L eL) hx hy hz xc xk yc yk zc zk xy xz yz cover

theorem alignedVisibleOfHyp (H : FHyp116N) : AlignedVisible107 :=
  alignedVisibleOfF (fEnvelopeOfHyp H)
end P20.NS
