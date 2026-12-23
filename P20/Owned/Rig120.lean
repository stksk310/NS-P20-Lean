module

public import P20.Owned.MidBuild120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS)

/-- A complementary pair `p,q` of rigid (Packed) colours on a five-atom frame (E119R base). -/
structure Rig (p q n0 n1 n2 n3 n4 : Int) : Prop where
  asym : S.AS
  nc : S.NoCross
  hp : S.P p
  hq : S.P q
  pq : p + q = S.F
  ne : p ≠ q
  frame : S.Frame n0 n1 n2 n3 n4
  tour : ∀ i j, S.Atom i → S.Atom j → i ≠ j → S.Fill p i j ∨ S.Fill q j i

/-- The row `(r,i)` has exactly the two Fill targets `a,b`. -/
structure Row (r i a b : Int) : Prop where
  fa : S.Fill r i a
  fb : S.Fill r i b
  ab : a ≠ b
  only : ∀ x, S.Atom x → S.Fill r i x → x = a ∨ x = b

variable {S}

theorem Rig.swap {p q n0 n1 n2 n3 n4 : Int} (R : S.Rig p q n0 n1 n2 n3 n4) :
    S.Rig q p n0 n1 n2 n3 n4 :=
  ⟨R.asym, R.nc, R.hq, R.hp, by have := R.pq; omega, fun h => R.ne h.symm, R.frame,
    fun i j hi hj ne => (R.tour j i hj hi (fun h => ne h.symm)).symm⟩

/-- Two rows of different labels never have the same value. -/
theorem Rig.noCoin {p q n0 n1 n2 n3 n4 : Int} (R : S.Rig p q n0 n1 n2 n3 n4) {i k : Int}
    (hi : S.Atom i) (hk : S.Atom k) (e : p + i = q + k) : False := by
  have pq := R.pq
  have ik : i ≠ k := fun h => R.ne (by omega)
  rcases R.tour i k hi hk ik with (u|⟨_,_,_,n⟩)|(u|⟨_,_,_,n⟩)
  · exact R.hq.1.1 (by unfold Uses at u; rwa [show p + i - k = q by omega] at u)
  · exact n (by omega)
  · exact R.hp.1.1 (by unfold Uses at u; rwa [show q + k - i = p by omega] at u)
  · exact n (by omega)

/-- Every Fill target of a row is used by any strictly larger value. -/
theorem fillUp {r i a W : Int} (hr : S.P r) (u : S.Fill r i a) (hW : S.mem W) (W0 : W ≠ 0) :
    S.mem (r + i + W - a) := by
  have := S.pos hW
  rcases u with u|⟨_,_,h,_⟩
  · exact S.via (S.add u hW) (by omega)
  · exact S.via (h.1.2 W hW (by omega)) (by omega)

/-- **Lemma M of E119R, in general form**: no row value dominates another one. -/
theorem noDom {r r' i k a b c d : Int} (hr : S.P r) (hi : S.Atom i) (ha : S.Atom a)
    (hb : S.Atom b) (R1 : S.Row r i a b) (R2 : S.Row r' k c d) (ne : r' + k ≠ r + i)
    (m : S.mem (r' + k - (r + i))) : False := by
  have W0 : r' + k - (r + i) ≠ 0 := by omega
  have p0 := S.pos m
  have ui : S.Uses (r' + k) i := by
    unfold Uses; exact S.via (hr.1.2 _ m (by omega)) (by omega)
  have ua : S.Uses (r' + k) a := by
    unfold Uses; exact S.via (fillUp hr R1.fa m W0) (by omega)
  have ub : S.Uses (r' + k) b := by
    unfold Uses; exact S.via (fillUp hr R1.fb m W0) (by omega)
  have ia : a ≠ i := fun h => S.fillDiag120 hr i (h ▸ R1.fa)
  have ib : b ≠ i := fun h => S.fillDiag120 hr i (h ▸ R1.fb)
  have := R1.ab
  rcases R2.only i hi (.inl ui) with h1|h1 <;> rcases R2.only a ha (.inl ua) with h2|h2 <;>
    rcases R2.only b hb (.inl ub) with h3|h3 <;> omega

/-- Nonnegative combinations of the frame. -/
theorem combMem {n0 n1 n2 n3 n4 : Int} (fr : S.Frame n0 n1 n2 n3 n4) {c0 c1 c2 c3 c4 : Int}
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) :
    S.mem (c0*n0 + c1*n1 + c2*n2 + c3*n3 + c4*n4) :=
  S.add (S.add (S.add (S.add (S.scaleMem fr.ha.1 h0) (S.scaleMem fr.hx.1 h1))
    (S.scaleMem fr.hi.1 h2)) (S.scaleMem fr.hj.1 h3)) (S.scaleMem fr.hk.1 h4)

/-- A value written as a nonnegative combination uses every atom with positive coefficient. -/
theorem combUses {n0 n1 n2 n3 n4 V : Int} (fr : S.Frame n0 n1 n2 n3 n4) {c0 c1 c2 c3 c4 : Int}
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4)
    (e : V = c0*n0 + c1*n1 + c2*n2 + c3*n3 + c4*n4) :
    S.mem V ∧ (1 ≤ c0 → S.Uses V n0) ∧ (1 ≤ c1 → S.Uses V n1) ∧ (1 ≤ c2 → S.Uses V n2) ∧
      (1 ≤ c3 → S.Uses V n3) ∧ (1 ≤ c4 → S.Uses V n4) := by
  refine ⟨e ▸ combMem fr h0 h1 h2 h3 h4, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_,
    fun c => ?_⟩ <;> unfold Uses
  · exact S.via (combMem fr (c0 := c0-1) (by omega) h1 h2 h3 h4)
      (by simp only [Int.sub_mul, Int.one_mul]; omega)
  · exact S.via (combMem fr (c1 := c1-1) h0 (by omega) h2 h3 h4)
      (by simp only [Int.sub_mul, Int.one_mul]; omega)
  · exact S.via (combMem fr (c2 := c2-1) h0 h1 (by omega) h3 h4)
      (by simp only [Int.sub_mul, Int.one_mul]; omega)
  · exact S.via (combMem fr (c3 := c3-1) h0 h1 h2 (by omega) h4)
      (by simp only [Int.sub_mul, Int.one_mul]; omega)
  · exact S.via (combMem fr (c4 := c4-1) h0 h1 h2 h3 (by omega))
      (by simp only [Int.sub_mul, Int.one_mul]; omega)

end
end P20.NS
