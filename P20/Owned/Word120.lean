module

public import P20.Owned.Rig120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

theorem Row.swap {r i a b : Int} (R : S.Row r i a b) : S.Row r i b a :=
  ⟨R.fb, R.fa, fun h => R.ab h.symm, fun x hx u => (R.only x hx u).symm⟩

theorem listSum2 {a b : Int} : ∀ w : List Int, (∀ y ∈ w, y = a ∨ y = b) →
    ∃ X I : Int, 0 ≤ X ∧ 0 ≤ I ∧ w.sum = X*a + I*b
  | [], _ => ⟨0, 0, by omega, by omega, by simp⟩
  | y :: w, h => by
    obtain ⟨X, I, hX, hI, e⟩ := listSum2 w (fun z hz => h z (by simp [hz]))
    rcases h y (by simp) with rfl|rfl
    · exact ⟨X+1, I, by omega, hI, by rw [List.sum_cons, e]; simp only [Int.add_mul, Int.one_mul]; omega⟩
    · exact ⟨X, I+1, hX, by omega, by rw [List.sum_cons, e]; simp only [Int.add_mul, Int.one_mul]; omega⟩

/-- A value whose used atoms lie in `{a,b}` is a word in `a,b` (no frame needed). -/
theorem rowWordAny {v a b : Int} (hv : S.mem v)
    (only : ∀ z, S.Atom z → S.Uses v z → z = a ∨ z = b) :
    ∃ X I : Int, 0 ≤ X ∧ 0 ≤ I ∧ v = X*a + I*b := by
  obtain ⟨w, hw, e⟩ := S.factor hv
  obtain ⟨X, I, hX, hI, e'⟩ := listSum2 (a := a) (b := b) w (fun y hy =>
    only y (hw y hy) (by unfold Uses; rw [← e]; exact S.sumErase hw hy))
  exact ⟨X, I, hX, hI, by omega⟩

theorem usesWord {v a b : Int} (hv : S.mem v) (ha : S.Atom a)
    (only : ∀ z, S.Atom z → S.Uses v z → z = a ∨ z = b) (u : S.Uses v a) :
    ∃ X I : Int, 1 ≤ X ∧ 0 ≤ I ∧ v = X*a + I*b := by
  obtain ⟨X, I, hX, hI, e⟩ := rowWordAny (v := v - a) (a := a) (b := b) u (fun z hz w =>
    only z hz (by unfold Uses at w ⊢; exact S.via (S.add w ha.1) (by omega)))
  exact ⟨X+1, I, by omega, hI, by simp only [Int.add_mul, Int.one_mul]; omega⟩

/-- A word chosen with preference for cohabitation (E119R base, choice of words). -/
theorem rowWordCoh {v a b : Int} (hv : S.mem v)
    (only : ∀ z, S.Atom z → S.Uses v z → z = a ∨ z = b) :
    ∃ X I : Int, 0 ≤ X ∧ 0 ≤ I ∧ v = X*a + I*b ∧
      ∀ X' I' : Int, 1 ≤ X' → 1 ≤ I' → v = X'*a + I'*b → 1 ≤ X ∧ 1 ≤ I := by
  by_cases h : ∃ X' I' : Int, 1 ≤ X' ∧ 1 ≤ I' ∧ v = X'*a + I'*b
  · obtain ⟨X, I, hX, hI, e⟩ := h
    exact ⟨X, I, by omega, by omega, e, fun _ _ _ _ _ => ⟨hX, hI⟩⟩
  · obtain ⟨X, I, hX, hI, e⟩ := rowWordAny hv only
    exact ⟨X, I, hX, hI, e, fun X' I' a b c => (h ⟨X', I', a, b, c⟩).elim⟩

/-- Two distinct rows with single-letter words on the same atom contradict lemma M. -/
theorem cmpRows {r1 i1 a1 b1 r2 i2 a2 b2 z c1 c2 : Int} (h1 : S.P r1) (h2 : S.P r2)
    (hi1 : S.Atom i1) (ha1 : S.Atom a1) (hb1 : S.Atom b1)
    (hi2 : S.Atom i2) (ha2 : S.Atom a2) (hb2 : S.Atom b2)
    (R1 : S.Row r1 i1 a1 b1) (R2 : S.Row r2 i2 a2 b2) (hz : S.Atom z)
    (e1 : r1 + i1 = c1*z) (e2 : r2 + i2 = c2*z) (ne : r1 + i1 ≠ r2 + i2) : False := by
  rcases (by omega : c1 ≤ c2 ∨ c2 ≤ c1) with c|c
  · exact noDom h1 hi1 ha1 hb1 R1 R2 (fun e => ne e.symm)
      (S.via (S.scaleMem hz.1 (n := c2 - c1) (by omega)) (by simp only [Int.sub_mul]; omega))
  · exact noDom h2 hi2 ha2 hb2 R2 R1 ne
      (S.via (S.scaleMem hz.1 (n := c1 - c2) (by omega)) (by simp only [Int.sub_mul]; omega))

/-- Property (N) of E119R base: opposite one-support rows use each other's input. -/
theorem Rig.cross {p q n0 n1 n2 n3 n4 i j x y : Int} (R : S.Rig p q n0 n1 n2 n3 n4)
    (hi : S.Atom i) (hj : S.Atom j) (hx : S.Atom x) (hy : S.Atom y) (ij : i ≠ j)
    (sx : S.Single (p + i) x) (sy : S.Single (q + j) y) :
    S.Uses (p + i) j ∨ S.Uses (q + j) i := by
  have pq := R.pq
  rcases R.tour i j hi hj ij with (u|⟨_,_,h,n⟩)|(u|⟨_,_,h,n⟩)
  · exact .inl u
  · exact (n (R.nc p i x j y hx hy ⟨R.hp, hi, sx⟩
      ⟨by rw [show S.F - p = q by omega]; exact R.hq, hj,
        by rw [show S.F - p = q by omega]; exact sy⟩ ij h)).elim
  · exact .inr u
  · exact (n (R.nc q j y i x hy hx ⟨R.hq, hj, sy⟩
      ⟨by rw [show S.F - q = p by omega]; exact R.hp, hi,
        by rw [show S.F - q = p by omega]; exact sx⟩ (fun e => ij e.symm) h)).elim

end
end P20.NS
