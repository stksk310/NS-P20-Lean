module

public import P20.NonAS.Aligned.Pure116N

@[expose] public section

namespace P20.NS
variable (S : NS) {c k g η θ n m s : Int}

/-! Aligned case with common label `η = g`: then `n = k`, `m = c`, and
`S` minus the short chain `0,c,…,(L-1)c` is closed under subtracting `k-c`. -/

theorem labelG (t : S.AlignedNG c k g η θ n m) (h : η=g) :
    n=k ∧ m=c ∧ θ=S.F := by
  have := t.label.2
  rcases t.order with ⟨_,_,a,_⟩|⟨a,b,_,d⟩
  · omega
  · exact ⟨a,b,d⟩

/-- Descent: an element of `S` off the chain stays in `S` after subtracting `k-c`. -/
theorem gDescent (t : S.AlignedNG c k g η θ n m) (h : η=g) (hs : S.mem s)
    (no : ¬ S.mem (s-(k-c))) : ∃ j : Nat, s = mult c j ∧ S.Single s c := by
  obtain ⟨a,b,_⟩ := S.labelG t h
  obtain ⟨j,e,x,_⟩ := S.generalShift t hs (by rw [show s+m-n=s-(k-c) by omega]; exact no)
  exact ⟨j,b ▸ e,b ▸ x⟩

/-- Staircase normal form: every element of `S` is `j·c + i·(k-c)` with the whole
segment `j·c, j·c+(k-c), …, j·c+i·(k-c)` inside `S`. -/
theorem gStaircase (t : S.AlignedNG c k g η θ n m) (h : η=g) :
    ∀ s, S.mem s → ∃ j i : Nat, s = mult c j + i*(k-c) ∧
      ∀ i' : Nat, i' ≤ i → S.mem (mult c j + i'*(k-c)) := by
  have lt := t.lt
  suffices H : ∀ N : Nat, ∀ s, s.toNat ≤ N → S.mem s → ∃ j i : Nat, s = mult c j + i*(k-c) ∧
      ∀ i' : Nat, i' ≤ i → S.mem (mult c j + i'*(k-c)) from
    fun s hs => H s.toNat s (Nat.le_refl _) hs
  intro N
  induction N with
  | zero =>
    intro s l hs
    have := S.pos hs
    refine ⟨0,0,by simp; omega,fun i' a => ?_⟩
    rw [show i'=0 by omega]; simp; exact S.zero
  | succ N ih =>
    intro s l hs
    by_cases d : S.mem (s-(k-c))
    · have p := S.pos d
      obtain ⟨j,i,e,all⟩ := ih (s-(k-c)) (by omega) d
      refine ⟨j,i+1,by rw [Int.natCast_add]; push_cast; rw [Int.add_mul]; omega,fun i' a => ?_⟩
      by_cases q : i' ≤ i
      · exact all i' q
      · rw [show i'=i+1 by omega]; push_cast; rw [Int.add_mul]
        exact S.via hs (by rw [Int.one_mul]; omega)
    · obtain ⟨j,e,_⟩ := S.gDescent t h hs d
      refine ⟨j,0,by simp; exact e,fun i' a => ?_⟩
      rw [show i'=0 by omega]; simp; rw [← e]; exact hs

/-- A nonzero element using neither core descends by `k-c` and still avoids `c`. -/
theorem gPure (t : S.AlignedNG c k g η θ n m) (h : η=g) (hs : S.mem s) (s0 : s≠0)
    (nc : ¬ S.Uses s c) (nk : ¬ S.Uses s k) :
    S.mem (s-(k-c)) ∧ ¬ S.Uses (s-(k-c)) c := by
  refine ⟨?_,fun u => nk (by unfold Uses at *; rw [show s-k=s-(k-c)-c by omega]; exact u)⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨j,e,_⟩ := S.gDescent t h hs no
  cases j with
  | zero => rw [zeroMult] at e; exact s0 e
  | succ j =>
    apply nc
    unfold Uses
    rw [e,nextMult,show mult c j+c-c=mult c j by omega]
    exact S.mult_mem t.left.1 j

/-- Axis transfer: an axis of the extra `p+k` is also an axis of `p+c`. -/
theorem gAxis (t : S.AlignedNG c k g η θ n m) (h : η=g) {p r : Int}
    (hp : S.ExternalNG g p) (hr : S.Atom r) (u : S.Uses (p+k) r) (ne : p+k≠r) :
    S.Uses (p+c) r := by
  obtain ⟨a,b,_⟩ := S.labelG t h
  obtain ⟨x,y⟩ := S.extraNoCore t hp
  rw [a] at x; rw [b,a] at y
  have nc : ¬ S.Uses (p+k-r) c := fun v => y (S.usesMore v (by
    rw [show p+k-(p+k-r)=r by omega]; exact hr.1))
  have nk : ¬ S.Uses (p+k-r) k := fun v => x (S.usesMore v (by
    rw [show p+k-(p+k-r)=r by omega]; exact hr.1))
  have d := (S.gPure t h u (by omega) nc nk).1
  unfold Uses
  rw [show p+c-r=p+k-r-(k-c) by omega]
  exact d

/-- The Kunz step after the chain: `K = L·c - (k-c)`. -/
theorem gTop (t : S.AlignedNG c k g η θ n m) (h : η=g) :
    ∃ L : Nat, 2≤L ∧ S.F+c = mult c L - (k-c) := by
  obtain ⟨a,b,d⟩ := S.labelG t h
  obtain ⟨L,l,e,_⟩ := S.chainData t
  exact ⟨L,l,by rw [← b]; omega⟩

/-- Every element of `S` is congruent to some `j·c` with `j<L` modulo `k-c`
(the staircase never leaves the chain's residue classes). -/
theorem gResidue (t : S.AlignedNG c k g η θ n m) (h : η=g) (hs : S.mem s) :
    ∃ j i : Nat, s = (j : Int)*c + (i : Int)*(k-c) := by
  obtain ⟨j,i,e,_⟩ := S.gStaircase t h s hs
  exact ⟨j,i,by rw [e,multValue]⟩

/-- With common label `g` the two cores are coprime. -/
theorem gCoprime (t : S.AlignedNG c k g η θ n m) (h : η=g) : Int.gcd c (k-c) = 1 := by
  obtain ⟨j1,i1,e1⟩ := S.gResidue t h (S.tail (show S.F < S.F+1 by omega))
  obtain ⟨j2,i2,e2⟩ := S.gResidue t h (S.tail (show S.F < S.F+2 by omega))
  have dc : (Int.gcd c (k-c) : Int) ∣ c := (Int.gcd_dvd_left _ _)
  have dk : (Int.gcd c (k-c) : Int) ∣ (k-c) := (Int.gcd_dvd_right _ _)
  have d1 : (Int.gcd c (k-c) : Int) ∣ S.F+1 := by
    rw [e1]; exact Int.dvd_add (Int.dvd_trans dc (Int.dvd_mul_left _ _)) (Int.dvd_trans dk (Int.dvd_mul_left _ _))
  have d2 : (Int.gcd c (k-c) : Int) ∣ S.F+2 := by
    rw [e2]; exact Int.dvd_add (Int.dvd_trans dc (Int.dvd_mul_left _ _)) (Int.dvd_trans dk (Int.dvd_mul_left _ _))
  have d : (Int.gcd c (k-c) : Int) ∣ 1 := by
    have := Int.dvd_sub d2 d1
    rwa [show S.F+2-(S.F+1)=1 by omega] at this
  have := Int.eq_one_of_dvd_one (by omega) d
  omega
end P20.NS
