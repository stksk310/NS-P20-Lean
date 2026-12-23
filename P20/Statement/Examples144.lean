module

public import P20.Statement.Textbook144

@[expose] public section

/-!
# Two concrete semigroups: the hypotheses of `P20.Goal` are satisfiable and both bounds are sharp

* `A = ⟨15,19,20,24,32⟩`: almost symmetric, PF = {25,28,33,36,61}, type 5.
* `B = ⟨12,14,15,17,25⟩`: nearly Gorenstein, not almost symmetric, PF = {13,22,33,35}, type 4.
-/
namespace Textbook.Examples
open P20

/-- Membership test: `x` is beyond `F`, or in the list of small elements. -/
def test (F : Int) (small : List Int) (x : Int) : Bool := decide (F < x) || small.contains x

/-- Integers `0, …, n-1`. -/
def upto (n : Nat) : List Int := (List.range n).map (fun k : Nat => (k : Int))

theorem mem_upto {n : Nat} {x : Int} : x ∈ upto n ↔ 0 ≤ x ∧ x < n := by
  simp only [upto,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨a,h,rfl⟩; omega
  · rintro ⟨a,b⟩; exact ⟨x.toNat,by omega,by omega⟩

theorem test_iff {F : Int} {l : List Int} {x : Int} : test F l x = true ↔ F < x ∨ x ∈ l := by
  simp [test]

/-- The semigroup with Frobenius number `F` and given small elements. -/
def mk (F : Int) (l : List Int) (hF : 0 < F) (h0 : (0 : Int) ∈ l) (gap : F ∉ l)
    (pos : ∀ x ∈ l, 0 ≤ x) (add : ∀ x ∈ l, ∀ y ∈ l, test F l (x+y) = true) : NS where
  mem x := F < x ∨ x ∈ l
  zero := .inr h0
  pos := by rintro a (h|h); omega; exact pos a h
  add := by
    rintro a b (h|h) (k|k)
    · left; omega
    · have := pos b k; left; omega
    · have := pos a h; left; omega
    · exact test_iff.mp (add a h b k)
  F := F
  positive := hF
  gap := by rintro (h|h); omega; exact gap h
  tail h := .inl h

section
variable {F : Int} {l : List Int} {hF h0 gap pos add}
local notation "S" => mk F l hF h0 gap pos add

/-- A finite check that `G` is the list of atoms (`w` bounds the search). -/
theorem atoms (G : List Int) (w : Nat)
    (large : ∀ x, (w : Int) ≤ x → ∃ g ∈ G, F < x - g)
    (inS : ∀ g ∈ G, 0 < g ∧ g < w ∧ test F l g = true)
    (indec : ∀ g ∈ G, ∀ b ∈ upto w, test F l b = true → test F l (g-b) = true → b = 0 ∨ g-b = 0)
    (dec : ∀ x ∈ upto w, 0 < x → test F l x = true → x ∉ G →
      ∃ g ∈ G, g ≠ x ∧ test F l (x-g) = true) (a : Int) : a ∈ G ↔ NS.Atom S a := by
  constructor
  · intro h
    obtain ⟨p,b,t⟩ := inS a h
    refine ⟨test_iff.mp t,p,?_⟩
    intro b c hb hc e
    have pb := NS.pos S hb
    have pc := NS.pos S hc
    have := indec a h b (mem_upto.mpr ⟨pb,by omega⟩) (test_iff.mpr hb)
      (test_iff.mpr (by rwa [show a-b=c by omega]))
    omega
  · rintro ⟨m,p,h⟩
    apply Classical.byContradiction
    intro n
    have : ∃ g ∈ G, g ≠ a ∧ test F l (a-g) = true := by
      by_cases q : a < w
      · exact dec a (mem_upto.mpr ⟨by omega,q⟩) p (test_iff.mpr m) n
      · obtain ⟨g,hg,r⟩ := large a (by omega)
        exact ⟨g,hg,by have := inS g hg; omega,test_iff.mpr (.inl r)⟩
    obtain ⟨g,hg,d,t⟩ := this
    have := h g (a-g) (test_iff.mp (inS g hg).2.2) (test_iff.mp t) (by omega)
    have := inS g hg
    omega

/-- A finite check that `P` is the list of pseudo-Frobenius numbers. -/
theorem pfs {G : List Int} (hG : ∀ a, a ∈ G ↔ NS.Atom S a) (P : List Int) (n : Nat)
    (hn : F < n)
    (yes : ∀ p ∈ P, test F l p = false ∧ ∀ g ∈ G, test F l (p+g) = true)
    (no : ∀ p ∈ upto n, p ∉ P → test F l p = true ∨ ∃ g ∈ G, test F l (p+g) = false)
    (p : Int) : p ∈ P ↔ NS.PF S p := by
  rw [NS.pfAtoms]
  constructor
  · intro h
    obtain ⟨a,b⟩ := yes p h
    exact ⟨fun m => by rw [test_iff.mpr m] at a; exact Bool.noConfusion a,
      fun g hg => test_iff.mp (b g ((hG g).mpr hg))⟩
  · intro h
    apply Classical.byContradiction
    intro q
    have hp := (NS.pfAtoms S p).mpr h
    have p0 := NS.pfPositive S hp
    have p1 : p ≤ F := NS.upper S hp
    rcases no p (mem_upto.mpr ⟨by omega,by omega⟩) q with a|⟨g,hg,a⟩
    · exact h.1 (test_iff.mp a)
    · have := test_iff.mpr (h.2 g ((hG g).mp hg))
      rw [a] at this; exact Bool.noConfusion this
end

/-- `⟨15,19,20,24,32⟩` -/
def A : NS := mk 61 [0,15,19,20,24,30,32,34,35,38,39,40,43,44,45,47,48,49,50,51,52,53,54,55,56,57,58,59,60]
  (by decide) (by decide) (by decide) (by decide) (by decide)

def gA : List Int := [15,19,20,24,32]
def pA : List Int := [25,28,33,36,61]

theorem A_atoms : ∀ a, a ∈ gA ↔ A.Atom a :=
  atoms gA 77 (fun x h => ⟨15,by decide,by omega⟩) (by decide) (by decide) (by decide)

theorem A_pf : ∀ p, p ∈ pA ↔ A.PF p := pfs A_atoms pA 62 (by decide) (by decide) (by decide)

theorem A_five : A.Five := ⟨gA,by decide,rfl,A_atoms⟩

theorem A_as : A.AS := by
  intro p h k
  apply (A_pf p).mp
  have key : ∀ p ∈ upto 62, test 61 _ p = true ∨ test 61 _ (61-p) = true ∨ p ∈ pA :=
    (by decide : ∀ p ∈ upto 62, test 61 [0,15,19,20,24,30,32,34,35,38,39,40,43,44,45,47,48,49,50,51,52,53,54,55,56,57,58,59,60] p = true ∨ test 61 [0,15,19,20,24,30,32,34,35,38,39,40,43,44,45,47,48,49,50,51,52,53,54,55,56,57,58,59,60] (61-p) = true ∨ p ∈ pA)
  have lo : 0 ≤ p := Int.le_of_not_gt fun l => k (A.tail (by show (61:Int) < 61-p; omega))
  have hi : p ≤ 61 := Int.le_of_not_gt fun l => h (A.tail l)
  rcases key p (mem_upto.mpr ⟨lo,by omega⟩) with q|q|q
  · exact (h (test_iff.mp q)).elim
  · exact (k (test_iff.mp q)).elim
  · exact q

theorem A_ng : A.NG := A.asNG A_as

/-- The bound 5 cannot be lowered. -/
theorem A_not4 : ¬ A.Bound 4 := fun b =>
  absurd (b pA (by decide) fun p h => (A_pf p).mp h) (by decide)

/-- `⟨12,14,15,17,25⟩` -/
def B : NS := mk 35 [0,12,14,15,17,24,25,26,27,28,29,30,31,32,34]
  (by decide) (by decide) (by decide) (by decide) (by decide)

def gB : List Int := [12,14,15,17,25]
def pB : List Int := [13,22,33,35]

theorem B_atoms : ∀ a, a ∈ gB ↔ B.Atom a :=
  atoms gB 48 (fun x h => ⟨12,by decide,by omega⟩) (by decide) (by decide) (by decide)

theorem B_pf : ∀ p, p ∈ pB ↔ B.PF p := pfs B_atoms pB 36 (by decide) (by decide) (by decide)

theorem B_five : B.Five := ⟨gB,by decide,rfl,B_atoms⟩

theorem B_ng : B.NG := by
  have key : ∀ h ∈ gB, ∃ q ∈ pB, ∀ p ∈ pB,
      test 35 [0,12,14,15,17,24,25,26,27,28,29,30,31,32,34] (h+q-p) = true := by decide
  intro h hh
  obtain ⟨q,hq,v⟩ := key h ((B_atoms h).mpr hh)
  exact ⟨q,(B_pf q).mp hq,fun p hp => test_iff.mp (v p ((B_pf p).mpr hp))⟩

/-- 2 and 35-2=33 are both gaps, but 2 is not pseudo-Frobenius. -/
theorem B_not_as : ¬ B.AS := by
  intro h
  have := h 2 (fun m => absurd (test_iff.mpr m) (by decide))
    (fun m => absurd (test_iff.mpr m) (by decide))
  exact absurd ((B_pf 2).mpr this) (by decide)

/-- The bound 4 of the second clause cannot be lowered. -/
theorem B_not3 : ¬ B.Bound 3 := fun b =>
  absurd (b pB (by decide) fun p h => (B_pf p).mp h) (by decide)

/-- Both clauses of Problem 20 have instances with equality. -/
theorem sharp : (∃ S : NS, S.Five ∧ S.NG ∧ S.AS ∧ ¬ S.Bound 4) ∧
    (∃ S : NS, S.Five ∧ S.NG ∧ ¬ S.AS ∧ ¬ S.Bound 3) :=
  ⟨⟨A,A_five,A_ng,A_as,A_not4⟩,⟨B,B_five,B_ng,B_not_as,B_not3⟩⟩

end Textbook.Examples
#print axioms Textbook.Examples.sharp
