module

public import P20.Rectangle.Flat.Close113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

def weight113 (p i j : Int) :=
  2*bit (S.Uses (p+i) j) +
  bit (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j)) +
  bit (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p)

def total113 (g : List Int) (p : Int) :=
  tot g (fun i => tot g (S.weight113 p i))

theorem opp113 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p)
    (hi : S.Atom i) (hj : S.Atom j) :
    S.weight113 p i j + S.weight113 (S.F-p) j i ≤ 2 - 2*bit (j=i) := by
  have hq := S.reflect t.asym hp
  have pm := S.pointMass t.asym p i j
  have no : S.P (p+i-j) ↔ S.P (S.F-p+j-i) := by
    constructor
    · intro h
      rw [show S.F-p+j-i=S.F-(p+i-j) by omega]
      exact S.reflect t.asym h
    intro h
    rw [show p+i-j=S.F-(S.F-p+j-i) by omega]
    exact S.reflect t.asym h
  unfold weight113
  by_cases d : j=i
  · subst j
    have diag (r) (hr : S.P r) : ¬ S.Uses (r+i) i := by
      unfold Uses;simpa using hr.1.1
    simp [bit,diag p hp,diag _ hq]
  have d' := Ne.symm d
  rw [miss d]
  by_cases h : S.P (p+i-j)
  · rw [hit h] at pm
    have c : S.pureReturn p i → S.pureReturn (S.F-p) j → p+i-j=S.F-p := by
      rintro ⟨x,hx,u⟩ ⟨y,hy,w⟩
      exact nc _ _ x _ y hx hy ⟨hp,hi,u⟩ ⟨hq,hj,w⟩ d' h
    have := bitBounds (S.Uses (p+i) j)
    have := bitBounds (S.Uses (S.F-p+j) i)
    have he : S.F-p+j-i≠S.F-(S.F-p) ↔ p+i-j≠S.F-p := by omega
    simp only [h,no.mp h,d,d',he,true_and,and_true]
    by_cases a : S.pureReturn p i <;> by_cases b : S.pureReturn (S.F-p) j <;>
      by_cases e : p+i-j=S.F-p <;> simp [a,b,e,d,d',hit trivial,miss (show ¬False from id)] at c ⊢ <;> omega
  rw [miss h] at pm
  simp only [h,mt no.mpr h,false_and,and_false,miss (show ¬False from id)]
  omega

end
end P20.NS
