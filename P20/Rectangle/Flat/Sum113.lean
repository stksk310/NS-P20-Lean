module

public import P20.Rectangle.Flat.Weight113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem totalBound113 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) :
    S.total113 g p + S.total113 g (S.F-p) ≤ 40 := by
  unfold total113
  rw [totSwap g g (S.weight113 (S.F-p)),←totAdd]
  have b : tot g (fun _ => 8)=40 := by rw [totConst,t.len];decide
  rw [←b]
  apply totLe
  intro i mi
  rw [←totAdd]
  have c := totLe (l:=g) (w:=fun j => S.weight113 p i j+S.weight113 (S.F-p) j i)
    (v:=fun j => 2-2*bit (j=i))
    (fun j mj => S.opp113 t nc hp ((t.atoms _).mp mi) ((t.atoms _).mp mj))
  rw [totSub,totMul,totConst,t.len,show tot g (fun j => bit (j=i))=1 from
    (pointIndicator t.nd i).trans (hit mi)] at c
  exact c

theorem globalBound113 (t : S.LargeAS l g) (nc : S.NoCross) :
    tot l (S.total113 g) ≤ 20*l.length := by
  have b := totLe (l:=l) (w:=fun p => S.total113 g p + S.total113 g (S.F-p))
    (v:=fun _ => 40) (fun p mp => S.totalBound113 t nc ((t.complete.2 _).mp mp))
  rw [totAdd,S.reflectedSum t.complete t.asym (S.total113 g),totConst] at b
  omega

theorem rowBound113 :
    2*S.occ g (p+i) ≤ tot g (S.weight113 p i) := by
  unfold occ num
  rw [←totMul]
  apply totLe
  intro j _
  unfold weight113
  have := bitBounds (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j))
  have := bitBounds (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p)
  omega

theorem pureBound113 (t : S.LargeAS l g) (hp : S.P p) (mi : i∈g)
    (pure : S.pureReturn p i) :
    2*S.inp g (p+i)-1 ≤ tot g (S.weight113 p i) := by
  have b := totLe (l:=g)
    (w:=fun j => 2*bit (S.Uses (p+i) j)+2*bit (S.P (p+i-j))
      -2*bit (j=i)-bit (j=p+i-(S.F-p)))
    (v:=S.weight113 p i) (by
      intro j _
      unfold weight113
      try dsimp only
      have := bitBounds (S.P (p+i-j))
      have := bitBounds (j=p+i-(S.F-p))
      by_cases a : i=j
      · subst j
        rw [hit (Eq.refl i)]
        have := bitBounds (S.pureReturn p i ∧ i≠i ∧ S.P (p+i-i))
        have := bitBounds (S.pureReturn p i ∧ i≠i ∧ S.P (p+i-i) ∧ p+i-i≠S.F-p)
        omega
      by_cases h : S.P (p+i-j)
      · by_cases e : p+i-j=S.F-p
        · rw [hit (show j=p+i-(S.F-p) by omega),hit h,hit (show S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) from ⟨pure,a,h⟩),miss (Ne.symm a)]
          have := bitBounds (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p)
          omega
        rw [hit h,hit (show S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) from ⟨pure,a,h⟩),hit (show S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p from ⟨pure,a,h,e⟩),miss (Ne.symm a)]
        omega
      rw [miss h,miss (Ne.symm a)]
      have := bitBounds (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j))
      have := bitBounds (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p)
      omega)
  have occ := (S.pureCriterion t.atoms t.nd hp mi).2.mp pure
  unfold NS.occ num at occ
  rw [totSub,totSub,totAdd,totMul,totMul,totMul,occ] at b
  have one := pointIndicator t.nd i
  have two := pointIndicator t.nd (p+i-(S.F-p))
  rw [hit mi] at one
  have := bitBounds (p+i-(S.F-p)∈g)
  simp only [inp,num] at *
  omega

end
end P20.NS
