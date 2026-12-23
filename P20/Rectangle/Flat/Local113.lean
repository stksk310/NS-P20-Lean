module

public import P20.Rectangle.Flat.Debt113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem exFlip113 : S.exclusive113 (S.F-p) z ↔ S.exclusive113 p z := by
  unfold exclusive113
  rw [show S.F-(S.F-p)=p by omega]
  simp only [or_comm]

theorem deficitOne113 (t : S.LargeAS l g) (hp : S.P p)
    (one : ∀ y, S.exclusive113 p y → y=z) :
    S.deficit113 g p=0 ∨
      (0<S.deficit113 g p ∧ S.deficit113 g p≤2 ∧ ∃ i, S.Entry p i z ∧
        (S.deficit113 g p=2 → ∀ q j, S.Entry q j z → q=p)) := by
  by_cases h : ∃ i∈g, 0<S.debt113 g p i
  · obtain ⟨i,mi,di⟩ := h
    obtain ⟨y,ey,e,le,solo⟩ := S.debtSource113 t hp mi di
    have := one _ ey
    subst y
    have eq : S.deficit113 g p=S.debt113 g p i := by
      unfold deficit113
      rw [totPerm (List.perm_cons_erase mi),totCons]
      have flat := totEq (l:=g.erase i) (w:=S.debt113 g p) (v:=fun _ => 0) (by
        intro j mj
        obtain ⟨ne,mg⟩ := (List.Nodup.mem_erase_iff t.nd).mp mj
        by_cases gt : 0<S.debt113 g p j
        · obtain ⟨w,ew,f,_⟩ := S.debtSource113 t hp mg gt
          have := one _ ew
          subst w
          have := S.sameColumn ey.1 e f
          omega
        simp only [debt113] at gt ⊢
        omega)
      rw [flat,totConst,Int.zero_mul,Int.add_zero]
    rw [eq]
    exact .inr ⟨di,le,i,e,solo⟩
  left
  unfold deficit113
  have flat := totEq (l:=g) (w:=S.debt113 g p) (v:=fun _ => 0) (by
    intro i mi
    have no : ¬ 0<S.debt113 g p i := fun x => h ⟨i,mi,x⟩
    simp only [debt113] at no ⊢
    omega)
  rw [flat,totConst,Int.zero_mul]

theorem oneStamp113 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p)
    (one : ∀ y, S.exclusive113 p y → y=z) :
    (S.surplus113 g p≤2 ∧ S.surplus113 g (S.F-p)≤2) ∧
    (p≠S.F-p → S.surplus113 g p + S.surplus113 g (S.F-p)≤2) := by
  have a := S.deficitOne113 t hp one
  have b := S.deficitOne113 t (S.reflect t.asym hp)
    (fun y hy => one y (S.exFlip113.mp hy))
  have h := S.deficitBalance113 t nc hp
  by_cases eq : p=S.F-p
  · have u := congrArg (S.surplus113 g) eq
    omega
  have bound : S.deficit113 g p + S.deficit113 g (S.F-p)≤2 := by
    rcases a with a|⟨x,y,i,e,s⟩
    · omega
    rcases b with b|⟨w,r,j,f,d⟩
    · omega
    have a0 : S.deficit113 g p≠2 := fun k => eq (s k _ _ f).symm
    have b0 : S.deficit113 g (S.F-p)≠2 := fun k => eq (d k _ _ e)
    omega
  have pos (r) : 0≤S.surplus113 g r := by
    have u := totLe (l:=g) (w:=fun _ => 0)
      (v:=fun i => max 0 (S.val113 g r i-4)) (fun _ _ => by omega)
    rw [totConst,Int.zero_mul] at u
    exact u
  have := pos p
  have := pos (S.F-p)
  omega

end
end P20.NS
