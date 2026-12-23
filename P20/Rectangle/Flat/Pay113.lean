module

public import P20.Rectangle.Flat.Mirror113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

def paid113 (g : List Int) (p z : Int) :=
  tot g (fun i => S.debt113 g p i * bit (S.Entry p i z))

theorem payRow113 (t : S.LargeAS l g) (hp : S.P p) :
    S.deficit113 g p ≤ tot g (S.paid113 g p) := by
  unfold paid113 deficit113
  rw [totSwap g g (fun z i => S.debt113 g p i * bit (S.Entry p i z))]
  apply totLe
  intro i mi
  rw [totMul]
  by_cases h : 0<S.debt113 g p i
  · obtain ⟨z,hz,e,_⟩ := S.debtSource113 t hp mi h
    have pos := (numPos (w:=S.Entry p i) t.nd).mpr ⟨z,(t.atoms _).mpr hz.1,e⟩
    unfold num at pos
    have := Int.mul_le_mul_of_nonneg_left (show 1≤tot g (fun z => bit (S.Entry p i z)) from pos)
      (Int.le_of_lt h)
    simpa using this
  have z : S.debt113 g p i=0 := by unfold debt113 at *;omega
  simp [z]

theorem paidOne113 (t : S.LargeAS l g) (hp : S.P p) (hz : S.Atom z) :
    S.paid113 g p z=0 ∨ (0<S.paid113 g p z ∧ S.paid113 g p z≤2 ∧
      S.exclusive113 p z ∧ ∃ i, S.Entry p i z ∧
      (S.paid113 g p z=2 → ∀ q j, S.Entry q j z → q=p)) := by
  by_cases h : ∃ i∈g, S.Entry p i z
  · obtain ⟨i,mi,e⟩ := h
    have eq : S.paid113 g p z = S.debt113 g p i := by
      unfold paid113
      rw [totPerm (List.perm_cons_erase mi),totCons,hit e,Int.mul_one]
      have a := totEq (l:=g.erase i) (w:=fun j => S.debt113 g p j*bit (S.Entry p j z))
        (v:=fun _ => 0) (by
          intro j mj
          have ne := ((List.Nodup.mem_erase_iff t.nd).mp mj).1
          have no : ¬ S.Entry p j z := fun w => by have := S.sameColumn hz e w;omega
          simp only [miss no,Int.mul_zero])
      rw [a,totConst,Int.zero_mul,Int.add_zero]
    rw [eq]
    by_cases pos : 0<S.debt113 g p i
    · obtain ⟨y,ex,o,le,s⟩ := S.debtSource113 t hp mi pos
      have := o.2.2 z hz (S.atSingle hp.1 e.2.1 e.2.2)
      subst y
      exact .inr ⟨pos,le,ex,i,e,s⟩
    left;unfold debt113 at *;omega
  left
  unfold paid113
  rw [totEq (v:=fun _ => 0) (by
    intro i mi
    have no : ¬S.Entry p i z := fun w => h ⟨i,mi,w⟩
    rw [miss no,Int.mul_zero]),totConst,Int.zero_mul]

end
end P20.NS
