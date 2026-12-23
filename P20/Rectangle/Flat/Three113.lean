module

public import P20.Rectangle.Flat.Bill113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem costCap113 (g : List Int) (v : Int) :
    S.cost113 g v * S.inp g v ≤2 ∧
    (3≤S.inp g v → S.cost113 g v * S.inp g v ≤ -3) ∧
    (4≤S.inp g v → S.cost113 g v * S.inp g v ≤ -12) := by
  have b := numBounds g (fun i => S.P (v-i))
  change 0≤S.inp g v ∧ S.inp g v≤g.length at b
  unfold cost113
  by_cases le : 4≤S.inp g v
  · have u := Int.mul_le_mul_of_nonneg_right
      (show min 2 (5-2*S.inp g v) ≤ -3 by omega) b.1
    omega
  have e : S.inp g v=0 ∨ S.inp g v=1 ∨ S.inp g v=2 ∨ S.inp g v=3 := by omega
  rcases e with h|h|h|h <;> rw [h] <;> decide

theorem accountCap113 (t : S.LargeAS l g) (hz : S.Atom z) :
    S.account113 l g z ≤ 2 := by
  by_cases e : S.FullAt z
  · obtain ⟨p,i,w⟩ := e
    rw [S.billColumn113 t hz w]
    exact (S.costCap113 _ _).1
  apply Int.le_trans _ (by decide : (0:Int)≤2)
  unfold account113 volume
  apply totalNonpos
  intro p mp
  apply totalNonpos
  intro i mi
  have n : ¬ S.Single (p+i) z :=
    fun h => e ⟨p,i,(t.complete.2 _).mp mp,(t.atoms _).mp mi,h⟩
  simp only [bill113,miss n,Int.mul_zero,Int.le_refl]

theorem threeInputs113 (t : S.LargeAS l g) (nc : S.NoCross)
    (hz : S.Atom z) (e : S.Entry p i z) : S.inp g (p+i)≤3 := by
  apply Int.le_of_not_gt
  intro gt
  have debt := (S.costCap113 g (p+i)).2.2 (by omega)
  have mz := (t.atoms _).mpr hz
  have h := S.allBills113 t nc
  rw [totPerm (List.perm_cons_erase mz),totCons,S.billColumn113 t hz e] at h
  have rest := totLe (l:=g.erase z) (w:=S.account113 l g) (v:=fun _ => 2)
    (fun a ma => S.accountCap113 t ((t.atoms _).mp (List.mem_of_mem_erase ma)))
  rw [totConst] at rest
  have := (List.perm_cons_erase mz).length_eq
  rw [List.length_cons,t.len] at this
  omega

end
end P20.NS
