module

public import P20.Rectangle.Flat.Strict113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

def Triple113 (g : List Int) (z : Int) :=
  S.Atom z ∧ ∃ p i, S.Entry p i z ∧ S.inp g (p+i)=3

theorem only113 (t : S.LargeAS l g) (nc : S.NoCross)
    (a : S.Triple113 g i) (b : S.Triple113 g j) : i=j := by
  obtain ⟨hi,p,r,u,n⟩ := a
  obtain ⟨hj,q,s,w,m⟩ := b
  have h := S.billStrict113 t nc hi u n
  have mi := (t.atoms _).mpr hi
  have mj := (t.atoms _).mpr hj
  by_cases e : i=j
  · exact e
  have mj' := (List.Nodup.mem_erase_iff t.nd).mpr ⟨Ne.symm e,mj⟩
  rw [totPerm (List.perm_cons_erase mi),totCons,
    totPerm (List.perm_cons_erase mj'),totCons,S.billColumn113 t hi u,
    S.billColumn113 t hj w] at h
  have rest := totLe (l:=(g.erase i).erase j) (w:=S.account113 l g) (v:=fun _ => 2)
    (fun z mz => S.accountCap113 t ((t.atoms _).mp
      (List.mem_of_mem_erase (List.mem_of_mem_erase mz))))
  rw [totConst] at rest
  have n1 := (List.perm_cons_erase mi).length_eq
  have n2 := (List.perm_cons_erase mj').length_eq
  rw [List.length_cons,t.len] at n1
  rw [List.length_cons] at n2
  have := (S.costCap113 g (p+r)).2.1 (by omega)
  have := (S.costCap113 g (q+s)).2.1 (by omega)
  omega

theorem twoIff113 (t : S.LargeAS l g) (nc : S.NoCross) :
    S.TwoInputs g ↔ ¬ ∃ z, S.Triple113 g z := by
  constructor
  · rintro two ⟨z,hz,p,i,u,n⟩
    have := two z hz p i u
    omega
  intro h z hz p i u
  have := S.threeInputs113 t nc hz u
  by_cases le : S.inp g (p+i)≤2
  · exact le
  exact (h ⟨z,hz,p,i,u,by omega⟩).elim

end
end P20.NS
