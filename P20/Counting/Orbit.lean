module

public import P20.Counting.Columns

@[expose] public section

namespace P20.NS
noncomputable section
variable (S : NS) {g : List Int} {p h : Int}
def rowScore (g : List Int) (p : Int) := tot g (fun h => S.score g (p+h))
def Missing (p : Int) := ∀ z, S.Atom z → ∀ h, ¬ S.Entry p h z

theorem orbitScore (a : S.AS) (n : g.length=5) (p : Int) :
    S.rowScore g p+S.rowScore g (S.F-p)=0 := by
  have x := S.pointSum a g p
  have y := S.pointSum a g (S.F-p)
  rw [show S.F-(S.F-p)=p by omega] at y
  unfold rowScore score
  simp only [totSub,totMul,totConst,n] at *
  omega

theorem mixedSize (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup) (hp : S.P p)
    (no : S.Missing p) (hh : h∈g) : 2≤S.occ g (p+h) ∧ 1≤S.inp g (p+h) := by
  have ha := (atoms h).mp hh
  constructor
  · apply Int.le_of_not_gt
    intro low
    have small : S.occ g (p+h)≤1 := by omega
    obtain ⟨z,hz,w⟩ := S.anyUse (hp.1.2 _ ha.1 ha.2.1)
      (by have u := S.pfPositive hp.1; have v := ha.2.1; omega)
    apply no z hz h
    refine ⟨hp,ha,?_⟩
    intro b hb t
    exact numUnique nd small ((atoms _).mpr hb) ((atoms _).mpr hz) t w
  · have e := numMono (l:=g) (q:=fun z => z=h) (r:=fun z => S.P (p+h-z))
      (by intro z _ hz; rw [hz,Int.add_sub_cancel]; exact hp)
    rw [pointIndicator nd,hit hh] at e
    exact e

theorem totalNonpos {w : Int → Int} (le : ∀ z∈g, w z≤0) : tot g w≤0 := by
  have t := totLe (v:=fun _ => 0) le
  rwa [totConst,Int.zero_mul] at t

theorem missingExact (a : S.AS) (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup)
    (n : g.length=5) (hp : S.P p) (u : S.Missing p) (v : S.Missing (S.F-p))
    (hh : h∈g) : S.occ g (p+h)=2 ∧ S.inp g (p+h)=1 := by
  have le : ∀ q, S.P q → S.Missing q → ∀ z∈g, S.score g (q+z)≤0 := by
    intro q hq m z hz
    have := S.mixedSize atoms nd hq m hz
    unfold score; omega
  have q := totalNonpos (le _ (S.reflect a hp) v)
  have l := totalNonpos (g:=g.erase h) (w:=fun z => S.score g (p+z))
    (fun z hz => le _ hp u z (List.mem_of_mem_erase hz))
  have e := S.orbitScore a n p
  unfold rowScore at e
  rw [totPerm (List.perm_cons_erase hh),totCons] at e
  have r : 0≤S.score g (p+h) := by omega
  unfold score at r
  have t := S.mixedSize atoms nd hp u hh
  omega

end
end P20.NS
