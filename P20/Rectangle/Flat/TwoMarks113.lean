module

public import P20.Rectangle.Flat.Local113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem surplusOne113 (mi : i∈g) :
    S.val113 g p i-4≤S.surplus113 g p := by
  have u := totLe (l:=g.erase i) (w:=fun _ => 0)
    (v:=fun j => max 0 (S.val113 g p j-4)) (fun _ _ => by omega)
  rw [totConst,Int.zero_mul] at u
  unfold surplus113
  rw [totPerm (List.perm_cons_erase mi),totCons]
  omega

theorem surplusTwo113 (nd : g.Nodup) (mi : i∈g) (mj : j∈g) (ne : i≠j) :
    S.val113 g p i + S.val113 g p j-8≤S.surplus113 g p := by
  have mj' := (List.Nodup.mem_erase_iff nd).mpr ⟨Ne.symm ne,mj⟩
  have u := totLe (l:=(g.erase i).erase j) (w:=fun _ => 0)
    (v:=fun j => max 0 (S.val113 g p j-4)) (fun _ _ => by omega)
  rw [totConst,Int.zero_mul] at u
  unfold surplus113
  rw [totPerm (List.perm_cons_erase mi),totCons,totPerm (List.perm_cons_erase mj'),totCons]
  omega

theorem needTwo113 (t : S.LargeAS l g) (nc : S.NoCross)
    (hz : S.Atom z) (e : S.Entry p i z) (n : S.inp g (p+i)=3)
    (mj : j∈g) (ne : i≠j) (wide : 3≤S.occ g (S.F-p+j)) :
    ∃ x y, S.exclusive113 p x ∧ S.exclusive113 p y ∧ x≠y := by
  obtain ⟨x,mx,_,a,b⟩ := S.mono113 t nc hz e n
  have x0 : S.exclusive113 p x := ⟨(t.atoms _).mp mx,a,b⟩
  apply Classical.byContradiction
  intro no
  have one := S.oneStamp113 t nc e.1 (z:=x)
    (fun y hy => Classical.byContradiction fun h => no ⟨y,x,hy,x0,h⟩)
  have mi := (t.atoms _).mpr e.2.1
  have u : 5≤S.val113 g p i := by
    have := S.pureBound113 t e.1 mi ⟨z,hz,e.2.2⟩
    unfold val113;omega
  have w : 6≤S.val113 g (S.F-p) j := by
    have := S.rowBound113 (p:=S.F-p) (i:=j) (g:=g)
    unfold val113;omega
  by_cases mid : p=S.F-p
  · rw [←mid] at w
    have := S.surplusTwo113 (p:=p) t.nd mi mj ne
    omega
  have := one.2 mid
  have := S.surplusOne113 (p:=p) mi
  have := S.surplusOne113 (p:=S.F-p) mj
  omega

end
end P20.NS
