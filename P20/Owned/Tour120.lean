module

public import P20.Owned.Identity117

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p i j : Int}

theorem fillDiag120 (hp : S.P p) (i : Int) : ¬ S.Fill p i i := by
  rintro (u|⟨_,n,_⟩)
  · exact hp.1.1 (by unfold Uses at u; simpa using u)
  · exact n rfl

/-- Row sum of the two reflected fill relations; one more missing pair lowers it. -/
theorem rowPair120 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) (mi : i∈g)
    (j0 : Int) (mj0 : j0∈g) (ne : j0≠i)
    (miss0 : ¬ S.Fill p i j0 ∧ ¬ S.Fill (S.F-p) j0 i) :
    tot g (fun j => bit (S.Fill p i j) + bit (S.Fill (S.F-p) j i)) ≤ 3 := by
  have hq := S.reflect t.asym hp
  have c := totLe (l:=g) (w:=fun j => bit (S.Fill p i j)+bit (S.Fill (S.F-p) j i))
      (v:=fun j => 1-bit (j=i)-bit (j=j0)) (by
    intro j mj
    try dsimp only
    by_cases d : j=i
    · subst j
      rw [miss (S.fillDiag120 hp i),miss (S.fillDiag120 hq i),hit (Eq.refl i),miss ne.symm]
      decide
    by_cases d0 : j=j0
    · subst j
      rw [miss miss0.1,miss miss0.2,miss d,hit (Eq.refl j0)]
      decide
    rw [miss d,miss d0]
    by_cases u : S.Fill p i j
    · rw [hit u,miss (S.fillOpp t.asym nc hp ((t.atoms _).mp mi) ((t.atoms _).mp mj) u)]
      decide
    rw [miss u]
    have := bitBounds (S.Fill (S.F-p) j i)
    omega)
  rw [totSub,totSub,totConst,t.len,
    show tot g (fun j => bit (j=i))=1 from (pointIndicator t.nd i).trans (hit mi),
    show tot g (fun j => bit (j=j0))=1 from (pointIndicator t.nd j0).trans (hit mj0)] at c
  simpa using c

theorem rowPairLe120 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) (mi : i∈g) :
    tot g (fun j => bit (S.Fill p i j) + bit (S.Fill (S.F-p) j i)) ≤ 4 := by
  have hq := S.reflect t.asym hp
  have c := totLe (l:=g) (w:=fun j => bit (S.Fill p i j)+bit (S.Fill (S.F-p) j i))
      (v:=fun j => 1-bit (j=i)) (by
    intro j mj
    try dsimp only
    by_cases d : j=i
    · subst j
      rw [miss (S.fillDiag120 hp i),miss (S.fillDiag120 hq i),hit (Eq.refl i)]
      decide
    rw [miss d]
    by_cases u : S.Fill p i j
    · rw [hit u,miss (S.fillOpp t.asym nc hp ((t.atoms _).mp mi) ((t.atoms _).mp mj) u)]
      decide
    rw [miss u]
    have := bitBounds (S.Fill (S.F-p) j i)
    omega)
  rw [totSub,totConst,t.len,
    show tot g (fun j => bit (j=i))=1 from (pointIndicator t.nd i).trans (hit mi)] at c
  simpa using c

/-- In a packed pair every ordered pair of distinct atoms is filled from exactly one side. -/
theorem tour120 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p)
    (a : S.Packed g p) (b : S.Packed g (S.F-p)) (mi : i∈g) (mj : j∈g) (ne : j≠i) :
    S.Fill p i j ∨ S.Fill (S.F-p) j i := by
  apply Classical.byContradiction
  intro h
  have m0 : ¬ S.Fill p i j ∧ ¬ S.Fill (S.F-p) j i := ⟨fun u => h (.inl u),fun u => h (.inr u)⟩
  have r3 := S.rowPair120 t nc hp mi j mj ne m0
  have mp : S.massF g p = 10 := by
    unfold massF
    rw [totEq (v:=fun _ => 2) a,totConst,t.len]; decide
  have mq : S.massF g (S.F-p) = 10 := by
    unfold massF
    rw [totEq (v:=fun _ => 2) b,totConst,t.len]; decide
  have sum : S.massF g p + S.massF g (S.F-p) =
      tot g (fun i' => tot g (fun j' => bit (S.Fill p i' j') + bit (S.Fill (S.F-p) j' i'))) := by
    unfold massF num
    rw [totSwap g g (fun j' i' => bit (S.Fill (S.F-p) j' i')),← totAdd]
    apply totEq
    intro i' _
    rw [totAdd]
  have rest := totLe (l:=g.erase i) (w:=fun i' => tot g (fun j' => bit (S.Fill p i' j') +
      bit (S.Fill (S.F-p) j' i'))) (v:=fun _ => 4)
      (fun i' m => S.rowPairLe120 t nc hp (List.mem_of_mem_erase m))
  have len := (List.perm_cons_erase mi).length_eq
  rw [List.length_cons,t.len] at len
  rw [totConst] at rest
  rw [totPerm (List.perm_cons_erase mi) (fun i' => tot g (fun j' => bit (S.Fill p i' j') +
      bit (S.Fill (S.F-p) j' i'))),totCons] at sum
  omega

end
end P20.NS
