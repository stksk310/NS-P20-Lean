module

public import P20.MissingColour.RigidWheel

@[expose] public section

namespace P20.NS
variable (S : NS) {p h v y z : Int} {x : Ix5 → Int} {i : Ix5}
  {A B : Ix5 → Nat} {a : Nat}

theorem hitBlock (hy : S.Atom y) (hz : S.Atom z) (ne : z≠y)
    (single : S.Single (mult y a) y) (next : S.Uses (mult y (a+1)) z)
    (e : S.Entry v h y) : v+h=mult y a := by
  obtain ⟨hp,hh,n,_,eq⟩ := (S.entryIff hy).mp e
  have up := S.untilCrit hy next (fun t => ne (e.2.2 _ hz t))
    (S.via S.zero (by omega : 0=v+h-mult y n))
  have d : h≠y := by
    intro u
    have w := S.atSingle hp.1 hh e.2.2
    exact hp.1.1 (S.via w (by omega))
  have lo : a≤n := by
    apply Nat.le_of_not_lt
    intro l
    have s := S.add (S.usesDiff hy l) (hp.1.2 _ hy.1 hy.2.1)
    exact d (single _ hh (S.via s (by omega)))
  rw [eq,show n=a by omega]

theorem wheelReverse (t : S.Wheel x p) (hh : S.Atom h) (d : h≠x i)
    (l : h≠x (i+1)) (r : h≠x (i+2)) : S.Uses (p+h) (x i) := by
  obtain ⟨j,e⟩ := t.all h hh
  subst h
  apply (t.row j _ (t.atom i)).mpr
  have z := (by decide : ∀ i j : Ix5, j=i ∨ j=i+1 ∨ j=i+2 ∨ i=j+1 ∨ i=j+2) i j
  rcases z with a|a|a|a|a
  · exact (d (congrArg x a)).elim
  · exact (l (congrArg x a)).elim
  · exact (r (congrArg x a)).elim
  · exact List.mem_cons.mpr (.inl (congrArg x a))
  · exact List.mem_cons.mpr (.inr (by simp [a]))

theorem wheelSource (t : S.Wheel x p) (mid : S.Mid p) (e : S.Entry v h y)
    {w : Int} (eq : p+x i=v+h+w) (m : S.mem w) (pos : 0<w) :
    h≠y ∧ (h=x (i+1) ∨ h=x (i+2)) := by
  have u := S.atSingle e.1.1 e.2.1 e.2.2
  have d : h≠y := fun r => e.1.1.1 (S.via u (by omega))
  have f : h≠x i := fun r => (by
    have z := S.via (e.1.1.2 _ m pos) (by omega : v+w=p)
    unfold Mid at mid
    exact S.gap (S.via (S.add z z) (by omega)))
  refine ⟨d,?_⟩
  by_cases l : h=x (i+1)
  · exact .inl l
  right
  apply Classical.byContradiction
  intro r
  have z := S.add (S.wheelReverse t e.2.1 f l r) m
  unfold Mid at mid
  exact S.excludes e.1.1 S.lastPF e.1.2 (S.via z (by omega))

theorem plusEntry (t : S.Wheel x p) (mid : S.Mid p) (rows : WheelRows x p A B)
    (plus : WPlus x p) (e : S.Entry v h (x (i+1))) :
    v+h=mult (x (i+1)) (A i) ∧ h=x (i+2) ∧ B (i+4)<A i := by
  have r := rows.eq i
  have s := rows.eq (i+1)
  have u := rows.eq (i+4)
  have le := plus i _ _ _ _ r s
  have m := plus (i+4) _ _ (A i) (B i) u (by
    rw [(by decide : ∀ i : Ix5, i+4+1=i) i]; exact r)
  have single := (S.wBlocks t r).1
  unfold WRow at r s u
  rw [(by decide : ∀ i : Ix5, i+1+1=i+2) i] at s
  rw [(by decide : ∀ i : Ix5, i+4+2=i+1) i] at u
  have use : S.Uses (mult (x (i+1)) (A i+1)) (x i) := by
    rw [nextMult]
    exact S.via (S.add (S.diffMult (t.atom (i+2)).1 le)
      (S.mult_mem (t.atom (i+1+2)).1 (B (i+1)))) (by omega)
  have eq := S.hitBlock (t.atom _) (t.atom _) (fun w => (by decide : ∀ i : Ix5, i≠i+1) i
    (t.inj _ _ w)) single use e
  have source := S.wheelSource t mid e (i:=i) (by omega)
    (S.mult_mem (t.atom (i+2)).1 (B i)) (posMult (t.atom _).2.1 (rows.right _))
  have he := source.2.resolve_left source.1
  refine ⟨eq,he,?_⟩
  apply Nat.lt_of_not_ge
  intro n
  rw [show B (i+4)=A i by omega] at u
  have q := S.wheelSource t mid e (i:=i+4) (by omega)
    (S.mult_mem (t.atom (i+4+1)).1 (A (i+4))) (posMult (t.atom _).2.1 (rows.left _))
  rw [(by decide : ∀ i : Ix5, i+4+2=i+1) i] at q
  exact (by decide : ∀ i : Ix5, i+2≠i+4+1) i (t.inj _ _ (he.symm.trans (q.2.resolve_right q.1)))
end P20.NS
