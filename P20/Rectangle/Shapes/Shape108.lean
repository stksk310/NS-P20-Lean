module

public import P20.Rectangle.Shapes.Flat108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d e m n R V T W i j : Nat}

def Cover108 (a x y : Int) (k l : Nat) (L : List (Nat × Nat)) :=
  ∀ i j, 1≤i → 1≤j → i≤k → j≤l →
    (S.Touch108 a x y i j ↔ ∃ u∈L, u.1≤i ∧ u.2≤j)

theorem shortCover108 (h : S.Short108 a b x y c k l) :
    S.Cover108 a x y k l [(1,1)] ∧ S.Cover108 b x y k l [(k,1),(1,l)] := by
  obtain ⟨t,⟨r,v,p⟩,_⟩ := h
  have m : S.Touch108 a x y 1 1 := by
    unfold Point108 at p
    rw [nextMult a] at p
    unfold Touch108
    exact S.via (S.add (S.mult_mem t.ha.1 r) (S.mult_mem t.hk.1 v)) (by omega)
  constructor
  · intro i j hi hj _ _
    exact iff_of_true (S.touchUp108 t.hi t.hj m hi hj) ⟨(1,1),by simp,hi,hj⟩
  intro i j hi hj x0 y0
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro z
    by_cases q : i=k
    · exact ⟨(k,1),.inl rfl,by exact Nat.le_of_eq q.symm,hj⟩
    by_cases w : j=l
    · exact ⟨(1,l),.inr rfl,hi,by exact Nat.le_of_eq w.symm⟩
    exact (S.rectAvoid108 t m z (by omega) (by omega)).elim
  rintro ⟨u,rfl|rfl,h,g⟩
  · have f : S.Touch108 b x y k 1 := by
      simp only [Touch108,nextMult,zeroMult]
      exact S.via (t.xb.1.2 _ t.hj.1 t.hj.2.1) (by omega)
    exact S.touchUp108 t.hi t.hj f h g
  have f : S.Touch108 b x y 1 l := by
    simp only [Touch108,nextMult,zeroMult]
    exact S.via (t.yb.1.2 _ t.hi.1 t.hi.2.1) (by omega)
  exact S.touchUp108 t.hi t.hj f h g

theorem flatCover108 (asym : S.AS)
    (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (flat : S.Flat108 a x y d e) :
    S.Cover108 a x y k l [(1,e),(d,1)] ∧
    ∃ L, L.length≤3 ∧ S.Cover108 b x y k l L := by
  constructor
  · intro i j hi hj _ _
    rw [S.flatIff108 f flat hi hj]
    simp [hi,hj,or_comm]
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have := f.wide
  have := f.tall
  by_cases hp : S.P (mult x (d-1)+mult y (e-1)-a)
  · rcases S.flatEdge108 asym f g flat hp with p|p|p|p
    · refine ⟨[(k,1),(1,l),(k+1-d,l+2-e)],by simp,?_⟩
      intro i j hi hj h g
      rw [S.threshold108 asym f flat hi hj h g]
      simp [hp,hi,hj]
      omega
    · refine ⟨[(k,1),(1,l),(k+2-d,l+1-e)],by simp,?_⟩
      intro i j hi hj h g
      rw [S.threshold108 asym f flat hi hj h g]
      simp [hp,hi,hj]
      omega
    · refine ⟨[(k,1),(1,l+2-e),(2,l+1-e)],by simp,?_⟩
      intro i j hi hj h g
      rw [S.threshold108 asym f flat hi hj h g]
      simp [hp,hi,hj]
      omega
    refine ⟨[(1,l),(k+2-d,1),(k+1-d,2)],by simp,?_⟩
    intro i j hi hj h g
    rw [S.threshold108 asym f flat hi hj h g]
    simp [hp,hi,hj]
    omega
  refine ⟨[(1,l),(k,1),(k+1-d,l+1-e)],by simp,?_⟩
  intro i j hi hj h g
  rw [S.threshold108 asym f flat hi hj h g]
  simp [hp,hi,hj]
  omega
end P20.NS
