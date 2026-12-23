module

public import P20.Rectangle.Complement.Mid112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem cleanBlock112 (f : S.Frame a b x y c)
    (hp : S.PF p) (na : ¬ S.Uses (p+a) b) (hc : S.Uses (p+a) c)
    (all : ∀ r, S.Fiber (p+a) r → 0<r c) :
    ∃ i j h, p+a=mult x i+mult y j+mult c h ∧ 0<h ∧ S.Single (mult c h) c := by
  obtain ⟨i,j,h,w,_⟩ := S.extractijk_k f hc (S.noLoop hp _) na
  simp [word5] at w
  obtain ⟨u,⟨I,J,eq⟩,min0⟩ := least (fun z => ∃ i j, p+a=mult x i+mult y j+mult c z)
    h ⟨i,j,w⟩
  have nd := f.nd
  simp at nd
  have pu : 0<u := by
    by_cases u0 : u=0
    · simp [u0] at eq
      obtain ⟨w1,w2,h1⟩ := S.repeatWord x I f.hi
      obtain ⟨w3,w4,h2⟩ := S.repeatWord y J f.hj
      have z0 : S.Z (p+a) (w1++w3) := by
        constructor
        · intro t0 mt
          rcases List.mem_append.mp mt with m0|m0
          · exact w2.1 _ m0
          exact w4.1 _ m0
        rw [sumAppend,w2.2,w4.2,eq]
      have := List.count_pos_iff.mp (all (fun t0 => (w1++w3).count t0) ⟨_,z0,fun _ => rfl⟩)
      rcases List.mem_append.mp this with m0|m0
      · have := h1 c m0;omega
      have := h2 c m0;omega
    omega
  refine ⟨I,J,u,eq,pu,?_⟩
  intro z hz uz
  by_cases d0 : z=c
  · exact d0
  have rem : S.mem (p+a-mult c u) :=
    S.via (S.add (S.mult_mem f.hi.1 I) (S.mult_mem f.hj.1 J)) (by omega)
  have noA : ¬ S.Uses (mult c u-z) a :=
    fun e0 => hp.1 (S.via (S.add (S.add rem e0) hz.1) (by omega))
  have noB : ¬ S.Uses (mult c u-z) b :=
    fun e0 => na (S.via (S.add (S.add rem e0) hz.1) (by omega))
  obtain ⟨i0,j0,h0,r0⟩ := S.extractijk_ f uz noA noB
  simp [word5] at r0
  have lt : h0<u := by
    apply Nat.lt_of_not_ge
    intro ge
    have := S.pos (S.diffMult f.hk.1 ge)
    have := S.pos (S.mult_mem f.hi.1 i0)
    have := S.pos (S.mult_mem f.hj.1 j0)
    have := hz.2.1
    omega
  apply (min0 h0 lt _).elim
  have h3 := S.usesMore uz rem
  rcases f.gen z hz with e0|e0|e0|e0|e0
  · exact ⟨I+i0+1,J+j0,by rw [nextMult,mult_split,mult_split];omega⟩
  · subst z;exact (S.noLoop hp _ h3).elim
  · subst z;exact (na h3).elim
  · exact ⟨I+i0,J+j0+1,by rw [nextMult,mult_split,mult_split];omega⟩
  exact (d0 e0).elim

end P20.NS
