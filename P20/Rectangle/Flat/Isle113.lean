module

public import P20.Rectangle.Flat.Shape113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v A a b c x d : Int}

def isle113 (A x d i : Int) :=
  ∀ j, S.Atom j → j≠x → j≠d → j≠i →
    ¬S.Together (A+x) i j ∧ ¬S.Together (A+d) i j

theorem twoWord113 {u y : Int} (mem : S.mem u)
    (only : ∀ z, S.Atom z → S.Uses u z → z=i ∨ z=y) :
    ∃ n m, u=mult i n+mult y m := by
  obtain ⟨w,hw⟩ := S.factor mem
  obtain ⟨n,m,eq⟩ := twoSum111 (x:=i) (y:=y) w (by
    intro z mz
    exact only z (hw.1 z mz) ((S.fullSupport (hw.1 z mz)).mpr ⟨w,hw,mz⟩))
  exact ⟨n,m,hw.2.symm.trans eq⟩

theorem isleWords113 (f : S.Triad113 a b c x d A)
    (hi : S.Atom i) (mi : i=a ∨ i=b ∨ i=c) (iso : S.isle113 A x d i) :
    ∃ n m, A+x=mult i (n+1)+mult d m ∧ S.Uses (A+d-i) (mult i (n+1)) := by
  have nd := f.nd
  simp at nd
  have hp := (f.rows i hi).mpr mi
  obtain ⟨k,eq⟩ := S.onlyMult (hp.1.2 _ hi.1 hi.2.1) (by
    rw [Int.sub_add_cancel];exact f.pure)
  rw [Int.sub_add_cancel] at eq
  obtain ⟨n,m,w⟩ := S.twoWord113 (i:=i) (y:=d) (hp.1.2 _ f.hj.1 f.hj.2.1) (by
    intro z hz uz
    by_cases zi : z=i
    · exact .inl zi
    by_cases zd : z=d
    · exact .inr zd
    have zx : z≠x := by rintro rfl;exact S.noLoop hp.1 _ uz
    exact ((iso z hz zx zd zi).1 (S.via uz (by omega))).elim)
  obtain ⟨u,v,h⟩ := S.twoWord113 (i:=i) (y:=x) (hp.1.2 _ f.hk.1 f.hk.2.1) (by
    intro z hz uz
    by_cases zi : z=i
    · exact .inl zi
    by_cases zx : z=x
    · exact .inr zx
    have zd : z≠d := by rintro rfl;exact S.noLoop hp.1 _ uz
    exact ((iso z hz zx zd zi).2 (S.via uz (by omega))).elim)
  have vk : v<k := by
    by_cases le : k≤v
    · have := S.atomOnly f.hk i hi (S.via (S.add (S.mult_mem hi.1 u)
        (S.diffMult f.hj.1 le)) (by omega))
      omega
    omega
  have nu : n<u := by
    by_cases le : u≤n
    · have dx := S.diffMult f.hj.1 (show v+1≤k by omega)
      rw [nextMult] at dx
      have := f.pure d f.hk (S.via (S.add (S.add dx (S.diffMult hi.1 le))
        (S.mult_mem f.hk.1 m)) (by omega))
      omega
    omega
  refine ⟨n,m,by rw [nextMult];omega,?_⟩
  exact S.via (S.add (S.diffMult hi.1 (show n+1≤u by omega))
    (S.mult_mem f.hj.1 v)) (by omega)

end
end P20.NS
