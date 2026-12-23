module

public import P20.Rectangle.Flat.Orbit113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem room113 (t : S.LargeAS l g) (vis : S.Visible107 l g)
    (nc : S.NoCross) (hz : S.Atom z) (e : S.Entry p i z)
    (n : S.inp g (p+i)=3) : num g (S.exclusive113 p)≤2 := by
  have tri : S.Triple113 g z := ⟨hz,p,i,e,n⟩
  have ext : ∃ q j, S.Entry q j z ∧ q≠p ∧ q≠S.F-p := by
    apply Classical.byContradiction
    intro no
    apply S.notExclusive113 t tri p
    refine ⟨hz,⟨p,i,.inl rfl,e⟩,?_⟩
    intro q j f
    by_cases a : q=p
    · exact .inl a
    exact .inr (Classical.byContradiction fun b => no ⟨q,j,f,a,b⟩)
  obtain ⟨q,j,f,ne,co⟩ := ext
  obtain ⟨y,my,yz,h1,h2⟩ := S.mono113 t nc hz f (by rw [S.sameColumn hz f e];exact n)
  have ey : S.exclusive113 q y := ⟨(t.atoms _).mp my,h1,h2⟩
  have ny : ¬ S.exclusive113 p y := fun hy => S.exclusiveNe113 hy ey (Ne.symm ne) co rfl
  obtain ⟨r,mr,rp,rp',rq,rq'⟩ := S.apart113 t p q
  obtain ⟨v,mv,vz,u,k,o,w⟩ := S.other113 t vis nc tri ((t.complete.2 _).mp mr)
  have nv : ¬ S.exclusive113 p v := fun h => by have := h.2.2 _ _ w;omega
  have vy : v≠y := by
    rintro rfl
    have := h2 _ _ w
    omega
  obtain ⟨a,nd,ma,h⟩ := selectNum t.nd (S.exclusive113 p)
  have nd' : (v::y::z::a).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,ma]
    exact ⟨fun u => u.elim vy (fun h => h.elim vz (fun e => nv e.2)),
      fun h => h.elim yz (fun e => ny e.2),fun h => S.notExclusive113 t tri p h.2,nd⟩
  have le := subLength _ g nd' (by
    intro x mx
    simp only [List.mem_cons,ma] at mx
    rcases mx with rfl|rfl|rfl|b
    · exact mv
    · exact my
    · exact (t.atoms _).mpr hz
    exact b.1)
  simp only [List.length_cons,t.len] at le
  omega

end
end P20.NS
