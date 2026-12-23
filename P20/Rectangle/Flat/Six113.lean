module

public import P20.Rectangle.Flat.Third113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem exclusiveNe113 {x y : Int}
    (a : S.exclusive113 p x) (b : S.exclusive113 q y)
    (ne : p≠q) (co : q≠S.F-p) : x≠y := by
  rintro rfl
  obtain ⟨r,i,h,e⟩ := b.2.1
  have := a.2.2 _ _ e
  omega

theorem six113 (t : S.LargeAS l g) (vis : S.Visible107 l g)
    (nc : S.NoCross) (tri : S.Triple113 g z)
    (ne : p≠q) (co : q≠S.F-p)
    {a b c d : Int} (ha : S.exclusive113 p a) (hb : S.exclusive113 p b)
    (hc : S.exclusive113 q c) (hd : S.exclusive113 q d)
    (ab : a≠b) (cd : c≠d) : False := by
  obtain ⟨r,mr,rp,rp',rq,rq'⟩ := S.apart113 t p q
  obtain ⟨y,my,yz,u,i,o,e⟩ := S.other113 t vis nc tri ((t.complete.2 _).mp mr)
  have dy (s x) (ex : S.exclusive113 s x) (h : s=p ∨ s=q) : y≠x := by
    rintro rfl
    have := ex.2.2 u i e
    omega
  have dz (s x) (ex : S.exclusive113 s x) : z≠x := by
    rintro rfl
    exact S.notExclusive113 t tri s ex
  have nd : [y,z,a,b,c,d].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      not_or,not_false_eq_true,and_true]
    exact ⟨⟨yz,dy p a ha (.inl rfl),dy p b hb (.inl rfl),dy q c hc (.inr rfl),dy q d hd (.inr rfl)⟩,
      ⟨dz p a ha,dz p b hb,dz q c hc,dz q d hd⟩,
      ⟨ab,S.exclusiveNe113 ha hc ne co,S.exclusiveNe113 ha hd ne co⟩,
      ⟨S.exclusiveNe113 hb hc ne co,S.exclusiveNe113 hb hd ne co⟩,cd⟩
  have le := subLength _ g nd (by
    intro x mx
    simp at mx
    rcases mx with h|h|h|h|h|h <;> subst x
    · exact my
    · exact (t.atoms _).mpr tri.1
    · exact (t.atoms _).mpr ha.1
    · exact (t.atoms _).mpr hb.1
    · exact (t.atoms _).mpr hc.1
    exact (t.atoms _).mpr hd.1)
  rw [t.len] at le
  simp at le

end
end P20.NS
