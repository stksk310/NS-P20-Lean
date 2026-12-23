module

public import P20.ThreeInput.Five115

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j h y z v A a b c x d r u s o : Int}

/-! E86 count_one §6: each side carries exactly one edge, and the two edges share a row.
We name the rows a₁ (common), b₁ (x-edge), c₁ (d-edge). -/

structure Shape115 (g : List Int) (a b c x d A a₁ b₁ c₁ : Int) : Prop where
  L4 : S.Last114 g a b c x d A
  ma : Row115 a b c a₁
  mb : Row115 a b c b₁
  mc : Row115 a b c c₁
  ab : a₁≠b₁
  ac : a₁≠c₁
  bc : b₁≠c₁
  ex : S.Together (A+x) a₁ b₁
  ed : S.Together (A+d) a₁ c₁
  xac : ¬S.Together (A+x) a₁ c₁
  xbc : ¬S.Together (A+x) b₁ c₁
  dab : ¬S.Together (A+d) a₁ b₁
  dbc : ¬S.Together (A+d) b₁ c₁

/-- No row has two edges on one side. -/
theorem noTwo115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A) {e₀ : Int}
    (go : e₀=x ∨ e₀=d) (mh : Row115 a b c h) (mi : Row115 a b c i) (mj : Row115 a b c j)
    (hi : h≠i) (hj : h≠j) (ij : i≠j)
    (e1 : S.Together (A+e₀) h i) (e2 : S.Together (A+e₀) h j) : False := by
  rcases go with e|e <;> subst e
  · exact S.oneX115 t L4.toStage113.toTriad113 L4.toStage113.count mh mi mj hi hj ij e1 e2
  · exact S.oneD115 t L4 mh mi mj hi hj ij e1 e2

set_option maxHeartbeats 1000000 in
/-- E86 count_one §6. -/
theorem shape115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A) :
    ∃ a₁ b₁ c₁, S.Shape115 g a b c x d A a₁ b₁ c₁ := by
  have f := L4.toStage113.toTriad113
  have nd := S.rowsNd115 f
  -- an edge exists
  have edge : ∃ i j e₀, Row115 a b c i ∧ Row115 a b c j ∧ i≠j ∧ (e₀=x ∨ e₀=d) ∧
      S.Together (A+e₀) i j := by
    apply Classical.byContradiction
    intro none
    have isl (i : Int) (mi : Row115 a b c i) : S.isle113 A x d i := by
      intro j aj jx jd ji
      have mj : Row115 a b c j := by
        rcases f.gen j aj with e|e|e|e|e
        · exact .inr (.inr e)
        · exact .inl e
        · exact .inr (.inl e)
        · exact (jx e).elim
        · exact (jd e).elim
      exact ⟨fun tg => none ⟨i,j,x,mi,mj,Ne.symm ji,.inl rfl,tg⟩,
        fun tg => none ⟨i,j,d,mi,mj,Ne.symm ji,.inr rfl,tg⟩⟩
    exact L4.toStage113.isle a b f.ha (S.rowAtom114 f (.inr (.inl rfl))) (.inl rfl) (.inr (.inl rfl)) nd.1
      (isl a (.inl rfl)) (isl b (.inr (.inl rfl)))
  obtain ⟨i,j,e₀,mi,mj,ij,go,eij⟩ := edge
  obtain ⟨h,mh,hi,hj⟩ := third114 (S.sub3_114 f) mi mj (Ne.symm ij)
  have ai := S.rowAtom114 f mi
  have aj := S.rowAtom114 f mj
  -- h has an edge to i or j
  have hEdge : ∃ e₁, (e₁=x ∨ e₁=d) ∧ (S.Together (A+e₁) h i ∨ S.Together (A+e₁) h j) := by
    apply Classical.byContradiction
    intro none
    exact S.oneEdge115 t (e₀:=e₀) ⟨L4,mi,mj,mh,ij,Ne.symm hi,Ne.symm hj,go,eij,
      fun tg => none ⟨x,.inl rfl,.inl tg⟩,fun tg => none ⟨d,.inr rfl,.inl tg⟩,
      fun tg => none ⟨x,.inl rfl,.inr tg⟩,fun tg => none ⟨d,.inr rfl,.inr tg⟩⟩
  obtain ⟨e₁,g1,ee⟩ := hEdge
  -- the common row u carries the e₀-edge uw and the e₁-edge hu
  have build (u w : Int) (mu : Row115 a b c u) (mw : Row115 a b c w) (uw : u≠w) (hu : h≠u)
      (hw : h≠w) (e0 : S.Together (A+e₀) u w) (e1 : S.Together (A+e₁) h u) :
      ∃ a₁ b₁ c₁, S.Shape115 g a b c x d A a₁ b₁ c₁ := by
    have n1 : ¬S.Together (A+e₀) u h := fun tg =>
      S.noTwo115 t L4 go mu mw mh uw (Ne.symm hu) (Ne.symm hw) e0 tg
    have n2 : ¬S.Together (A+e₀) w h := fun tg =>
      S.noTwo115 t L4 go mw mu mh (Ne.symm uw) (Ne.symm hw) (Ne.symm hu) (S.togSymm115 e0) tg
    have n3 : ¬S.Together (A+e₁) u w := fun tg =>
      S.noTwo115 t L4 g1 mu mh mw (Ne.symm hu) uw hw (S.togSymm115 e1) tg
    have n4 : ¬S.Together (A+e₁) w h := fun tg =>
      S.noTwo115 t L4 g1 mh mu mw hu hw uw e1 (S.togSymm115 tg)
    rcases go with rfl|rfl <;> rcases g1 with rfl|rfl
    · exact (n1 (S.togSymm115 e1)).elim
    · exact ⟨u,w,h,L4,mu,mw,mh,uw,Ne.symm hu,Ne.symm hw,e0,S.togSymm115 e1,n1,n2,n3,n4⟩
    · exact ⟨u,h,w,L4,mu,mh,mw,Ne.symm hu,uw,hw,S.togSymm115 e1,e0,n3,
        fun tg => n4 (S.togSymm115 tg),n1,fun tg => n2 (S.togSymm115 tg)⟩
    · exact (n1 (S.togSymm115 e1)).elim
  rcases ee with e|e
  · exact build i j mi mj ij hi hj eij e
  · exact build j i mj mi (Ne.symm ij) hj hi (S.togSymm115 eij) e

/-- Y_sr for a pair without edges is supported on {x,d}. -/
theorem bothXD115 (t : S.LargeAS l g) (L4 : S.Last114 g a b c x d A)
    (ms : Row115 a b c s) (mr : Row115 a b c r) (sr : s≠r)
    (nx : ¬S.Together (A+x) s r) (nd : ¬S.Together (A+d) s r) :
    S.Both x d (S.F-A+s+r) := by
  have f := L4.toStage113.toTriad113
  have as := S.rowAtom114 f ms
  have ar := S.rowAtom114 f mr
  have dc : A-r≠S.F-(A-s) := fun e => nd (show S.mem (A+d-s-r) from S.via L4.pos.1 (by omega))
  have ux := S.exc115 t L4 ms mr sr dc (.inl rfl) nx
  have ud := S.exc115 t L4 ms mr sr dc (.inr rfl) nd
  have o2 := L4.toStage113.mirror s r as ar ms mr sr dc
  have only := S.onlyTwo114 t (by omega) f.hj f.hk ux ud (Ne.symm (S.dx115 f))
  intro w aw
  constructor
  · intro uw
    rcases only w aw uw with e|e <;> simp [e]
  · intro mw
    simp at mw
    rcases mw with e|e
    · rw [e];exact ux
    · rw [e];exact ud

/-- U(H-a₁) = {x,d}. -/
theorem shA115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁) :
    S.Both x d (S.F-A+b₁+c₁) := S.bothXD115 t Q.L4 Q.mb Q.mc Q.bc Q.xbc Q.dbc

/-- U(H-c₁) = {c₁,d}. -/
theorem shC115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁) :
    S.Both c₁ d (S.F-A+a₁+b₁) := by
  have dc : A-b₁≠S.F-(A-a₁) := fun e =>
    Q.dab (show S.mem (A+d-a₁-b₁) from S.via Q.L4.pos.1 (by omega))
  exact S.ySide115 t Q.L4 Q.ma Q.mb Q.mc Q.ab Q.ac Q.bc dc (.inl ⟨rfl,rfl⟩)
    (fun u => S.gap (S.via (S.add u Q.ex) (by omega)))

/-- H-b₁ = A, or U(H-b₁) = {b₁,x}. -/
theorem shB115 (t : S.LargeAS l g) {a₁ b₁ c₁ : Int} (Q : S.Shape115 g a b c x d A a₁ b₁ c₁) :
    A-c₁=S.F-(A-a₁) ∨ S.Both b₁ x (S.F-A+a₁+c₁) := by
  by_cases sc : A-c₁=S.F-(A-a₁)
  · exact .inl sc
  · exact .inr (S.ySide115 t Q.L4 Q.ma Q.mc Q.mb Q.ac Q.ab (Ne.symm Q.bc) sc (.inr ⟨rfl,rfl⟩)
      (fun u => S.gap (S.via (S.add u Q.ed) (by omega))))

end
end P20.NS
