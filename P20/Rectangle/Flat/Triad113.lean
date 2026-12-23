module

public import P20.Rectangle.Flat.Wide113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v A a b c x d : Int}

structure Triad113 (a b c x d A : Int) : Prop extends S.Frame a b c x d where
  pure : S.Single A x
  rows : ∀ i, S.Atom i → (S.P (A-i) ↔ i=a ∨ i=b ∨ i=c)

theorem triad113 (t : S.LargeAS l g) (h : S.Triple113 g x) :
    ∃ a b c d A, S.Triad113 a b c x d A ∧ S.inp g A=3 := by
  obtain ⟨hx,p,i,e,n⟩ := h
  let A := p+i
  obtain ⟨L,nd,mem,len⟩ := selectNum t.nd (fun y => S.P (A-y))
  have len3 : L.length=3 := by change num g (fun y => S.P (A-y))=3 at n;omega
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, L=[a,b,c] := by
    cases L with
    | nil => simp at len3
    | cons a L =>
      cases L with
      | nil => simp at len3
      | cons b L =>
        cases L with
        | nil => simp at len3
        | cons c L =>
          have : L=[] := by simpa using len3
          exact ⟨a,b,c,by rw [this]⟩
  have atoms (z) (mz : z∈[a,b,c]) := (t.atoms z).mp ((mem z).mp mz).1
  have ax (z) (mz : z∈[a,b,c]) : z≠x := by
    rintro rfl
    exact ((mem z).mp mz).2.1.1 (S.atSingle e.1.1 e.2.1 e.2.2)
  simp at nd
  obtain ⟨d,f⟩ := S.completeFrame108 ⟨g,t.nd,t.len,t.atoms⟩
    (atoms a (by simp)) (atoms b (by simp)) (atoms c (by simp)) hx
    (by omega) (by omega) (ax _ (by simp)) (by omega) (ax _ (by simp)) (ax _ (by simp))
  refine ⟨a,b,c,d,A,⟨f,e.2.2,?_⟩,n⟩
  intro y hy
  simpa [(t.atoms y).mpr hy] using (mem y).symm

theorem triEntry113 (f : S.Triad113 a b c x d A) (hi : S.Atom i)
    (e : i=a ∨ i=b ∨ i=c) : S.Entry (A-i) i x :=
  ⟨(f.rows i hi).mpr e,hi,by rw [Int.sub_add_cancel];exact f.pure⟩

theorem common113 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A) :
    S.mem (S.F-A+d) ∧ 0<S.F-A+d ∧ ¬ S.Uses (S.F-A+d) d := by
  have nd := f.nd
  simp at nd
  have no : ¬ S.mem (A-d) := fun h => by have := f.pure d f.hk h;omega
  have np : ¬ S.P (A-d) := fun h => by have := (f.rows d f.hk).mp h;omega
  have m : S.mem (S.F-A+d) := by
    rw [show S.F-A+d=S.F-(A-d) by omega]
    rcases S.partition t.asym (A-d) with h|h|h
    · exact (no h.1).elim
    · exact h.2.1
    exact (np h.2.2).elim
  have p := (f.rows a f.ha).mpr (.inl rfl)
  refine ⟨m,?_,?_⟩
  · have := S.pos m
    by_cases eq : S.F-A+d=0
    · have q := S.reflect t.asym p
      rw [show S.F-(A-a)=a-d by omega] at q
      exact (t.no a d f.ha f.hk q).elim
    omega
  intro u
  have h := p.1.2 _ f.ha.1 f.ha.2.1
  exact S.gap (S.via (S.add u h) (by omega))

end
end P20.NS
