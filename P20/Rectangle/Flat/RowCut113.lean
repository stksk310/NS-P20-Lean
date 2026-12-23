module

public import P20.Rectangle.Flat.Cut113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v A a b c x d : Int}

theorem rowCut113 (t : S.LargeAS l g) (f : S.Triad113 a b c x d A)
    (hi : S.Atom i) (mi : i=a ∨ i=b ∨ i=c) (w : S.Single (S.F-A+d) i) :
    ∃ m, S.F-A+d=mult i m ∧ 0<m ∧
      (S.Critical i (m+1) ∨ (S.Critical i (m+2) ∧ S.Entry (S.F-(A-i)) d i)) := by
  obtain ⟨mem,pos,_⟩ := S.common113 t f
  obtain ⟨m,u⟩ := S.onlyMult mem w
  refine ⟨m,u,?_,?_⟩
  · cases m with
    | zero => simp at u;omega
    | succ => omega
  have nd := f.nd
  simp at nd
  obtain ⟨r,h⟩ := S.criticalExists hi f.hk (by omega)
  have lt : m<r := by
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨pr,v,hv,no⟩ := h.1
    cases v with
    | nil =>
      have := hv.2
      have := posMult hi.2.1 pr
      simp at *
      omega
    | cons b v =>
      have hb := hv.1 b (by simp)
      have y := (S.fullSupport (v:=mult i r) hb).mpr ⟨b::v,hv,by simp⟩
      have eq := w b hb (S.via (S.add y (S.diffMult hi.1 le)) (by omega))
      exact no (by simp [eq])
  by_cases eq : r=m+1
  · exact .inl (eq ▸ h)
  have hp := S.reflect t.asym ((f.rows i hi).mpr mi)
  have e : S.F-(A-i)+d=mult i (m+1) := by rw [nextMult];omega
  have one : S.Single (S.F-(A-i)+d) i := by
    rw [e];exact S.shortSingle h (by omega)
  obtain ⟨s,cs,es⟩ := (S.singleReturn hp.1 f.hk hi).mp one
  have ms : m+1=s := by
    rcases Nat.lt_trichotomy (m+1) s with l|l|l
    · have := strictMult hi.2.1 l;omega
    · exact l
    have := strictMult hi.2.1 l;omega
  subst s
  exact .inr ⟨cs,hp,f.hk,one⟩
end
end P20.NS
