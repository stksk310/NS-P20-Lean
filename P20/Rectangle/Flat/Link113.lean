module

public import P20.Rectangle.Flat.Isle113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v A a b c x d : Int}

theorem compareIsles113 (f : S.Triad113 a b c x d A)
    (hi : S.Atom i) (hj : S.Atom j)
    (mi : i=a ∨ i=b ∨ i=c) (mj : j=a ∨ j=b ∨ j=c) (ne : i≠j)
    (u : S.isle113 A x d i) (v : S.isle113 A x d j) : False := by
  have nd := f.nd
  simp at nd
  obtain ⟨r,s,ei,di⟩ := S.isleWords113 f hi mi u
  obtain ⟨n,m,ej,dj⟩ := S.isleWords113 f hj mj v
  unfold Uses at di dj
  by_cases le : s≤m
  · have := (u j hj (by omega) (by omega) (Ne.symm ne)).2
    rw [nextMult] at ej
    exact this (S.via (S.add (S.add di (S.mult_mem hj.1 n)) (S.diffMult f.hk.1 le)) (by omega))
  rw [nextMult] at ei
  exact (v i hi (by omega) (by omega) ne).2 (S.via (S.add (S.add dj (S.mult_mem hi.1 r))
    (S.diffMult f.hk.1 (show m≤s by omega))) (by omega))

theorem disjoint113 (t : S.LargeAS l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A)
    (hi : S.Atom i) (hj : S.Atom j)
    (mi : i=a ∨ i=b ∨ i=c) (mj : j=a ∨ j=b ∨ j=c) (ne : i≠j)
    (u : S.Together (A+x) i j) (v : S.Together (A+d) i j) : False := by
  have nd := f.nd
  simp at nd
  have e := S.triEntry113 f hi mi
  have o := S.triEntry113 f hj mj
  have hq := S.reflect t.asym e.1
  have hp := S.reflect t.asym o.1
  let Y := S.F-(A-i)+j
  have only (z) (hz : S.Atom z) (uz : S.Uses Y z) :
      (z=a ∨ z=b ∨ z=c) ∧ z≠i ∧ z≠j := by
    have no : ¬S.Together (A+z) i j := fun h =>
      S.gap (S.via (S.add h uz) (by unfold Y;omega))
    have zx : z≠x := by rintro rfl;exact no u
    have zd : z≠d := by rintro rfl;exact no v
    have := f.gen z hz
    refine ⟨by omega,fun h => hp.1.1 (S.via uz (by unfold Y;omega)),
      fun h => hq.1.1 (S.via uz (by unfold Y;omega))⟩
  have mem : S.mem Y := hq.1.2 _ hj.1 hj.2.1
  obtain ⟨z,hz,uz⟩ := S.anyUse mem (by
    have := S.pfPositive hq.1
    have := hj.2.1
    unfold Y;omega)
  have z0 := only z hz uz
  have single : S.Single Y z := by
    intro w hw uw
    obtain ⟨mw,wi,wj⟩ := only w hw uw
    obtain ⟨mz,zi,zj⟩ := z0
    by_cases wz : w=z
    · exact wz
    have bound := subLength [w,z,i,j] [a,b,c] (by simp [wz,wi,wj,zi,zj,ne]) (by
      intro r mr
      simp at mr ⊢
      rcases mr with rfl|rfl|rfl|rfl <;> assumption)
    exact (by simp at bound)
  have eq := nc _ _ _ _ _ f.hj hz e ⟨hq,hj,single⟩ ne (by simpa using o.1)
  have bo : Y=A := by unfold Y;omega
  rw [bo] at uz
  have := f.pure _ hz uz
  omega

end
end P20.NS
