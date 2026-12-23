module

public import P20.Rectangle.Flat.Stage113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v A a b c x d : Int}

theorem visibleAll113 (t : S.LargeAS l g) : S.Visible107 l g := by
  have seen (p) (hp : p∈l) := (S.visibleOrArrow t.asym t.atoms t.nd t.len
    ((t.complete.2 _).mp hp)).resolve_right (fun q => directed107 S l g t p hp q.1 q.2)
  constructor
  · intro p hp low
    obtain ⟨z,hz,h,e⟩ := seen p hp
    have w : S.Counted p z := ⟨low,e.imp (fun r => ⟨h,r⟩) (fun r => ⟨h,r⟩)⟩
    exact (numPos t.nd).mpr ⟨z,hz,w⟩
  intro p hp mid
  obtain ⟨z,hz,h,e⟩ := seen p hp
  have m := mid
  unfold Mid at m
  rw [show S.F-p=p by omega] at e
  exact ⟨z,hz,p,h,mid,e.elim id id⟩

theorem boxes113 : Boxes108 :=
  patternEquiv108.mp (patterns110.mpr (edges110.mp (flatEquiv111.mp
    (sharedEquiv111.mp (wholeEquiv111.mp (narrowEquiv112.mp
      (balancedEquiv112.mp balanced113)))))))

theorem crossFree113 (t : S.LargeAS l g) : S.NoCross := by
  apply Classical.byContradiction
  intro h
  exact boxes113 S l g t (S.visibleAll113 t) ((S.obstruction108 t).mp h)

theorem large113 (five : S.Five) (asym : S.AS) (big : ¬ S.Bound 5)
    (nd : g.Nodup) (len : g.length=5) (atoms : ∀ z, z∈g ↔ S.Atom z) :
    ∃ l, S.LargeAS l g := by
  obtain ⟨L,hl⟩ := S.pfList
  have sz : 5≤L.length := by
    by_cases le : L.length≤4
    · exact (big (S.completeBound hl le)).elim
    omega
  exact ⟨L,asym,hl,atoms,nd,len,sz,fun _ _ => S.noUnit five asym hl sz⟩

theorem crossBound113 (five : S.Five) (asym : S.AS)
    (hx : S.Atom x) (hy : S.Atom z) (u : S.Entry p i x) (w : S.Entry (S.F-p) j z)
    (ne : i≠j) (r : S.P (p+i-j)) (diff : p+i-j≠S.F-p) : S.Bound 5 := by
  apply Classical.byContradiction
  intro big
  obtain ⟨G,nd,len,atoms⟩ := five
  obtain ⟨L,t⟩ := S.large113 ⟨G,nd,len,atoms⟩ asym big nd len atoms
  exact diff (S.crossFree113 t p i x j z hx hy u w ne r)

theorem fourBound113 (asym : S.AS) (nd : g.Nodup) (len : g.length=5)
    (atoms : ∀ z, z∈g ↔ S.Atom z) (hx : S.Atom x) (e : S.Entry p i x)
    (four : 4≤S.inp g (p+i)) : S.Bound 5 := by
  apply Classical.byContradiction
  intro big
  obtain ⟨L,t⟩ := S.large113 ⟨g,nd,len,atoms⟩ asym big nd len atoms
  have := S.threeInputs113 t (S.crossFree113 t) hx e
  omega

theorem twoTripleBound113 (asym : S.AS) (nd : g.Nodup) (len : g.length=5)
    (atoms : ∀ z, z∈g ↔ S.Atom z) (u : S.Triple113 g x) (w : S.Triple113 g z)
    (ne : x≠z) : S.Bound 5 := by
  apply Classical.byContradiction
  intro big
  obtain ⟨L,t⟩ := S.large113 ⟨g,nd,len,atoms⟩ asym big nd len atoms
  exact ne (S.only113 t (S.crossFree113 t) u w)

theorem wideBound113 (asym : S.AS) (nd : g.Nodup) (len : g.length=5)
    (atoms : ∀ z, z∈g ↔ S.Atom z) (hz : S.Atom z) (e : S.Entry p i z)
    (n : 3≤S.inp g (p+i)) (hj : S.Atom j) (ne : i≠j)
    (hq : S.P (p+i-j)) (co : p+i-j≠S.F-p) (wide : 3≤S.occ g (S.F-p+j)) :
    S.Bound 5 := by
  apply Classical.byContradiction
  intro big
  obtain ⟨L,t⟩ := S.large113 ⟨g,nd,len,atoms⟩ asym big nd len atoms
  have nc := S.crossFree113 t
  have hn := S.threeInputs113 t nc hz e
  have := S.mirrorTwo113 t (S.visibleAll113 t) nc hz e (by omega) hj ne hq co
  omega

end
end P20.NS
