module

public import P20.Counting.Accounts

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p z : Int}

theorem centerOnly (a : S.AS) (hl : S.Complete l) (none : ¬ S.edge l)
    (hz : S.Atom z) {b} (e : S.Entry p b z) (c : S.CenterAt z) : S.Mid p := by
  apply Classical.byContradiction
  intro no
  apply none
  refine ⟨z,hz,c,(numPos hl.1).mpr ?_⟩
  by_cases low : S.Low p
  · exact ⟨p,(hl.2 p).mpr e.1,low,.inl ⟨b,e⟩⟩
  refine ⟨S.F-p,(hl.2 _).mpr (S.reflect a e.1),?_,.inr ⟨b,?_⟩⟩
  · unfold Mid Low at *; omega
  rw [show S.F-(S.F-p)=p by omega]
  exact e

theorem everyColumn (hl : g.Nodup) (atoms : ∀ z, z∈g ↔ S.Atom z)
    (n : g.length=5) (w : num g S.FullAt=5) : S.AllColumns := by
  intro z hz
  apply Classical.byContradiction
  intro t
  have p := List.perm_cons_erase ((atoms z).mpr hz)
  have e := p.length_eq
  rw [List.length_cons] at e
  have b := numAtMost (q:=S.FullAt) hl (g.erase z) (by
    intro q hq u
    exact (List.mem_erase_of_ne (show q≠z from fun k => t (k ▸ u))).mpr hq)
  omega

theorem loneCenter (a : S.AS) (hl : S.Complete l)
    (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup) (n : g.length=5)
    (m : num g (S.mark l)=1) (all : S.AllColumns) (none : ¬S.edge l) :
    S.Bound 4 := by
  obtain ⟨x,hx,⟨⟨f,b,mid,e⟩,zero⟩⟩ := (numPos nd).mp (by omega : 0<num g (S.mark l))
  have ax := (atoms x).mp hx
  have u : S.Isolated f b x := by
    refine ⟨⟨g,nd,n,atoms⟩,a,e.1,mid,e.2.1,ax,e.2.2,?_,?_,all⟩
    · intro z hz h t
      have cz : S.CenterAt z := ⟨f,h,mid,t⟩
      have dz : S.degree l z=0 := by
        have b : 0≤S.degree l z := (numBounds _ _).1
        have c : ¬0<S.degree l z := fun w => none ⟨z,hz,cz,w⟩
        omega
      exact numUnique (q:=S.mark l) nd (by omega) ((atoms z).mpr hz) hx ⟨cz,dz⟩ ⟨⟨f,b,mid,e⟩,zero⟩
    · intro p h t
      have v := S.centerOnly a hl none ax t ⟨f,b,mid,e⟩
      have eq := S.sameColumn ax t e
      unfold Mid at v mid
      omega
  exact (S.isolatedType u).1

theorem completeBound (hl : S.Complete l) (len : l.length≤4) : S.Bound 5 := by
  intro v nd hp
  have b := subLength v (S.F::l) nd (by
    intro p m
    rw [List.mem_cons,hl.2]
    by_cases t : p=S.F
    · exact .inl t
    exact .inr ⟨hp p m,t⟩)
  rw [List.length_cons] at b
  omega

theorem weightedBound (a : S.AS) (hl : S.Complete l)
    (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup) (n : g.length=5)
    (make : 5≤l.length → S.Local l g) : S.Bound 5 := by
  by_cases big : 5≤l.length
  · have t := make big
    have eq := S.totals a hl (g:=g) (by
      intro z hz
      have c := t.cap z hz
      have b := (bitBounds (S.CenterAt z)).1
      omega)
    have pairs := S.orbitCount a hl
    have mo := S.centerCount hl
    have mm := t.marks
    have full := (numBounds g S.FullAt).2
    obtain ⟨less,absent⟩ := S.lossLimit hl t
    have nn : 0≤tot l (S.gain l g) := by
      have b := totLe (l:=l) (w:=fun _ => 0) (v:=S.gain l g)
        (by intro p _; change 0≤S.gain l g p; unfold gain; omega)
      rw [totConst,Int.zero_mul] at b
      exact b
    have mn := (numBounds l S.Mid).1
    have mid : num l S.Mid=1 := by omega
    have mark : num g (S.mark l)=1 := by omega
    have len : l.length=5 := by omega
    have all := S.everyColumn nd atoms n (by omega)
    have no : ¬S.edge l := by
      intro edge
      have z := absent len mark edge
      have v := S.neighbor hl atoms nd t len mark edge
      omega
    have b := S.loneCenter a hl atoms nd n mark all no
    exact fun v vn vp => Nat.le_trans (b v vn vp) (by decide)
  exact S.completeBound hl (by omega)

def RemainingAS := ∀ S : NS, S.AS → ∀ (l g : List Int), S.Complete l →
  (∀ z, z∈g ↔ S.Atom z) → g.Nodup → g.length=5 → 5≤l.length → S.Local l g

theorem reduceAS (localFacts : RemainingAS) : P20.ASBranch := by
  intro S five a
  obtain ⟨g,nd,n,e⟩ := five
  obtain ⟨l,hl⟩ := S.pfList
  exact S.weightedBound a hl e nd n (localFacts S a l g hl e nd n)

theorem reduceP20 (localFacts : RemainingAS) (non : P20.NonASBranch) : P20.Goal :=
  P20.reduction.mpr ⟨reduceAS localFacts,non⟩

end
end P20.NS
