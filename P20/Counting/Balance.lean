module

public import P20.Counting.Orbit

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {g : List Int} {p h : Int}

def pureReturn (p h : Int) := ∃ z, S.Atom z ∧ S.Single (p+h) z
def pureRows (g : List Int) (p : Int) := num g (S.pureReturn p)
def excess (g : List Int) (p : Int) := tot g (fun h => max 0 (S.occ g (p+h)-2))
def holes (g : List Int) (p : Int) := tot g (fun h => S.inp g (p+h)-1)

theorem pureCriterion (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup) (hp : S.P p)
    (hh : h∈g) : 1≤S.occ g (p+h) ∧ (S.pureReturn p h ↔ S.occ g (p+h)=1) := by
  have ha := (atoms h).mp hh
  obtain ⟨z,hz,w⟩ := S.anyUse (hp.1.2 _ ha.1 ha.2.1)
    (by have u := S.pfPositive hp.1; have v := ha.2.1; omega)
  have pos : 0<S.occ g (p+h) := (numPos nd).mpr ⟨z,(atoms z).mpr hz,w⟩
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨b,_,one⟩
    have le : S.occ g (p+h)≤1 := numOne nd (fun x mx y my ux uy =>
      (one x ((atoms x).mp mx) ux).trans (one y ((atoms y).mp my) uy).symm)
    omega
  intro e
  exact ⟨z,hz,fun b hb u => numUnique (q:=S.Uses (p+h)) nd
    (by change S.occ g (p+h)≤1; omega) ((atoms b).mpr hb) ((atoms z).mpr hz) u w⟩

theorem rowBalance (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup) (hp : S.P p) :
    S.rowScore g p=2*S.pureRows g p-2*S.excess g p-S.holes g p := by
  unfold pureRows num excess holes rowScore
  rw [← totMul,← totMul,← totSub,← totSub]
  apply totEq
  intro h hh
  obtain ⟨pos,e⟩ := S.pureCriterion atoms nd hp hh
  simp only [score,e]
  by_cases b : S.occ g (p+h)=1
  · rw [hit b]; omega
  rw [miss b]; omega

theorem reflectionBalance (a : S.AS) (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup)
    (n : g.length=5) (hp : S.P p) :
    2*(S.pureRows g p+S.pureRows g (S.F-p)) =
    2*(S.excess g p+S.excess g (S.F-p))+S.holes g p+S.holes g (S.F-p) := by
  have b := S.orbitScore a n p
  rw [S.rowBalance atoms nd hp,S.rowBalance atoms nd (S.reflect a hp)] at b
  omega

def RegularPair (g : List Int) (p : Int) :=
  (∀ h∈g, S.occ g (p+h)=2 ∧ S.occ g (S.F-p+h)=2) ∧
  ∀ h∈g, ∀ z∈g, h≠z → (S.Uses (p+h) z ↔ ¬S.Uses (S.F-p+z) h)

theorem missingIff (a : S.AS) (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup)
    (n : g.length=5) (hp : S.P p) :
    S.Missing p ∧ S.Missing (S.F-p) ↔ S.RegularPair g p := by
  constructor
  · rintro ⟨u,v⟩
    refine ⟨?_,?_⟩
    · intro h hh
      have w := S.missingExact a atoms nd n (S.reflect a hp) v
        (by rw [show S.F-(S.F-p)=p by omega]; exact u) hh
      exact ⟨(S.missingExact a atoms nd n hp u v hh).1,w.1⟩
    intro h hh z hz ne
    have one := (S.missingExact a atoms nd n hp u v hh).2
    have no : ¬ S.P (p+h-z) := fun q => ne (numUnique (q:=fun t => S.P (p+h-t)) nd
      (by change S.inp g (p+h)≤1; omega) hh hz (by simpa using hp) q)
    rw [S.reflection a]
    simp [no]
  · intro r
    constructor
    · intro z hz h e
      have m := (atoms h).mpr e.2.1
      have s := (S.pureCriterion atoms nd hp m).2.mp ⟨z,hz,e.2.2⟩
      have := (r.1 h m).1
      omega
    intro z hz h e
    have m := (atoms h).mpr e.2.1
    have s := (S.pureCriterion atoms nd (S.reflect a hp) m).2.mp ⟨z,hz,e.2.2⟩
    have := (r.1 h m).2
    omega
end
end P20.NS
