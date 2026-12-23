module

public import P20.Rectangle.Flat.Connect113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

def val113 (g : List Int) (p i : Int) := tot g (S.weight113 p i)
def debt113 (g : List Int) (p i : Int) := max 0 (4-S.val113 g p i)
def deficit113 (g : List Int) (p : Int) := tot g (S.debt113 g p)
def surplus113 (g : List Int) (p : Int) := tot g (fun i => max 0 (S.val113 g p i-4))

def exclusive113 (p z : Int) := S.Atom z ∧
  (∃ q i, (q=p ∨ q=S.F-p) ∧ S.Entry q i z) ∧
  ∀ q i, S.Entry q i z → q=p ∨ q=S.F-p

theorem deficitBalance113 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) :
    S.surplus113 g p + S.surplus113 g (S.F-p) ≤
    S.deficit113 g p + S.deficit113 g (S.F-p) := by
  have eq (r) : S.surplus113 g r - S.deficit113 g r = S.total113 g r - 20 := by
    have len : tot g (fun _ => 4)=20 := by rw [totConst,t.len];decide
    unfold surplus113 deficit113 total113
    rw [←len,←totSub,←totSub]
    apply totEq
    intro i _
    dsimp only [debt113,val113]
    omega
  have := S.totalBound113 t nc hp
  have := eq p
  have := eq (S.F-p)
  omega

theorem debtSource113 (t : S.LargeAS l g) (hp : S.P p) (mi : i∈g)
    (d : 0<S.debt113 g p i) :
    ∃ z, S.exclusive113 p z ∧ S.Entry p i z ∧ S.debt113 g p i≤2 ∧
      (S.debt113 g p i=2 → ∀ q j, S.Entry q j z → q=p) := by
  have hi := (t.atoms _).mp mi
  have row := S.rowBound113 (g:=g) (p:=p) (i:=i)
  obtain ⟨pos,iff0⟩ := S.pureCriterion t.atoms t.nd hp mi
  unfold debt113 val113 at *
  have pure := iff0.mpr (by omega)
  have cost := S.pureBound113 t hp mi pure
  obtain ⟨z,hz,sz⟩ := pure
  have e : S.Entry p i z := ⟨hp,hi,sz⟩
  have mono : ∀ q j, S.Entry q j z → q=p ∨ q=S.F-p := by
    apply S.monoAt hz e
    rintro ⟨j,hj,ne,w,eq⟩
    have le : num g (S.Fill p i)≤1 := by
      have := S.fillBill113 g p i
      omega
    have use := S.atSingle hp.1 hi sz
    have ej := numUnique (q:=S.Fill p i) t.nd le ((t.atoms _).mpr hz)
      ((t.atoms _).mpr hj) (.inl use) (.inr ⟨⟨z,hz,sz⟩,ne,w,eq⟩)
    subst j
    exact w.1.1 use
  refine ⟨z,⟨hz,⟨p,i,.inl rfl,e⟩,mono⟩,e,by omega,?_⟩
  intro two q j e'
  have eq := S.sameColumn hz e e'
  have le : S.inp g (p+i)≤1 := by omega
  have := numUnique (q:=fun y => S.P (p+i-y)) t.nd le mi ((t.atoms _).mpr e'.2.1)
    (by simpa using hp) (by simpa [eq] using e'.1)
  omega

end
end P20.NS
