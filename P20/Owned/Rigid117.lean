module

public import P20.ThreeInput.One114
public import P20.Rectangle.Flat.Orbit113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z : Int}

/-- A row sitting in a column that holds only the colour of `p` fills at most one atom. -/
theorem lonely117 (t : S.LargeAS l g) (e : S.Entry p i z)
    (ex : ∀ q j, S.Entry q j z → q=p ∨ q=S.F-p) :
    num g (S.Fill p i) ≤ 1 := by
  have key : ∀ j∈g, S.Fill p i j → j=z := by
    intro j mj f
    have hj := (t.atoms j).mp mj
    rcases f with u|⟨_,ne,hq,nq⟩
    · exact e.2.2 j hj u
    have e' : S.Entry (p+i-j) j z :=
      ⟨hq,hj,by rw [show p+i-j+j=p+i by omega]; exact e.2.2⟩
    rcases ex _ _ e' with h|h
    · exact absurd (by omega : i=j) ne
    · exact absurd h nq
  exact numOne t.nd (fun a ma b mb fa fb => (key a ma fa).trans (key b mb fb).symm)

theorem exclusiveFlip117 (z : Int) : S.exclusive113 (S.F-p) z ↔ S.exclusive113 p z := by
  have e : S.F-(S.F-p)=p := by omega
  unfold exclusive113
  rw [e]
  constructor
  · rintro ⟨a,⟨q,i,o,f⟩,w⟩
    exact ⟨a,⟨q,i,o.symm,f⟩,fun q j f => (w q j f).symm⟩
  · rintro ⟨a,⟨q,i,o,f⟩,w⟩
    exact ⟨a,⟨q,i,o.symm,f⟩,fun q j f => (w q j f).symm⟩

/-- An exclusive column destroys the packed pair. -/
theorem notPacked117 (t : S.LargeAS l g) (x : S.exclusive113 p z) :
    ¬ (S.Packed g p ∧ S.Packed g (S.F-p)) := by
  rintro ⟨a,b⟩
  obtain ⟨_,⟨q,i,o,e⟩,w⟩ := x
  have mi : i∈g := (t.atoms i).mpr e.2.1
  rcases o with o|o
  · rw [o] at e
    have := a i mi
    have := S.lonely117 t e w
    omega
  · rw [o] at e
    have w' : ∀ q j, S.Entry q j z → q=S.F-p ∨ q=S.F-(S.F-p) := by
      intro q j f
      rw [show S.F-(S.F-p)=p by omega]
      exact (w q j f).symm
    have := b i mi
    have := S.lonely117 t e w'
    omega

/-- Without an exclusive column every pure return of `p` has a foreign partner. -/
theorem alien117 (hp : S.P p)
    (no : ∀ z, ¬ S.exclusive113 p z) : S.Alien p := by
  rintro i hi ⟨z,hz,s⟩
  apply Classical.byContradiction
  intro h
  apply no z
  have e : S.Entry p i z := ⟨hp,hi,s⟩
  refine ⟨hz,⟨p,i,.inl rfl,e⟩,?_⟩
  intro q j f
  have eq := S.sameColumn hz e f
  by_cases d : i=j
  · left; omega
  right
  apply Classical.byContradiction
  intro nq
  exact h ⟨j,f.2.1,d,by rw [show p+i-j=q by omega]; exact f.1,by omega⟩

/-- Equality case of the orbit count: a complementary packed pair is exactly a colour
    with no exclusive column. -/
theorem rigid117 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) :
    (S.Packed g p ∧ S.Packed g (S.F-p)) ↔ num g (S.exclusive113 p) = 0 := by
  constructor
  · intro k
    apply numZero
    intro z _ x
    exact S.notPacked117 t x k
  intro n
  have no : ∀ z, ¬ S.exclusive113 p z := by
    intro z x
    have := (numPos t.nd).mpr ⟨z,(t.atoms z).mpr x.1,x⟩
    omega
  have no' : ∀ z, ¬ S.exclusive113 (S.F-p) z :=
    fun z x => no z ((S.exclusiveFlip117 z).mp x)
  have hq := S.reflect t.asym hp
  have a := S.alien117 hp no
  have b := S.alien117 hq no'
  refine ⟨S.packedOfAlien t nc hp a b,S.packedOfAlien t nc hq b ?_⟩
  rw [show S.F-(S.F-p)=p by omega]
  exact a

theorem surplusNonneg117 (g : List Int) (p : Int) : 0 ≤ S.surplus113 g p := by
  unfold surplus113
  have := totLe (l:=g) (w:=fun _ => (0:Int)) (v:=fun i => max 0 (S.val113 g p i-4))
    (fun _ _ => Int.le_max_left _ _)
  rw [totConst] at this
  omega

/-- In the rigid case both rows of the orbit are flat: every row has value at most four. -/
theorem flat117 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p)
    (n : num g (S.exclusive113 p) = 0) :
    S.surplus113 g p = 0 ∧ S.surplus113 g (S.F-p) = 0 := by
  have o := S.orbit113 t nc hp
  rw [n] at o
  have a := S.surplusNonneg117 g p
  have b := S.surplusNonneg117 g (S.F-p)
  by_cases e : p=S.F-p
  · rw [if_pos e] at o
    refine ⟨by omega,?_⟩
    rw [← e]; omega
  rw [if_neg e] at o
  omega

/-- Every non-high colour owns an exclusive column. -/
def Owned117 (l g : List Int) := ∀ p∈l, p+p≤S.F → 0 < num g (S.exclusive113 p)

theorem unpackIff117 (t : S.LargeAS l g) (nc : S.NoCross) :
    (∀ p∈l, p+p≤S.F → S.Packed g p → S.Packed g (S.F-p) → False) ↔ S.Owned117 l g := by
  constructor
  · intro u p mp le
    have hp := (t.complete.2 _).mp mp
    have := numBounds g (S.exclusive113 p)
    apply Classical.byContradiction
    intro h
    obtain ⟨a,b⟩ := (S.rigid117 t nc hp).mpr (by omega)
    exact u p mp le a b
  intro o p mp le a b
  have := (S.rigid117 t nc ((t.complete.2 _).mp mp)).mp ⟨a,b⟩
  have := o p mp le
  omega

/-- `Remaining107` with the packed-pair field replaced by the ownership of exclusive columns. -/
structure Remaining117 (l g : List Int) : Prop where
  cross : S.NoCross
  two : S.TwoInputs g
  twice : ∀ p∈l, S.Low p → 2≤S.seen g p
  own : S.Owned117 l g
  nn : ∀ p∈l, ∀ q∈l, S.NNEnd l g p → S.NNEnd l g q → p=q
  mn : l.length=5 → num g (S.mark l)=1 → num g S.CenterAt=2 → S.edge l →
    ∀ p∈l, S.Low p → ¬S.Thin l g p

theorem remainingIff117 (t : S.LargeAS l g) :
    S.Remaining117 l g ↔ S.Remaining107 l g := by
  constructor
  · intro h
    exact ⟨h.cross,h.two,h.twice,(S.unpackIff117 t h.cross).mpr h.own,h.nn,h.mn⟩
  intro h
  exact ⟨h.cross,h.two,h.twice,(S.unpackIff117 t h.cross).mp h.unpack,h.nn,h.mn⟩

def AfterTwo117 := ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g →
  S.NoCross → S.TwoInputs g → S.Remaining117 l g

theorem afterTwoIff117 : AfterTwo117 ↔ AfterTwo113 := by
  constructor
  · intro h S l g t v nc two
    exact (S.remainingIff117 t).mp (h S l g t v nc two)
  intro h S l g t v nc two
  exact (S.remainingIff117 t).mpr (h S l g t v nc two)

theorem reduce117 (u : LastCase114) (w : AfterTwo117)
    (a : AlignedVisible107) (e : ExchangeCase) : P20.Goal :=
  reduce114 u (afterTwoIff117.mp w) a e

end
end P20.NS
