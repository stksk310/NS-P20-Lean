module

public import P20.MissingColour.Fill107

@[expose] public section

namespace P20.NS
noncomputable section
variable (S : NS) {l g : List Int} {p i j z : Int}

def Packed (g : List Int) (p : Int) := ∀ i∈g, num g (S.Fill p i)=2

theorem packedOfAlien (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p)
    (a : S.Alien p) (b : S.Alien (S.F-p)) : S.Packed g p := by
  intro i mi
  have q := totLe (w:=fun _ => 2) (l:=g) (v:=fun j => num g (S.Fill (S.F-p) j))
    (fun _ m => S.fillLower t (S.reflect t.asym hp) b m)
  have r := totLe (w:=fun _ => 2) (l:=g.erase i) (v:=fun j => num g (S.Fill p j))
    (fun _ m => S.fillLower t hp a (List.mem_of_mem_erase m))
  have len := (List.perm_cons_erase mi).length_eq
  rw [List.length_cons,t.len] at len
  rw [totConst,t.len] at q
  rw [totConst] at r
  have f := S.fillUpper t nc hp
  unfold massF at f
  rw [totPerm (List.perm_cons_erase mi),totCons] at f
  have := S.fillLower t hp a mi
  omega

theorem monoAt (hz : S.Atom z) (e : S.Entry p i z)
    (no : ¬ ∃ j, S.Atom j ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p) :
    ∀ q j, S.Entry q j z → q=p ∨ q=S.F-p := by
  intro q j w
  have := S.sameColumn hz e w
  by_cases d : q=p ∨ q=S.F-p
  · exact d
  exact (no ⟨j,w.2.1,by omega,by rw [show p+i-j=q by omega];exact w.1,by omega⟩).elim

theorem alienMid (t : S.LargeAS l g) (hp : S.P p) (m : S.Mid p)
    (no : ¬ ∃ z∈g, S.mark l z) : S.Alien p := by
  intro i hi u
  obtain ⟨z,hz,s⟩ := u
  have e : S.Entry p i z := ⟨hp,hi,s⟩
  apply Classical.byContradiction
  intro n
  have h := S.monoAt hz e n
  apply no
  refine ⟨z,(t.atoms _).mpr hz,⟨p,i,m,e⟩,?_⟩
  apply numZero
  rintro q _ ⟨low,⟨j,w⟩|⟨j,w⟩⟩ <;> have := h _ _ w <;> unfold Low at low <;> unfold Mid at m <;> omega

theorem alienLow (t : S.LargeAS l g) (mp : p∈l) (low : S.Low p)
    (no : ¬ 1≤S.stamps l g p) {r} (eq : r=p ∨ r=S.F-p) : S.Alien r := by
  intro i hi u
  obtain ⟨z,hz,s⟩ := u
  have hr : S.P r := by
    rcases eq with h|h <;> rw [h]
    · exact (t.complete.2 _).mp mp
    exact S.reflect t.asym ((t.complete.2 _).mp mp)
  have e : S.Entry r i z := ⟨hr,hi,s⟩
  apply Classical.byContradiction
  intro n
  have h := S.monoAt hz e n
  have v : S.Counted p z := by
    refine ⟨low,?_⟩
    rcases eq with y|y
    · exact .inl ⟨i,y ▸ e⟩
    exact .inr ⟨i,y ▸ e⟩
  have only (q) (w : S.Counted q z) : q=p := by
    rcases w with ⟨b,⟨j,w⟩|⟨j,w⟩⟩ <;> have := h _ _ w <;> unfold Low at b low <;> omega
  have le : S.degree l z≤1 := numOne t.complete.1
    (fun _ _ _ _ x y => (only _ x).trans (only _ y).symm)
  have pos : 0<S.degree l z := (numPos t.complete.1).mpr ⟨p,mp,v⟩
  have c : ¬S.CenterAt z := by
    rintro ⟨q,j,m,w⟩
    have := h _ _ w
    unfold Low at low
    unfold Mid at m
    omega
  have good : 0<S.stamps l g p := (numPos t.nd).mpr ⟨z,(t.atoms _).mpr hz,v,by omega,c⟩
  omega
end
end P20.NS
