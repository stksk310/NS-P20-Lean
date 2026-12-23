module

public import P20.Reduction.RingFive

@[expose] public section

namespace P20.NS
variable (S : NS) {p : Int} {x : Ix5 → Int}

theorem pickBoth {a b v} (ha : S.Atom a) (hb : S.Atom b) (t : S.Both a b v) :
    ∃ A B C D : Nat, 0<B ∧ 0<C ∧ v=mult a A+mult b B ∧ v=mult a C+mult b D ∧
      ((A=C ∧ B=D) ∨ (A=0 ∧ D=0)) := by
  obtain ⟨A,B,e⟩ := S.bothForm hb t
  have f : v=mult a A+mult b (B+1) := by rw [nextMult]; omega
  by_cases h : A=0
  · have s : S.Both b a v := by
      intro z hz
      rw [t z hz]; simp [or_comm]
    obtain ⟨D,C,g⟩ := S.bothForm ha s
    have k : v=mult a (C+1)+mult b D := by rw [nextMult]; omega
    by_cases w : D=0
    · exact ⟨A,B+1,C+1,D,by omega,by omega,f,k,.inr ⟨h,w⟩⟩
    · exact ⟨C+1,D,C+1,D,by omega,by omega,k,k,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨A,B+1,A,B+1,by omega,by omega,f,f,.inl ⟨rfl,rfl⟩⟩

theorem noPureNeighbors (t : S.RingFive x p) (i : Ix5) {a b : Nat}
    (h : p+x i=mult (x (i+1)) a) (k : p+x (i+2)=mult (x (i+1)) b) : False := by
  have hi := t.atom i
  have hj := t.atom (i+2)
  have d : x i≠x (i+2) := fun e => (by decide : ∀ i : Ix5, i≠i+2) i (t.distinct _ _ e)
  have u := hi.2.1
  have v := hj.2.1
  rcases Nat.le_total a b with l|l
  · have := hj.2.2 _ _ hi.1 (S.diffMult (t.atom (i+1)).1 l) (by omega)
    omega
  · have := hi.2.2 _ _ hj.1 (S.diffMult (t.atom (i+1)).1 l) (by omega)
    omega

theorem oddFive (D : Ix5 → Prop) (h : ∀ i, D i ↔ ¬ D (i+2)) : False := by
  have a : D 0 ↔ ¬D 2 := h 0
  have b : D 2 ↔ ¬D 4 := h 2
  have c : D 4 ↔ ¬D 1 := h 4
  have d : D 1 ↔ ¬D 3 := h 1
  have e : D 3 ↔ ¬D 0 := h 3
  grind

structure ChosenFive (x : Ix5 → Int) (p : Int) (l r : Ix5 → Nat) : Prop where
  row : RowFive x p l r
  lp : ∀ i, 0<l i
  rp : ∀ i, 0<r i

theorem mixedFive (t : S.RingFive x p) : ∃ l r, ChosenFive x p l r := by
  have h := fun i => S.pickBoth (t.atom _) (t.atom _) (t.rows i)
  obtain ⟨l,h⟩ := Classical.skolem.mp h
  obtain ⟨r,h⟩ := Classical.skolem.mp h
  obtain ⟨u,h⟩ := Classical.skolem.mp h
  obtain ⟨v,h⟩ := Classical.skolem.mp h
  have w : RowFive x p l r := fun i => (h i).2.2.1
  have z : RowFive x p u v := fun i => (h i).2.2.2.1
  have a : ∀ i, 0<r i := fun i => (h i).1
  have b : ∀ i, 0<u i := fun i => (h i).2.1
  rcases S.signRight t w a with fr|br
  · rcases S.signLeft t z b with fl|bl
    · have vv (i) : 0<v i := Nat.lt_trans (b _) (fl i)
      exact ⟨u,v,z,b,vv⟩
    exfalso
    apply oddFive (fun i => l i=0 ∧ v i=0)
    intro i
    constructor
    · rintro ⟨j,_⟩ ⟨_,k⟩
      have f := w i
      have g := z (i+2)
      rw [j,zeroMult,Int.zero_add] at f
      rw [k,zeroMult,Int.add_zero,(by decide : ∀ i : Ix5, i+2+4=i+1) i] at g
      exact S.noPureNeighbors t i f g
    · intro n
      rcases (h i).2.2.2.2 with e|e
      · have d := ((h (i+2)).2.2.2.2).resolve_right n
        have := fr i
        have := bl i
        omega
      · exact e
  · have ll (i) : 0<l i := by
      have d := Nat.lt_trans (a _) (br (i+3))
      rw [(by decide : ∀ i : Ix5, i+3+2=i) i] at d
      exact d
    exact ⟨l,r,w,ll,a⟩
end P20.NS
