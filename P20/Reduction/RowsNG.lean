module

public import P20.Counting.Columns
public import P20.Counting.Balance

@[expose] public section

namespace P20.NS
variable (S : NS) {p q a K : Int}

def Admissible (K : Int) := ∀ p, S.PF p → S.mem (K-p)

theorem gapLift (gap : ¬ S.mem a) : ∃ p, S.PF p ∧ S.mem (p-a) := by
  have ub : a ≤ S.F := Int.le_of_not_gt (fun h => gap (S.tail h))
  let R := fun i : Nat => ¬ S.mem (S.F-i) ∧ S.mem (S.F-i-a)
  have t : R (S.F-a).toNat := by
    unfold R
    rw [show S.F-↑(S.F-a).toNat=a by omega, Int.sub_self]
    exact ⟨gap,S.zero⟩
  obtain ⟨i,⟨g,d⟩,minimal⟩ := least R _ t
  refine ⟨_,⟨g,?_⟩,d⟩
  intro b hb pos
  by_cases u : S.F < S.F-i+b
  · exact S.tail u
  apply Classical.byContradiction
  intro no
  apply minimal (↑i-b).toNat (by omega)
  unfold R
  rw [show S.F-↑(↑i-b).toNat=S.F-i+b by omega,show S.F-i+b-a=S.F-i-a+b by omega]
  exact ⟨no,S.add d hb⟩

theorem allLast : S.AS ↔ ∀ b, S.Atom b → S.Admissible (b+S.F) := by
  constructor
  · intro h b hb p hp
    by_cases e : p=S.F
    · rw [e,show b+S.F-S.F=b by omega]; exact hb.1
    rw [show b+S.F-p=S.F-p+b by omega]
    exact (S.reflect h ⟨hp,e⟩).1.2 _ hb.1 hb.2.1
  intro rows x gap back
  obtain ⟨p,hp,d⟩ := S.gapLift gap
  by_cases e : p=x
  · exact e ▸ hp
  have z : p≠S.F := fun eq => back (eq ▸ d)
  have t : S.PF (S.F-p) := by
    refine (S.pfAtoms _).mpr ⟨S.excludes hp S.lastPF z,?_⟩
    intro b hb
    rw [show S.F-p+b=b+S.F-p by omega]
    exact rows b hb p hp
  have := S.pos d
  have r := t.2 _ d (by omega)
  rw [show S.F-p+(p-x)=S.F-x by omega] at r
  exact (back r).elim

theorem pickDivisor (h : S.mem a) (pos : 0<a) : ∃ c, S.Atom c ∧ S.Uses a c := by
  obtain ⟨w,hw,e⟩ := S.factor h
  cases w with
  | nil => simp at e; omega
  | cons c l =>
    have hc := hw c (by simp)
    exact ⟨c,hc,(S.fullSupport hc).mpr ⟨_,⟨hw,e⟩,by simp⟩⟩

structure PairNG (c k g : Int) : Prop where
  left : S.Atom c
  right : S.Atom k
  lt : c<k
  label : S.P g
  eq : S.F+c=g+k
  rows : S.Admissible (S.F+c)
  fail : ¬ S.Admissible (k+S.F)

theorem firstPair (ng : S.NG) (na : ¬ S.AS) : ∃ c k g, S.PairNG c k g := by
  let R := fun i : Nat => S.Atom i ∧ ¬ S.Admissible (i+S.F)
  have ex : ∃ i, R i := by
    apply Classical.byContradiction
    intro no
    apply na
    apply S.allLast.mpr
    intro b hb
    apply Classical.byContradiction
    intro bad
    have := hb.2.1
    exact no ⟨b.toNat,by unfold R; rw [show (b.toNat:Int)=b by omega]; exact ⟨hb,bad⟩⟩
  obtain ⟨j,hj⟩ := ex
  obtain ⟨i,⟨hi,bad⟩,first⟩ := least R j hj
  obtain ⟨g,hg,row⟩ := ng i hi
  have ne : g≠S.F := fun e => bad (e ▸ row)
  have ub := S.upper hg
  have m := row _ S.lastPF
  have pos := S.pos m
  have nz : (i:Int)+g-S.F≠0 := by
    intro e
    apply S.excludes hg S.lastPF ne
    rw [show S.F-g=i by omega]; exact hi.1
  obtain ⟨c,hc,d⟩ := S.pickDivisor m (by omega)
  unfold Uses at d
  have := S.pos d
  have cp := hc.2.1
  have r : S.Admissible (c+S.F) := by
    apply Classical.byContradiction
    intro no
    apply first c.toNat (by omega)
    unfold R
    rw [show (c.toNat:Int)=c by omega]
    exact ⟨hc,no⟩
  have t := r g hg
  have l := S.pos t
  have split := hi.2.2 _ _ d t (by omega)
  have nn : c+S.F-g≠0 := by omega
  refine ⟨c,i,g,hc,hi,by omega,⟨hg,ne⟩,by omega,?_,bad⟩
  rw [show S.F+c=i+g by omega]; exact row
end P20.NS
