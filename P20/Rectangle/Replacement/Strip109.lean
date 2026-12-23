module

public import P20.Rectangle.Replacement.Cycle109

@[expose] public section

namespace P20.NS
variable (S : NS) {x y z p : Int} {n i j k l : Nat}

def Narrow109 (x y z p : Int) :=
  ∀ d, S.Atom d → S.Uses p d → d=x ∨ d=y ∨ d=z

theorem narrowWord109 {w} (e : S.Z p w) (f : S.Narrow109 x y z p) :
    Tri109 x y z p := by
  obtain ⟨a,rfl⟩ := e
  induction w with
  | nil => exact ⟨0,0,0,by simp [xyz109]⟩
  | cons h w ih =>
    have s := (List.forall_mem_cons.mp a)
    have b := S.sumMem w s.2
    have u := f h s.1 (by unfold Uses;rw [List.sum_cons];exact S.via b (by omega))
    have t := ih s.2 (fun d hd g => f _ hd (S.usesMore g (by simpa using s.1.1)))
    rw [List.sum_cons]
    apply triAdd109 _ t
    rcases u with rfl|rfl|rfl
    · exact ⟨1,0,0,by simp [xyz109]⟩
    · exact ⟨0,1,0,by simp [xyz109]⟩
    · exact ⟨0,0,1,by simp [xyz109]⟩

theorem narrowTri109 (m : S.mem p) (f : S.Narrow109 x y z p) :
    Tri109 x y z p := by
  obtain ⟨w,e⟩ := S.factor m
  exact S.narrowWord109 e f

theorem narrowSingle109 (hx : S.Atom x) (hy : S.Atom y) (hz : S.Atom z)
    (m : S.mem p) (f : S.Narrow109 x y z p) :
    ∃ i j n, p=xyz109 x y z i j n ∧ S.Single (mult z n) z := by
  obtain ⟨i,j,n,w⟩ := S.narrowTri109 m f
  obtain ⟨t,⟨I,J,e⟩,b⟩ := least (fun t => ∃ I J, p=xyz109 x y z I J t) n ⟨i,j,w⟩
  refine ⟨I,J,t,e,?_⟩
  intro d hd u
  apply Classical.byContradiction
  intro ne
  unfold xyz109 at e
  have rest : S.mem (p-mult z t) :=
    S.via (S.add (S.mult_mem hx.1 I) (S.mult_mem hy.1 J)) (by omega)
  have part := S.usesMore u rest
  have small : S.Narrow109 x y z (mult z t-d) := fun a ha v =>
    f _ ha (S.usesMore v (S.via (S.add rest hd.1) (by omega)))
  obtain ⟨i',j',t',w'⟩ := S.narrowTri109 u small
  unfold xyz109 at w'
  have lt : t'<t := by
    have := hd.2.1
    have := S.pos (S.mult_mem hx.1 i')
    have := S.pos (S.mult_mem hy.1 j')
    apply Nat.lt_of_not_ge
    intro ge
    have := S.pos (S.diffMult hz.1 ge)
    omega
  apply b t' lt
  rcases f d hd part with eq|eq|eq
  · exact ⟨I+i'+1,J+j',by simp only [xyz109,nextMult,mult_split];omega⟩
  · exact ⟨I+i',J+j'+1,by simp only [xyz109,nextMult,mult_split];omega⟩
  exact (ne eq).elim

structure Strip109 (x y z p : Int) (k l i j n : Nat) : Prop where
  eq : p=xyz109 x y z i j n
  sep : i=0 ∨ j=0
  nx : i<k
  ny : j<l
  pos : 0<n
  pure : S.Single (mult z n) z

theorem strip109 (hx : S.Atom x) (hy : S.Atom y) (hz : S.Atom z)
    (m : S.mem p) (f : S.Narrow109 x y z p) (e : S.Uses p z)
    (nx : z≠x) (ny : z≠y) (c : S.Critical x (k+1)) (d : S.Critical y (l+1))
    (sep : ¬S.Together p x y) (a : ¬S.mem (p-mult x k)) (b : ¬S.mem (p-mult y l)) :
    ∃ i j n, S.Strip109 x y z p k l i j n := by
  obtain ⟨i,j,n,w,h⟩ := S.narrowSingle109 hx hy hz m f
  have eq := w
  unfold xyz109 at w
  have v := S.mult_mem hz.1 n
  have ix : i<k := Nat.lt_of_not_ge (fun g => a (S.via
    (S.add (S.diffMult hx.1 g) (S.add (S.mult_mem hy.1 j) v)) (by omega)))
  have jy : j<l := Nat.lt_of_not_ge (fun g => b (S.via
    (S.add (S.diffMult hy.1 g) (S.add (S.mult_mem hx.1 i) v)) (by omega)))
  have r : i=0 ∨ j=0 := by
    apply Classical.byContradiction
    intro no
    have l0 := S.usesDiff hx (show 0<i by omega)
    have l1 := S.usesDiff hy (show 0<j by omega)
    simp only [Uses,zeroMult] at l0 l1
    exact sep (S.via (S.add (S.add l0 l1) v) (by omega))
  refine ⟨i,j,n,eq,r,ix,jy,?_,h⟩
  by_cases g : n=0
  · subst n
    rcases r with rfl|rfl
    · simp only [zeroMult,Int.zero_add,Int.add_zero] at w
      exact (ny (S.shortSingle d (show j<l+1 by omega) _ hz (w ▸ e))).elim
    simp only [zeroMult,Int.zero_add,Int.add_zero] at w
    exact (nx (S.shortSingle c (show i<k+1 by omega) _ hz (w ▸ e))).elim
  omega
end P20.NS
