module

public import P20.Rectangle.Flat.Room113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem largeRow113 (t : S.LargeAS l g) (hz : S.Atom z)
    (e : S.Entry p i z) (n : S.inp g (p+i)=3) : 5≤S.val113 g p i := by
  have := S.pureBound113 t e.1 ((t.atoms _).mpr e.2.1) ⟨z,hz,e.2.2⟩
  unfold val113;omega

theorem smallRow113 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (hz : S.Atom z) (e : S.Entry p i z) (n : S.inp g (p+i)=3)
    (mj : j∈g) (ne : i≠j) : S.occ g (S.F-p+j)≤3 := by
  have a := S.room113 t vis nc hz e n
  have b := S.orbit113 t nc e.1
  have mi := (t.atoms _).mpr e.2.1
  have c := S.largeRow113 t hz e n
  have w : 2*S.occ g (S.F-p+j) ≤ S.val113 g (S.F-p) j := S.rowBound113
  split at b
  next h =>
    have := S.surplusTwo113 (p:=p) t.nd mi mj ne
    rw [←h] at w ⊢
    omega
  have := S.surplusOne113 (p:=p) mi
  have := S.surplusOne113 (p:=S.F-p) mj
  omega

theorem singleWide113 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (hz : S.Atom z) (e : S.Entry p i z) (f : S.Entry q j z)
    (n : S.inp g (p+i)=3) (ne : i≠j) {a b : Int}
    (ma : a∈g) (mb : b∈g) (ia : i≠a) (jb : j≠b) (ja : j≠a) (ib : i≠b)
    (x : 3≤S.occ g (S.F-p+a)) (y : 3≤S.occ g (S.F-q+b)) : False := by
  have eq := S.sameColumn hz e f
  have m : S.inp g (q+j)=3 := by rw [←eq];exact n
  by_cases co : q=S.F-p
  · have r := S.room113 t vis nc hz e n
    have u := S.orbit113 t nc e.1
    have hp := S.largeRow113 t hz e n
    have hq := S.largeRow113 t hz f m
    have ax : 6≤S.val113 g (S.F-p) a := by
      have := S.rowBound113 (p:=S.F-p) (i:=a) (g:=g)
      unfold val113;omega
    have by0 : 6≤S.val113 g (S.F-q) b := by
      have := S.rowBound113 (p:=S.F-q) (i:=b) (g:=g)
      unfold val113;omega
    rw [show S.F-q=p by omega] at by0
    rw [←co] at ax
    have := S.surplusTwo113 (p:=p) t.nd ((t.atoms _).mpr e.2.1) mb ib
    have := S.surplusTwo113 (p:=q) t.nd ((t.atoms _).mpr f.2.1) ma ja
    rw [if_neg (show p≠S.F-p by omega),←co] at u
    omega
  obtain ⟨A,B,hA,hB,AB⟩ := S.needTwo113 t nc hz e n ma ia x
  obtain ⟨C,D,hC,hD,CD⟩ := S.needTwo113 t nc hz f m mb jb y
  exact S.six113 t vis nc ⟨hz,p,i,e,n⟩ (by omega) co hA hB hC hD AB CD

end
end P20.NS
