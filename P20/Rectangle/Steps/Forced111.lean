module

public import P20.Rectangle.Steps.Cut111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem forced111 (asym : S.AS) (t : S.Step111 a b x y c k l e j R V T W v)
    (ne : e≤n) (nl : n<l) (lt : n+1<e+e) (wz : W<z) (vz : V+z<v) :
    S.PF (mult y n+mult c z-a) := by
  apply asym _ (S.right111 t ne nl lt (by omega) vz)
  exact fun u0 => S.left111 t ne wz (S.via u0 (by omega))

theorem last111 (asym : S.AS) (t : S.Step111 a b x y c k l e j R V T W v)
    (hk : 2<k) (hj : 1<j) :
    v=V+W+2 ∧ (e=2 ∨ j=2) ∧ S.PF (mult y e+mult c (W+1)-a) := by
  have f := t.f
  have := t.jy
  have := f.tall
  obtain ⟨s,h,_,wh,cap,_⟩ := S.center111 t hk hj
  have p0 := S.forced111 asym t (n:=e) (z:=W+1) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  refine ⟨?_,?_,p0⟩
  · by_cases h0 : V+W+2<v
    · have p1 := S.forced111 asym t (n:=e) (z:=W+1+1) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      apply (p1.1 _).elim
      rw [nextMult c (W+1)]
      exact S.via (p0.2 _ f.hk.1 f.hk.2.1) (by omega)
    omega
  by_cases h0 : e=2 ∨ j=2
  · exact h0
  have p1 := S.forced111 asym t (n:=e+1) (z:=W+1) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  apply (p1.1 _).elim
  rw [nextMult y]
  exact S.via (p0.2 _ f.hj.1 f.hj.2.1) (by omega)

end P20.NS
