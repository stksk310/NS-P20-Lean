module

public import P20.Rectangle.Steps.Part111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem makeY111 (asym : S.AS) (t : S.Rise111 a b x y c k l d e i j R V T W v)
    (ne : e≤n) (nl : n<l) (lt : n+1<e+e) (wz : W<z) (vz : V+z<v) :
    S.PF (mult y n+mult c z-a) := by
  apply asym _ (S.noY111 t ne nl lt (by omega) vz)
  exact fun u0 => S.gapY111 t ne wz (S.via u0 (by omega))

theorem maxY111 (asym : S.AS) (t : S.Rise111 a b x y c k l d e i j R V T W v)
    (hk : i+1<k) (hj : 1<j) :
    v=V+W+2 ∧ (e=2 ∨ j=2) ∧ S.PF (mult y e+mult c (W+1)-a) := by
  have f := t.f
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have ix := t.ix
  have := t.jy
  have := f.tall
  obtain ⟨s,h,_,wh,cap,_⟩ := S.mid111 t hk hj
  have p0 := S.makeY111 asym t (n:=e) (z:=W+1) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  refine ⟨?_,?_,p0⟩
  · by_cases h0 : V+W+2<v
    · have p1 := S.makeY111 asym t (n:=e) (z:=W+1+1) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      apply (p1.1 _).elim
      rw [nextMult c (W+1)]
      exact S.via (p0.2 _ f.hk.1 f.hk.2.1) (by omega)
    omega
  by_cases h0 : e=2 ∨ j=2
  · exact h0
  have p1 := S.makeY111 asym t (n:=e+1) (z:=W+1) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  apply (p1.1 _).elim
  rw [nextMult y]
  exact S.via (p0.2 _ f.hj.1 f.hj.2.1) (by omega)

structure Tip111 (a b x y c p q : Int) (k l d i j R V T W v : Nat) : Prop
    extends S.Rise111 a b x y c k l d 2 i j R V T W v where
  cap : v=V+W+2
  hp : S.PF p
  hq : S.PF q
  sum : p+q=S.F
  pa : p+a=mult y 2+mult c (W+1)

theorem tipEq111 (t : S.Tip111 a b x y c p q k l d i j R V T W v) :
    p+c=mult x (d-1)+y+mult a (R-1) ∧
    q+a+mult a (R-1)=mult x k-a+c ∧ S.Uses (p+a) c ∧ S.Uses (p+x) c := by
  have f := t.f
  have := t.jy
  have := t.pa
  have := t.sum
  have := f.eq
  have low := f.low
  have high := t.high
  have top := t.top
  have dx := predMult x (show 0<d by have := f.wide;omega)
  have da := predMult a (S.mini111 t.toRise111).1
  have dc : mult c v=mult c (V+1)+mult c (W+1) := by
    rw [←mult_split,show v=V+1+(W+1) by have := t.cap;omega]
  rw [show j+1=l by omega] at top
  simp only [Point108,nextMult,zeroMult] at low high top dc
  simp only [nextMult,zeroMult] at *
  refine ⟨by omega,by omega,?_,?_⟩
  · exact S.via (S.add (S.add f.hj.1 f.hj.1) (S.mult_mem f.hk.1 W)) (by omega)
  exact S.via (S.add (S.add (S.mult_mem f.ha.1 R) (S.mult_mem f.hk.1 V))
    (S.mult_mem f.hk.1 W)) (by omega)

end P20.NS
