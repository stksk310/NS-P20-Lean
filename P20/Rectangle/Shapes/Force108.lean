module

public import P20.Rectangle.Shapes.Double108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d m n R V T W i j I J : Nat}

theorem forced108 (asym : S.AS)
    (f : S.Interior108 a b x y c k l d m n R V T W i j I J) :
    i+1=d ∧ I+1=m ∧ n=l ∧ i+I=k ∧ j+J=l+2 ∧
      S.P (mult x i+mult y (j-1)-a) ∧ S.P (mult x I+mult y (J-1)-b) ∧
      ∃ t B, Point108 b x y 1 l t B c ∧ 0<t ∧ t<T ∧ V<B := by
  have A := f.left
  have G := f.right
  have hd := (S.endRange108 A.toRect108 A.dx).2
  have hn := (S.endRange108 G.toRect108 G.dx).2
  have j0 := f.A.down
  have I0 := f.B.down
  have i1 := f.i0
  have I1 := f.I0
  have k0 := f.mx
  have J0 := f.J0
  have J1 := f.J1
  have j1 := f.j0
  have pos := S.location108 asym f
  obtain ⟨h,z,st,ih,hh,z0⟩ := S.advance108 A f.A j1
  obtain ⟨Z,H,sb,JZ,ZZ,H0⟩ := S.advance108 G f.B I1
  have zj := st.down
  have HI := sb.down
  have hI := S.thirdPosition108 asym f st ih hh
  obtain ⟨r,v,p⟩ := S.tipWord108 A.toRect108 f.A.tip (by omega) (by omega)
  obtain ⟨s,w,q⟩ := S.tipWord108 G.toRect108 f.B.tip (by omega) (by omega)
  obtain ⟨u,U,p'⟩ := S.tipWord108 A.toRect108 st.tip (by omega) (by omega)
  obtain ⟨t,B,q'⟩ := S.tipWord108 G.toRect108 sb.tip (by omega) (by omega)
  have signs := S.thirdSigns108 f p p' (pointRev108 q) (pointRev108 q') pos hI ih
    (by omega) z0 zj JZ ZZ H0 HI
  have : z=1 := signs.2.2.1
  subst z
  have dh : d=h := by
    have w0 := st.tip.1
    have : ¬h<d := fun r => A.dx.2 h r (by simpa [Touch108] using w0)
    omega
  have no : ¬S.Touch108 a x y i (j-1) := fun h0 => by
    have := f.A.tip.2 i (j-1) (by omega) (by omega) h0
    omega
  have no' : ¬S.Touch108 b x y (m-1) (J-1) := fun h0 => by
    have := f.B.first _ _ (by omega) (S.swapTouch108 h0)
    omega
  obtain ⟨hp,hq,_,_,r0,_⟩ := (S.turn108 asym A.toRect108 (I:=m-1) (J:=J-1)
    (by omega) (by omega) no).resolve_left no'
  have := st.first _ _ (by omega) r0
  have dx : i+1=d := by omega
  have top : S.Touch108 a x y d 1 := by simpa [Touch108] using A.dx.1
  have left : k<d+I := Nat.lt_of_not_ge (fun e =>
    S.rectAvoid108 A.toRect108 top (S.swapTouch108 f.B.tip.1) e (by omega))
  have Zl : Z=l := by
    by_cases e : Z=l
    · exact e
    exact (S.rectAvoid108 A.toRect108 top (S.swapTouch108 sb.tip.1) (by omega) (by omega)).elim
  have h1 : H=1 := by
    have x0 : S.Touch108 b y x n 1 := by simpa [Touch108] using G.dx.1
    have := sb.tip.2 n 1 (by omega) H0 x0
    omega
  subst H
  subst Z
  have c0 := S.stairOrder108 G q' (by omega) (by omega) (by omega)
  have c1 := S.pointOrder108 G.toRect108 q' q (by omega) (by omega) (by omega) I1
  have c2 := S.pointOrder108 A.toRect108 p' p (by omega) (by omega) ih j1
  have c3 := S.orient108 A.toRect108 p' A.low (pointRev108 G.low) (pointRev108 q')
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have c4 := S.stairOrder108 A p' (by omega) (by omega) (by omega)
  exact ⟨dx,by omega,by omega,by omega,by omega,hp,
    by rw [show I=m-1 by omega];exact hq,t,B,pointRev108 q',by omega,c0.1,by omega⟩
end P20.NS
