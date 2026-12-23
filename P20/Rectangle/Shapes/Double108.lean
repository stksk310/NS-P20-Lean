module

public import P20.Rectangle.Shapes.Positions108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d e m n R V T W i j I J h z H Z r v s w u U t B : Nat}

theorem threeDiff108 (hc : S.Atom c) (le : i+j≤k+l+m) :
    S.mem (mult c k+mult c l+mult c m-(mult c i+mult c j)) := by
  have := S.diffMult hc.1 le
  simpa only [mult_split] using this

theorem double108 (f : S.Stair108 a b x y c k l d e R V)
    (p : Point108 a x y i j r v c) (p' : Point108 a x y h z u U c)
    (q : Point108 b x y I J s w c) (q' : Point108 b x y H Z t B c)
    (x0 : h+1+I≤k+i+H) (y0 : z+e+J≤l+j+Z) (r0 : r<R) (s0 : t<s) :
    U+V+w<v+B := by
  apply Nat.lt_of_not_ge
  intro d0
  have d1 := S.diffMult f.hi.1 x0
  have d2 := S.diffMult f.hj.1 y0
  have d3 := S.threeDiff108 f.hk d0
  have d4 := S.usesDiff f.hx s0
  have d5 := S.diffMult f.ha.1 (Nat.le_of_lt r0)
  have eq := f.eq
  have low := f.low
  simp only [mult_split,nextMult,zeroMult] at d1 d2
  simp only [Point108,nextMult,zeroMult] at p p' q q' low
  unfold Uses at d4
  exact S.gap (S.via (S.add (S.add d1 d2) (S.add (S.add d3 d4)
    (S.add d5 (S.mult_mem f.ha.1 u)))) (by omega))

theorem thirdSigns108 (f : S.Interior108 a b x y c k l d m n R V T W i j I J)
    (p : Point108 a x y i j r v c) (p' : Point108 a x y h z u U c)
    (q : Point108 b x y I J s w c) (q' : Point108 b x y H Z t B c)
    (lo : i+m=k+1 ∧ j<J ∧ j+J>l ∧ j+J≤l+2)
    (hi : h+I≤k+2) (ih : i<h) (hk : h≤k) (z0 : 1≤z) (zj : z<j)
    (JZ : J<Z) (Zn : Z≤n) (H0 : 1≤H) (HI : H<I) :
    v<U ∧ B+U<w ∧ z=1 ∧ j+J=l+2 := by
  have A := f.left
  have G := f.right

  have hn := (S.endRange108 G.toRect108 G.dx).2
  have j0 := f.A.down
  have I0 := f.B.down
  have h0 := f.i0
  have I1 := f.I0
  have k0 := f.mx
  have J0 := f.J0
  have ar := S.stairOrder108 A p (by omega) h0 j0
  have bs := S.stairOrder108 G (pointRev108 q) (by omega) J0 I0
  have c0 := (S.stairCompare108 A G p q (by omega) h0 j0 (by omega) J0 I0).2.1 (by omega)
  have up := S.pointOrder108 A.toRect108 p' p (by omega) (by omega) ih zj
  have down := S.pointOrder108 G.toRect108 (pointRev108 q') (pointRev108 q)
    (by omega) (by omega) JZ HI
  have e0 := S.pointPressure108 (S.flipAxis108 A.toRect108)
    (pointRev108 p) (pointRev108 p') (pointRev108 q) (by omega) zj
  have ur : u<r := by omega
  have ts : s<t := by
    by_cases ht : t<s
    · have b0 := S.double108 A p p' q q' (by omega) (by omega) ar.1 ht
      have b1 := S.double108 G (pointRev108 q) (pointRev108 q') (pointRev108 p)
        (pointRev108 p') (by omega) (by omega) bs.1 ur
      omega
    omega
  have wg := S.pointPressure108 (S.flipAxis108 G.toRect108) q q' p' (by omega) HI ts (by omega)
  have d0 := S.pointPressure108 A.toRect108 p' p q (by omega) ih ur
  omega
end P20.NS
