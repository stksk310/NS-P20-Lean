module

public import P20.Rectangle.Shapes.Threshold108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d e R V T W i j r v s w t z u U : Nat}

theorem fourSigns108 (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k l k T W)
    (h : Point108 a x y d 1 r v c)
    (p : Point108 b x y (i+1) j s w c)
    (q : Point108 b x y i (j+1) t z c)
    (b0 : Point108 b x y 1 l u U c)
    (hi : 1<i) (hj : 1<j) (ik : i+1<k) (jl : j+1<l)
    (ex : i+d=k+1) (ey : j+e=l+1) :
    i+1<d ∧ r<R ∧ s<T ∧ u<T ∧ w+v<z ∧ (u<t ∨ U+v<z) := by
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := f.tall
  have c0 := S.stairCompare108 f g h p hd f.wide he (by omega) hj ik
  have ar := S.stairOrder108 f h hd f.wide he
  have bs := S.stairOrder108 g (pointRev108 p) (by omega) hj ik
  have bu := S.stairOrder108 g (pointRev108 b0) (by omega) (by omega) (by omega)
  have G := S.flipRow108 f.toRect108
  have a0 := S.pointOrder108 G p q (by omega) (by omega) (by omega) (by omega)
  have a1 := S.pointPressure108 G p q h hd (by omega)
  have a2 := S.pointPressure108 g.toRect108 (pointRev108 q) (pointRev108 p)
    (pointRev108 h) (by omega) (by omega)
  have a3 := S.pointOrder108 G q b0 (by omega) (by omega) hi jl
  have a4 := S.pointPressure108 G q b0 h hd hi
  omega

theorem fourArithmetic108 (f : S.Rect108 a b x y c k l)
    (h : Point108 a x y d 1 r v c) (h' : Point108 a x y 1 e R V c)
    (p : Point108 b x y (i+1) j s w c)
    (q : Point108 b x y i (j+1) t z c)
    (b0 : Point108 b x y 1 l u U c)
    (b1 : Point108 b x y k 1 T W c)
    (hj : 1<j) (jl : j+1<l) (ex : i+d=k+1) (ey : j+e=l+1)
    (sign : i+1<d ∧ r<R ∧ s<T ∧ u<T ∧ w+v<z ∧ (u<t ∨ U+v<z)) : False := by
  have eq := f.eq
  have hx := mult_split x i d
  have hy := mult_split y j e
  rw [ex,nextMult] at hx
  rw [ey,nextMult] at hy
  have am := S.usesDiff f.ha sign.2.1
  unfold Uses at am
  simp only [Point108,nextMult,zeroMult] at h h' p q b0 b1
  rcases sign.2.2.2.2.2 with pos|pos
  · have cx := S.diffMult f.hk.1 (show w+v≤z by omega)
    rw [mult_split] at cx
    have cy := S.diffMult f.hj.1 (show 2≤j by omega)
    rw [show (2:Nat)=1+1 by decide,nextMult,nextMult,zeroMult] at cy
    have b2 := S.diffMult f.hx.1 (show s≤T by omega)
    have rest := S.add (S.add (S.mult_mem f.hi.1 d) cy)
      (S.add am (S.add (S.add b2 (S.mult_mem f.hx.1 t))
        (S.add cx (S.add (S.mult_mem f.hk.1 W) (S.mult_mem f.hk.1 V)))))
    exact S.gap (S.via rest (by omega))
  · have cx := S.diffMult f.hk.1 (show U+v≤z by omega)
    rw [mult_split] at cx
    have cy := S.diffMult f.hj.1 (show 2≤l by omega)
    rw [show (2:Nat)=1+1 by decide,nextMult,nextMult,zeroMult] at cy
    have b2 := S.diffMult f.hx.1 (show u≤T by omega)
    have rest := S.add (S.add (S.diffMult f.hi.1 (show i≤d by omega)) cy)
      (S.add am (S.add (S.add b2 (S.mult_mem f.hx.1 t))
        (S.add cx (S.add (S.mult_mem f.hk.1 W) (S.mult_mem f.hk.1 V)))))
    exact S.gap (S.via rest (by omega))
end P20.NS
