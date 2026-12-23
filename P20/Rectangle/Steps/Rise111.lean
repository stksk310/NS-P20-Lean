module

public import P20.Rectangle.Steps.Route111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

structure Rise111 (a b x y c : Int) (k l d e i j R V T W v : Nat) : Prop where
  f : S.Stair108 a b x y c k l d e R V
  g : S.Stair108 b a y x c l k (j+1) k T W
  flat : S.Flat108 a x y d e
  cov : S.Cover108 b x y k l [(k,1),(1,j+1),(i+1,j)]
  ix : i+d=k+1
  jy : j+e=l+1
  high : Point108 a x y d 1 0 v c
  top : Point108 b y x (j+1) 1 0 v c

theorem mini111 (t : S.Rise111 a b x y c k l d e i j R V T W v) :
    0<R ∧ V<v ∧ S.Single (mult c v) c := by
  have f := t.f
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have ix := t.ix
  have h0 := S.stairOrder108 f t.high (by omega) f.wide f.tall
  exact ⟨h0.1,h0.2,(S.tipAxes108 f (S.endTip108 f.toRect108 f.dx)
    (by omega) (by have := f.ll;omega) t.high).2⟩

theorem mid111 (t : S.Rise111 a b x y c k l d e i j R V T W v)
    (hk : i+1<k) (hj : 1<j) :
    ∃ s h, Point108 b x y (i+1) j s h c ∧ W<h ∧ V+h<v ∧ 0<s := by
  have f := t.f
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have ix := t.ix
  have g := t.g
  have := t.jy
  have := f.tall
  have tip : S.Tip108 b x y (i+1) j := by
    apply S.forcedTip108 f.hi f.hj
    · rw [t.cov (i+1) j (by omega) (by omega) (by omega) (by omega)]
      simp
    · rw [t.cov (i+1-1) j (by omega) (by omega) (by omega) (by omega)]
      simp;omega
    rw [t.cov (i+1) (j-1) (by omega) (by omega) (by omega) (by omega)]
    simp;omega
  obtain ⟨s,h,w⟩ := S.tipWord108 (S.flipRow108 f.toRect108) tip (by omega) (by omega)
  have ht := S.stairOrder108 g (pointRev108 w) (by omega) hj hk
  have cap := (S.stairCompare108 f g t.high w (by omega) f.wide f.tall
    (by omega) hj hk).1 (by omega)
  have := S.pointOrder108 g.toRect108 t.top (pointRev108 w) (by omega)
    (by omega) (by omega) (by omega)
  exact ⟨s,h,w,ht.2,cap,by omega⟩

end P20.NS
