module

public import P20.Rectangle.Replacement.Endpoint109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem tipA109 (f : S.Mix109 a b x y c k l u v) (sum : p+q=S.F)
    (t : S.Strip109 x y b (p+c) k l i j n)
    (r : S.Strip109 x y c (q+a) k l I J N) : TipAxis109 k l (i+I) (j+J) := by
  have h0 := t.eq
  have h1 := r.eq
  unfold xyz109 at h0 h1
  have h2 := predMult c r.pos
  exact S.pureTip109 f (by rw [mult_split x,mult_split y];omega) t.pure
    (S.belowSingle (S.diffMult f.hk.1 (show N-1≤N by omega)) r.pure)

theorem tipC109 (f : S.Mix109 a b x y c k l u v) (sum : p+q=S.F)
    (t : S.Strip109 x y b (p+a) k l i j n)
    (r : S.Strip109 x y c (q+b) k l I J N) : TipAxis109 k l (i+I) (j+J) := by
  have h0 := t.eq
  have h1 := r.eq
  unfold xyz109 at h0 h1
  have h2 := predMult b t.pos
  exact S.pureTip109 f (by rw [mult_split x,mult_split y];omega)
    (S.belowSingle (S.diffMult f.hx.1 (show n-1≤n by omega)) t.pure) r.pure

theorem midTip109 {m} (f : S.Mix109 a b x y c k l u v) (sum : p+p=S.F)
    (s : S.Link109 x y a c b p p k l u v 0 m ∨ S.Link109 x y c a b p p k l v u 1 m)
    (lt : m<min k l) : m=1 := by
  have h0 := S.mixPair109 f
  rcases s with ⟨i,j,I,J,_,h1,h2,r,t,d0,e0,H,g⟩|⟨i,j,I,J,_,h1,h2,r,t,d0,e0,H,g⟩
  · have s0 := S.third109 f.hi f.hj f.hx f.ha f.hk h0.1 h0.2 sum g r t
    have s1 := S.tipA109 f sum g t
    have := r.sep
    have := t.sep
    unfold TipAxis109 at s1
    omega
  have s0 := S.third109 f.hi f.hj f.hx f.hk f.ha h0.2 h0.1 sum g r t
  have s1 := S.tipC109 f sum g r
  have := r.sep
  have := t.sep
  unfold TipAxis109 at s1
  omega
end P20.NS
