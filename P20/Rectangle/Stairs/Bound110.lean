module

public import P20.Rectangle.Stairs.Rim110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem boundA110 (f : S.Mix109 a b x y c k l u v) (sum : p+q=S.F)
    (hq : S.P q) (sm : 0<m) (lt : m<M) (mk : M≤k) (ml : M≤l)
    (top : S.Strip109 x y a (p+b) k l 0 0 (M*(u+1)))
    (ax : S.Strip109 x y c (q+a) k l I J (M*(v+1)))
    (kx : I+M=k) (ly : J+M=l)
    (r : S.Strip109 x y a (q+b) k l i 0 (m*(u+1)))
    (s : S.Strip109 x y c (p+a) k l 0 j (m*(v+1)))
    (ei : i+m=k) (ej : j+m=l)
    (g : S.Lane109 x y b (p+c) k l) (t : S.Lane109 x y b (q+c) k l) :
    m=2 ∧ v=0 ∧ 4≤M ∧ l=M := by
  obtain ⟨D,E,H,w0⟩ := g
  obtain ⟨D',E',H',w1⟩ := t
  have pair := S.mixPair109 f
  have rev : q+p=S.F := by omega
  have a0 := S.third109 f.hi f.hj f.hx f.ha f.hk pair.1 pair.2 sum w0 r ax
  have a1 := S.third109 f.hi f.hj f.hx f.ha f.hk pair.1 pair.2 rev w1 top s
  have e0 : E=0 := by omega
  have e1 : D'=0 := by omega
  subst E D'
  have flip := S.mixAxis109 f
  have tip := S.tipA109 f sum w0 ax
  unfold TipAxis109 at tip
  have j0 : J=0 := by omega
  subst J
  have big := S.rimA110 f sum w0 ax kx
  have small := S.rimA110 flip rev (S.stripFlip109 w1) (S.stripFlip109 s) ej
  have num := reverse110 (S.compare110 f sum big small pair.2 (S.both110 f).2 (by omega) sm (by omega))
  have fin : m=2 ∧ v+1=1 ∧ 4≤M := by
    apply number110 sm lt num
    intro z0 gt
    subst m
    exact S.oneProfile110 flip.toFrame flip.ycrit hq rev (S.mixPair109 flip).2 small big gt
      (S.stripFlip109 r) (S.stripFlip109 s)
  omega

theorem boundC110 (f : S.Mix109 a b x y c k l u v) (sum : p+q=S.F)
    (hp : S.P p) (sm : 0<m) (lt : m<M) (mk : M≤k) (ml : M≤l)
    (top : S.Strip109 x y c (p+b) k l 0 0 (M*(v+1)+1))
    (ax : S.Strip109 x y a (q+c) k l I J (M*(u+1)-1))
    (kx : I+M=k) (ly : J+M=l)
    (r : S.Strip109 x y c (q+b) k l i 0 (m*(v+1)+1))
    (s : S.Strip109 x y a (p+c) k l 0 j (m*(u+1)-1))
    (ei : i+m=k) (ej : j+m=l)
    (g : S.Lane109 x y b (p+a) k l) (t : S.Lane109 x y b (q+a) k l) :
    m=2 ∧ u=0 ∧ 4≤M ∧ l=M := by
  obtain ⟨D,E,H,w0⟩ := g
  obtain ⟨D',E',H',w1⟩ := t
  have pair := S.mixPair109 f
  have rev : q+p=S.F := by omega
  have a0 := S.third109 f.hi f.hj f.hx f.hk f.ha pair.2 pair.1 sum w0 r ax
  have a1 := S.third109 f.hi f.hj f.hx f.hk f.ha pair.2 pair.1 rev w1 top s
  have e0 : E=0 := by omega
  have e1 : D'=0 := by omega
  subst E D'
  have flip := S.mixAxis109 f
  have tip := S.tipC109 f sum w0 r
  have tip' := S.tipC109 f rev w1 top
  unfold TipAxis109 at tip tip'
  have kl := f.kl
  have ll := f.ll
  have lm : l=M := by
    by_cases eq : l=M
    · exact eq
    have pw := w0.eq
    have qw := w1.eq
    have pb := top.eq
    simp only [show D=0 by omega,xyz109,zeroMult,Int.zero_add,Int.add_zero] at pw qw pb
    exact (S.noSmall110 (S.turn109 f.toFrame) f.ycrit hp sum pair.1 pw qw
      (by omega) (i:=0) (by rw [zeroMult,Int.zero_add];exact pb) (by omega)
      (S.stripTail109 ax f.hi f.hj f.ha).1).elim
  have small := S.rimC110 f sum w0 r ei
  have big := S.rimC110 flip rev (S.stripFlip109 w1) (S.stripFlip109 top) (m:=M) (by omega)
  have both := (S.both110 f).1
  have num := S.compare110 f sum small big pair.1 both sm (by omega) (by omega)
  have fin : m=2 ∧ u+1=1 ∧ 4≤M := by
    apply number110 sm lt num
    intro z0 gt
    subst m
    exact S.oneProfile110 (S.turn109 f.toFrame) f.ycrit hp sum pair.1 small big gt top ax
  omega
end P20.NS
