module

public import P20.Rectangle.Complement.Base112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem unit112 (E : S.Two112 a b x y c p q k l e R T W r w)
    (ik : i<k) (eq : p+a=mult x i+mult c h)
    (pure : S.Single (mult c h) c)
    (hi : 0<i) (hh : 0<h) (slope : h-1=(k-i)*w) :
    w=1 ∧ k-i+1<k ∧ k-i+1+(k-i+1)≤l ∧ h=k-i+1 := by
  have f := E.f
  have := f.tall
  have := E.ww
  have := E.sum
  have pc := E.pc
  rw [show min e 2-1=1 by omega,nextMult,zeroMult,Int.zero_add] at pc
  have dx := predMult x hi
  obtain ⟨I,J,s,H,pt,xi,jl,hH⟩ := S.slice110 (S.flipRow108 f.toRect108)
    (i:=i-1) (v:=h) (S.via (E.hq.1.1.2 _ f.hi.1 f.hi.2.1) (by omega))
  have lim : h=H := by
    by_cases lt : h<H
    · have eq0 := f.eq
      have dy := S.diffMult f.hj.1 jl
      have u0 := S.diffMult f.hi.1 (show i≤k-1 by omega)
      have cc := S.diffMult f.hk.1 (show h+1≤H by omega)
      unfold Point108 at pt
      rw [nextMult] at pt cc
      exact (S.gap (S.via (S.add (S.add (S.diffMult f.hi.1 (show I≤k by omega)) dy)
        (S.add (S.add u0 f.hj.1) (S.add cc (S.mult_mem f.hx.1 s)))) (by omega))).elim
    omega
  subst H
  have gap : w≤(k-i)*w := by
    simpa using Nat.mul_le_mul_right w (show 1≤k-i by omega)
  rcases S.stack112 E pt (by omega) jl pure with u0|⟨lt,j0,_,mul⟩
  · omega
  have gt : k-i<I := by
    by_cases le : I≤k-i
    · have := Nat.mul_le_mul_right w le
      omega
    omega
  have u0 := Nat.succ_mul (k-i) w
  rw [show (k-i).succ=I by omega] at u0
  have w1 : w=1 := by omega
  rw [w1,Nat.mul_one] at mul
  omega

theorem copies112 (top : Point108 b y x 2 1 0 1 c) (n : Nat) :
    mult x n+mult y (n+n)=mult b n+mult c n := by
  simp only [Point108,nextMult,zeroMult] at top
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+(n+1)=n+n+1+1 by omega]
    simp only [nextMult]
    omega

end P20.NS
