module

public import P20.Rectangle.Steps.Box111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

def block111 (a x y c : Int) (u m n h : Nat) :=
  mult a u + mult x m + mult y n + mult c h

theorem sub111 (f : S.Frame a b x y c) {u' m' n' h'}
    (hu : u'≤u) (hm : m'≤m) (hn : n'≤n) (hh : h'≤h) :
    S.mem (block111 a x y c u m n h - block111 a x y c u' m' n' h') := by
  unfold block111
  exact S.via (S.add (S.add (S.diffMult f.ha.1 hu) (S.diffMult f.hi.1 hm))
    (S.add (S.diffMult f.hj.1 hn) (S.diffMult f.hk.1 hh))) (by omega)

theorem norm111 (f : S.Box111 a b x y c k i v)
    (hp : S.PF p) : ∃ u m n h, u≤1 ∧ p+b=block111 a x y c u m n h := by
  obtain ⟨u,m,n,h,w⟩ := S.extractaijk_ f.toFrame (hp.2 _ f.hx.1 f.hx.2.1) (S.noLoop hp _)
  simp only [word5,zeroMult,Int.add_zero] at w
  induction u using Nat.strongRecOn generalizing m n with
  | ind u ih =>
    by_cases le : u≤1
    · exact ⟨u,m,n,h,le,w⟩
    have aa := f.aa
    apply ih (u-2) (by omega) (m+1) (n+1+1)
    rw [show u=u-2+1+1 by omega,nextMult,nextMult] at w
    rw [nextMult x,nextMult y,nextMult y]
    omega

theorem border111 (f : S.Box111 a b x y c k i v)
    (hp : S.Outer108 a b x y k 3 p) :
    ¬ S.mem (p+b-mult x k) ∧ ¬ S.mem (p+b-mult y 3) ∧
    ¬ S.mem (p+b-(mult x i+y+y)) ∧ ¬ S.mem (p+b-(a+mult x (i-1)+c)) := by
  have := f.xc
  have := f.aa
  have := f.ac
  have := predMult x (show 0<i by have := f.width;have := f.kl;omega)
  obtain ⟨h0,x0,x1,y0,y1⟩ := hp
  refine ⟨fun u0 => S.excludes f.xb.1 h0.1 (by omega) (S.via u0 (by omega)),
    fun u0 => S.excludes f.yb.1 h0.1 (by omega) (S.via u0 (by omega)),
    fun u0 => S.excludes f.xa.1 h0.1 (by omega) (S.via u0 (by omega)),?_⟩
  intro u0
  apply S.excludes f.ya.1 h0.1 (by omega)
  simp only [nextMult,zeroMult]
  exact S.via u0 (by omega)

theorem bans111 (f : S.Box111 a b x y c k i v) (hp : S.PF p) :
    ¬ S.mem (p+b-(mult x i+c)) ∧ ¬ S.mem (p+b-mult c (v+1)) ∧
    ¬ S.mem (p+b-(a+y+y)) ∧ ¬ S.mem (p+b-(a+y+c)) := by
  have := f.xc
  have := f.cy
  have := f.aa
  have := f.ac
  have := f.width
  have ex := mult_split x i i
  have eq := show mult x k=mult x (i+i)+x by rw [f.width,nextMult]
  have xi := predMult x (show 0<i by have := f.kl;omega)
  refine ⟨fun u0 => hp.1 (S.via (S.add u0 f.hj.1) (by omega)),
    fun u0 => hp.1 (S.via (S.add u0 (S.add f.ha.1 f.hi.1)) (by omega)),
    fun u0 => hp.1 (S.via (S.add u0 (S.add (S.mult_mem f.hi.1 i) f.hi.1)) (by omega)),
    fun u0 => hp.1 (S.via (S.add u0 (S.add f.hx.1 f.hi.1)) (by omega))⟩

end P20.NS
