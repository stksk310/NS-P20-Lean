module

public import P20.Rectangle.Steps.Forced111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem cap111 (hp : S.PF p) (hq : S.PF q) (w : S.mem (p-q)) : p=q := by
  by_cases e0 : p=q
  · exact e0
  exact (S.excludes hq hp (Ne.symm e0) w).elim

theorem rev111 (sum : p+q=S.F) (u0 : S.Uses (p+a) b) :
    ¬ S.Uses (q+b) a := by
  intro w
  unfold Uses at *
  exact S.gap (S.via (S.add w u0) (by omega))

theorem ax111 (f : S.Rect108 a b x y c k l) (hp : S.PF p)
    (eq : p+b=mult x i) : i=k := by
  have nd := f.nd
  simp at nd
  by_cases lt : i<k
  · have use := hp.2 _ f.hi.1 f.hi.2.1
    have := S.shortSingle f.xcrit (show i+1<k+1 by omega) b f.hx
      (by unfold Uses;rw [nextMult];exact S.via use (by omega))
    omega
  have := S.cap111 hp f.xb.1 (S.via (S.diffMult f.hi.1 (show k≤i by omega)) (by omega))
  by_cases h : k<i
  · have := strictMult f.hi.2.1 h;omega
  omega

theorem xy111 (t : S.Step111 a b x y c k l e j R V T W v)
    (hp : S.PF p) (hq : S.PF q) (sum : p+q=S.F)
    (nb : ¬ S.Uses (p+b) a) (nc : ¬ S.Uses (p+b) c) :
    p+b=mult x k ∨ p+b=mult y l ∨ p+b=mult x 1+mult y j := by
  have f := t.f
  obtain ⟨i,n,eq⟩ := S.extractij_ f.toFrame (hp.2 _ f.hx.1 f.hx.2.1) nb (S.noLoop hp _) nc
  simp [word5] at eq
  by_cases h : n=0
  · simp [h] at eq
    exact .inl (by rwa [←S.ax111 f.toRect108 hp eq])
  by_cases h0 : i=0
  · simp [h0] at eq
    exact .inr (.inl (by rwa [←S.ax111 (S.flipAxis108 f.toRect108) hp eq]))
  have ik : i<k := by
    apply Nat.lt_of_not_ge
    intro w
    have u0 := S.cap111 hp f.xb.1 (S.via (S.add (S.diffMult f.hi.1 w)
      (S.mult_mem f.hj.1 n)) (by omega))
    have := posMult f.hj.2.1 (show 0<n by omega)
    have := S.pos (S.diffMult f.hi.1 w)
    omega
  have nl : n<l := by
    apply Nat.lt_of_not_ge
    intro w
    have u0 := S.cap111 hp f.yb.1 (S.via (S.add (S.diffMult f.hj.1 w)
      (S.mult_mem f.hi.1 i)) (by omega))
    have := posMult f.hi.2.1 (show 0<i by omega)
    have := S.pos (S.diffMult f.hj.1 w)
    omega
  have no : ¬ S.Touch108 b x y i n := fun u0 => hp.1 (S.via u0 (by omega))
  rw [t.cov i n (by omega) (by omega) (by omega) (by omega)] at no
  simp at no
  have other : ¬ S.Touch108 a x y (k-i) (l-n) := by
    intro w
    have := f.eq
    have u0 := mult_split x (k-i) i
    have v0 := mult_split y (l-n) n
    rw [Nat.sub_add_cancel (Nat.le_of_lt ik)] at u0
    rw [Nat.sub_add_cancel (Nat.le_of_lt nl)] at v0
    exact hq.1 (S.via w (by omega))
  rw [S.flatIff108 f t.flat (by omega) (by omega)] at other
  have := t.jy
  have := show i=1 by omega
  have := show n=j by omega
  subst i n
  exact .inr (.inr eq)

end P20.NS
