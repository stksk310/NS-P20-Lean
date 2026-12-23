module

public import P20.Rectangle.Steps.Tip111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}
theorem xyLow111 (t : S.Rise111 a b x y c k l d e i j R V T W v)
    (hp : S.PF p) (hq : S.PF q) (sum : p+q=S.F)
    {m} (eq : p+b=mult x m+mult y n) :
    p+b=mult x k ∨ p+b=mult y l ∨ p+b=mult x i+mult y j := by
  have f := t.f
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have ix := t.ix
  by_cases h : n=0
  · simp [h] at eq
    exact .inl (by rwa [←S.ax111 f.toRect108 hp eq])
  by_cases h0 : m=0
  · simp [h0] at eq
    exact .inr (.inl (by rwa [←S.ax111 (S.flipAxis108 f.toRect108) hp eq]))
  have ik : m<k := by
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
      (S.mult_mem f.hi.1 m)) (by omega))
    have := posMult f.hi.2.1 (show 0<m by omega)
    have := S.pos (S.diffMult f.hj.1 w)
    omega
  have no : ¬ S.Touch108 b x y m n := fun u0 => hp.1 (S.via u0 (by omega))
  rw [t.cov m n (by omega) (by omega) (by omega) (by omega)] at no
  simp at no
  have other : ¬ S.Touch108 a x y (k-m) (l-n) := by
    intro w
    have := f.eq
    have u0 := mult_split x (k-m) m
    have v0 := mult_split y (l-n) n
    rw [Nat.sub_add_cancel (Nat.le_of_lt ik)] at u0
    rw [Nat.sub_add_cancel (Nat.le_of_lt nl)] at v0
    exact hq.1 (S.via w (by omega))
  rw [S.flatIff108 f t.flat (by omega) (by omega)] at other
  have := t.jy
  have := show m=i by omega
  have := show n=j by omega
  subst m n
  exact .inr (.inr eq)

theorem forceXY111 (t : S.Tip111 a b x y c p q k l d i j R V T W v) :
    ∃ m n, p+b=mult x m+mult y n := by
  have f := t.f
  have sum := t.sum
  have := f.eq
  obtain ⟨pc,qa,pa,px⟩ := S.tipEq111 t
  have nc : ¬ S.Uses (q+a) c := by
    intro w
    exact f.xa.1.1 (S.via (S.add w (S.mult_mem f.ha.1 (R-1))) (by omega))
  by_cases h0 : S.Uses (q+a) b
  · have nb : ¬ S.Uses (p+b) c := by
      intro rb
      obtain ⟨m,n,u0⟩ := S.extractij_ f.toFrame (t.hq.2 _ f.hk.1 f.hk.2.1)
        (S.rev111 sum pa) (S.rev111 sum rb) (S.noLoop t.hq _)
      simp [word5] at u0
      have no := S.rev111 sum px
      have m0 : m=0 := by
        by_cases h : 0<m
        · have w := S.usesDiff f.hi h
          simp only [Uses,zeroMult] at w
          exact (no (S.via (S.add w (S.mult_mem f.hj.1 n)) (by omega))).elim
        omega
      simp [m0] at u0
      by_cases h : n<l
      · have nd := f.nd
        simp at nd
        have := S.shortSingle f.ycrit (show n+1<l+1 by omega) c f.hk
          (by unfold Uses;rw [nextMult];exact S.via (t.hq.2 _ f.hj.1 f.hj.2.1) (by omega))
        omega
      exact f.xb.1.1 (S.via (S.add pa (S.diffMult f.hj.1 (show l≤n by omega))) (by omega))
    obtain ⟨m,n,u0⟩ := S.extractij_ f.toFrame (t.hp.2 _ f.hx.1 f.hx.2.1)
      (S.rev111 (by omega) h0) (S.noLoop t.hp _) nb
    exact ⟨m,n,by simpa [word5] using u0⟩
  obtain ⟨m,n,u0⟩ := S.extractij_ f.toFrame (t.hq.2 _ f.ha.1 f.ha.2.1)
    (S.noLoop t.hq _) h0 nc
  simp [word5] at u0
  have mk : m≤k := by
    apply Nat.le_of_not_gt
    intro gt
    have w := S.usesDiff f.hi gt
    unfold Uses at w
    exact t.hq.1 (S.via (S.add (S.add w (S.mult_mem f.hj.1 n))
      (f.xa.1.2 _ f.hi.1 f.hi.2.1)) (by omega))
  have nl : n≤l := by
    apply Nat.le_of_not_gt
    intro gt
    have w := S.usesDiff f.hj gt
    unfold Uses at w
    exact t.hq.1 (S.via (S.add (S.add w (S.mult_mem f.hi.1 m))
      (f.ya.1.2 _ f.hj.1 f.hj.2.1)) (by omega))
  have d0 := mult_split x (k-m) m
  have d1 := mult_split y (l-n) n
  rw [Nat.sub_add_cancel mk] at d0
  rw [Nat.sub_add_cancel nl] at d1
  exact ⟨k-m,l-n,by omega⟩

end P20.NS
