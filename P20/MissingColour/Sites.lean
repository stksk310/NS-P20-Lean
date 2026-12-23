module

public import P20.MissingColour.Pressure

@[expose] public section

namespace P20.NS
variable (S : NS) {p : Int} {x : Ix5 → Int} {A B : Ix5 → Nat}

def eps5 (i j : Ix5) : Int := if j=i ∨ j=i+3 then 1 else 0
def coord5 (i : Ix5) (d : Int) : Plane5 := fun j => if j=i then d else 0

theorem coordDegree (x : Plane5) (i) (d) : deg5 x (coord5 i d)=d*x i := by
  rcases fiveCases i with h|h|h|h|h <;> subst i <;>
    simp [deg5,sum5,coord5] <;> rfl

theorem siteVector (t : S.Wheel x p) (hp : S.P p) (mid : S.Mid p)
    (r : WheelRows x p A B) (u : WPlus x p) (i) (h : S.StrictSite x A B i) :
    ∃ w : Plane5, deg5 x w=1*p ∧ (∀ j, -eps5 i j≤w j) ∧ B i<w (i+2) := by
  obtain ⟨_,v,e⟩ := h
  have eq := (S.plusEntry t mid r u e).1
  obtain ⟨z,ze⟩ := S.wheelFactor t (e.1.1.2 _ (t.atom (i+3)).1 (t.atom (i+3)).2.1)
  let y : Plane5 := fun j => z j
  have m : deg5 x y=v+x (i+3) := by
    simpa only [deg5,sum5,pow5,multValue,y] using ze.symm
  let w := lin5 1 (lin5 1 (lin5 1 y 1 (coord5 (i+2) (B i+1))) (-1) (coord5 i 1))
      (-1) (coord5 (i+3) 1)
  refine ⟨w,?_,?_,?_⟩
  · have d := r.eq i
    unfold WRow at d
    rw [multValue,multValue] at d
    rw [multValue] at eq
    simp only [w,degLinear,m,coordDegree,Int.one_mul,Int.neg_one_mul,Int.add_mul]
    omega
  · intro j
    have f := (by decide : ∀ i : Ix5, i≠i+3) i
    simp only [w,lin5,coord5,eps5,Int.one_mul,Int.neg_one_mul,y]
    by_cases hj : j=i
    · rw [if_pos (Or.inl hj),if_pos hj,if_neg (show j≠i+3 from fun e => f (hj.symm.trans e))]; split <;> omega
    by_cases hk : j=i+3
    · rw [if_pos (Or.inr hk),if_neg hj,if_pos hk]; split <;> omega
    rw [if_neg (show ¬ (j=i ∨ j=i+3) from fun e => e.elim hj hk),if_neg hj,if_neg hk]; split <;> omega
  · have d := (by decide : ∀ i : Ix5, i+2≠i) i
    have f := (by decide : ∀ i : Ix5, i+2≠i+3) i
    simp only [w,lin5,coord5,Int.one_mul,Int.neg_one_mul,y,d,f,if_true,if_false]
    omega

theorem localPressure (r : WheelRows x p A B) (u : WPlus x p) {z : Plane5} (i j)
    (e : -eps5 i j≤rel5 A B z j) :
    press5 (z (j+3)) (z (j+4)) (z j) (eps5 i j) ∧
    (z (j+4)<0 → z (j+3)+z (j+4)≤0 → B (j+3)<A (j+4) →
      z j<z (j+3)+z (j+4)+eps5 i j) := by
  have v := u (j+3) _ _ _ _ (r.eq _) (r.eq _)
  rw [(by decide : ∀ j : Ix5, j+3+1=j+4) j] at v
  apply pressure (r.right _) v
  unfold rel5 at e
  omega

theorem siteExclude (t : S.Wheel x p) (hp : S.P p) (mid : S.Mid p)
    (r : WheelRows x p A B) (u : WPlus x p) (i) (h : S.StrictSite x A B i) :
    ¬ S.StrictSite x A B (i+4) ∧ ¬ S.StrictSite x A B (i+2) := by
  obtain ⟨w,d,m,z2⟩ := S.siteVector t hp mid r u i h
  obtain ⟨z,f,g⟩ := S.saturatedWheel t hp mid r d
  have a (j) := localPressure r u (z:=z) i j (by rw [f]; exact m j)
  have s0 := a i
  have s1 := a (i+1)
  have s2 := a (i+2)
  have s3 := a (i+3)
  have s4 := a (i+4)
  have eps0 : eps5 i i=1 := by simp [eps5]
  have eps1 : eps5 i (i+1)=0 := by
    exact (by decide : ∀ k : Ix5, eps5 k (k+1)=0) i
  have eps2 : eps5 i (i+2)=0 := by
    exact (by decide : ∀ k : Ix5, eps5 k (k+2)=0) i
  have eps3 : eps5 i (i+3)=1 := by simp [eps5]
  have eps4 : eps5 i (i+4)=0 := by
    exact (by decide : ∀ k : Ix5, eps5 k (k+4)=0) i
  rw [eps0] at s0
  rw [eps1,(by decide : ∀ k : Ix5, k+1+3=k+4) i,(by decide : ∀ k : Ix5, k+1+4=k) i] at s1
  rw [eps2,(by decide : ∀ k : Ix5, k+2+3=k) i,(by decide : ∀ k : Ix5, k+2+4=k+1) i] at s2
  rw [eps3,(by decide : ∀ k : Ix5, k+3+3=k+1) i,(by decide : ∀ k : Ix5, k+3+4=k+2) i] at s3
  rw [eps4,(by decide : ∀ k : Ix5, k+4+3=k+2) i,(by decide : ∀ k : Ix5, k+4+4=k+3) i] at s4
  rw [sum5At _ i] at g
  have no : ¬(z i≤1 ∧ z (i+1)≤0 ∧ 0≤z (i+2)) := by
    rintro ⟨a0,a1,a2⟩
    rw [← f] at z2
    unfold rel5 at z2
    rw [(by decide : ∀ k : Ix5, k+2+3=k) i,(by decide : ∀ k : Ix5, k+2+4=k+1) i] at z2
    have b := Int.mul_le_mul_of_nonneg_right a0 (Int.ofNat_nonneg (B i))
    have c := Int.mul_le_mul_of_nonneg_right a1 (Int.ofNat_nonneg (A (i+1)))
    rw [Int.one_mul] at b
    rw [Int.zero_mul] at c
    omega
  obtain ⟨⟨d0,e0,f0⟩,⟨d3,e3,f3⟩⟩ := fivePress g s0.1 s1.1 s2.1 s3.1 s4.1 no
  constructor
  · intro site
    have b := site.1
    rw [(by decide : ∀ k : Ix5, k+4+4=k+3) i] at b
    have := s0.2 d0 e0 b
    omega
  · intro site
    have b := site.1
    rw [(by decide : ∀ k : Ix5, k+2+4=k+1) i] at b
    have := s3.2 d3 e3 b
    omega
end P20.NS
