module

public import P20.MissingColour.Pivots

@[expose] public section

namespace P20.NS
def rel5 (A B : Ix5 → Nat) (t : Plane5) : Plane5 := fun i =>
  t (i+4)*A (i+4)+t (i+3)*B (i+3)-t i
def deg5 (x t : Plane5) := sum5 (fun i => t i*x i)
variable (S : NS) {p : Int} {x t w : Plane5} {A B : Ix5 → Nat}

theorem relLinear (A B) : Linear5 (rel5 A B) := by
  intro a u b v i
  simp only [lin5,rel5,Int.add_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc]
  omega

theorem degLinear (x : Plane5) (a : Int) (u : Plane5) (b : Int) (v : Plane5) :
    deg5 x (lin5 a u b v)=a*deg5 x u+b*deg5 x v := by
  simp only [lin5,deg5,sum5,Int.add_mul,Int.mul_add,Int.mul_assoc]
  omega

theorem degMem (y : S.Wheel x p) (pos : ∀ i, 0≤w i) : S.mem (deg5 x w) :=
  S.sum5Mem (fun i => S.scaleMem (y.atom i).1 (pos i))

theorem degRel (r : WheelRows x p A B) (t : Plane5) :
    deg5 x (rel5 A B t)=sum5 t*p := by
  have v (i) : t i*p=t i*A i*x (i+1)+t i*B i*x (i+2)-t i*x i := by
    have h := r.eq i
    unfold WRow at h
    rw [multValue,multValue] at h
    have u := congrArg (fun z => t i*z) h
    simp only [Int.mul_add,Int.mul_assoc] at u ⊢
    omega
  have v0 := v 0
  have v1 := v 1
  have v2 := v 2
  have v3 := v 3
  have v4 := v 4
  simp only [deg5,sum5,rel5,Int.add_mul,Int.sub_mul,
    show (0:Ix5)+1=1 from rfl,show (0:Ix5)+2=2 from rfl,
    show (0:Ix5)+3=3 from rfl,show (0:Ix5)+4=4 from rfl,
    show (1:Ix5)+1=2 from rfl,show (1:Ix5)+2=3 from rfl,
    show (1:Ix5)+3=4 from rfl,show (1:Ix5)+4=0 from rfl,
    show (2:Ix5)+1=3 from rfl,show (2:Ix5)+2=4 from rfl,
    show (2:Ix5)+3=0 from rfl,show (2:Ix5)+4=1 from rfl,
    show (3:Ix5)+1=4 from rfl,show (3:Ix5)+2=0 from rfl,
    show (3:Ix5)+3=1 from rfl,show (3:Ix5)+4=2 from rfl,
    show (4:Ix5)+1=0 from rfl,show (4:Ix5)+2=1 from rfl,
    show (4:Ix5)+3=2 from rfl,show (4:Ix5)+4=3 from rfl] at v0 v1 v2 v3 v4 ⊢
  omega

theorem relSum (hp : S.P p) (r : WheelRows x p A B) {m k : Int}
    (scaled : ∀ i, rel5 A B t i=m*w i) (e : deg5 x w=k*p) :
    sum5 t=m*k := by
  have h := degRel r t
  have s : rel5 A B t=fun i => m*w i := funext scaled
  rw [s] at h
  have d : deg5 x (fun i => m*w i)=m*deg5 x w := by
    simp only [deg5,sum5,Int.mul_add,Int.mul_assoc]
  rw [d,e,← Int.mul_assoc] at h
  have := S.pfPositive hp.1
  apply (Int.mul_eq_mul_left_iff (show p≠0 by omega)).mp
  rw [Int.mul_comm p,Int.mul_comm p]; exact h.symm

theorem remLarge (y : S.Wheel x p) (hp : S.P p) (mid : S.Mid p)
    (r : WheelRows x p A B) {m k : Int} (pos : 0<m)
    (scaled : ∀ i, rel5 A B t i=m*w i) (e : deg5 x w=k*p)
    (j : Ix5) (nd : ¬ m ∣ t j) : 3*m≤sum5 (fun i => t i % m) := by
  let f : Plane5 := fun i => t i / m
  let z : Plane5 := fun i => t i % m
  let u : Plane5 := fun i => w i-rel5 A B f i
  have eq : t=lin5 m f 1 z := by
    funext i
    simp only [lin5,Int.one_mul]
    exact (Int.mul_ediv_add_emod _ _).symm
  have zero : m≠0 := by omega
  have non (i) : 0≤z i := Int.emod_nonneg _ zero
  have g (i) : rel5 A B z i=m*u i := by
    have d := scaled i
    rw [eq,relLinear,Int.one_mul] at d
    unfold u
    rw [Int.mul_sub]
    omega
  have ge (i) : 0≤u i := by
    have a := Int.mul_nonneg (non (i+4)) (Int.ofNat_nonneg (A (i+4)))
    have b := Int.mul_nonneg (non (i+3)) (Int.ofNat_nonneg (B (i+3)))
    have d := g i
    unfold rel5 at d
    have s : z i<m := Int.emod_lt_of_pos _ pos
    apply Int.le_of_not_gt
    intro h
    have bad := Int.mul_le_mul_of_nonneg_left (show u i≤ -1 by omega) (show 0≤m by omega)
    rw [Int.mul_neg_one] at bad
    omega
  have total : sum5 z=m*(k-sum5 f) := by
    have d := S.relSum hp r scaled e
    rw [eq] at d
    simp only [lin5,sum5,Int.mul_add,Int.one_mul,Int.mul_sub] at d ⊢
    omega
  have gt : 0<sum5 z := by
    rw [sum5At z j]
    have a : z j≠0 := fun h => nd (Int.dvd_of_emod_eq_zero h)
    have := non j
    have := non (j+1)
    have := non (j+2)
    have := non (j+3)
    have := non (j+4)
    omega
  have high : 3≤k-sum5 f := by
    have d : 0<k-sum5 f := by
      apply Int.lt_of_not_ge
      intro h
      have b := Int.mul_le_mul_of_nonneg_left h (show 0≤m by omega)
      rw [Int.mul_zero] at b
      omega
    have mem := S.degMem y ge
    have val : deg5 x u=(k-sum5 f)*p := by
      have ee : u=lin5 1 w (-1) (rel5 A B f) := by
        funext i; simp only [u,lin5,Int.one_mul,Int.neg_one_mul]; omega
      rw [ee,degLinear,degRel r,e,Int.sub_mul,Int.one_mul,Int.neg_one_mul]
      omega
    by_cases one : k-sum5 f=1
    · rw [one,Int.one_mul] at val
      exact (hp.1.1 (S.via mem val)).elim
    by_cases two : k-sum5 f=2
    · rw [two] at val; have v : deg5 x u=p+p := by omega
      exact (S.gap (S.via mem (v.trans mid))).elim
    omega
  change 3*m≤sum5 z
  rw [total,Int.mul_comm 3]
  exact Int.mul_le_mul_of_nonneg_left high (by omega)
end P20.NS
