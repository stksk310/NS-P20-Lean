module


@[expose] public section

namespace P20.Herzog

/-! Herzog's three relations for three positive integers (E10 §4.1), as a
standalone arithmetic module (no semigroup structure, no imports).

`Face y z v` : `v` is a nonnegative integer combination of `y` and `z`.
`Crit x y z r` : `r` is the least positive multiple of `x` lying in `⟨y,z⟩`.

Main results:
* `reduced` : in a critical relation `r_x·x = u·y + v·z`, the coefficient of
  `y` is below the critical index of `y`, as soon as the critical relation of
  `y` has a positive `z`-part or `v>0`.
* `herzog` : if the three critical relations
    `ra·a = x1·b + y1·d`, `rb·b = x2·a + y2·d`, `rd·d = x3·a + y3·b`
  have all six coefficients positive, then
    `ra = x2+x3`, `rb = x1+y3`, `rd = y1+y2`
  (Herzog's nonsymmetric case; the three relations sum to zero). -/

def Face (y z v : Int) : Prop := ∃ i j : Int, 0≤i ∧ 0≤j ∧ v=i*y+j*z

def Crit (x y z r : Int) : Prop :=
  0<r ∧ Face y z (r*x) ∧ ∀ m, 0<m → m<r → ¬ Face y z (m*x)

theorem faceSwap {y z v : Int} (h : Face y z v) : Face z y v := by
  obtain ⟨i,j,hi,hj,e⟩ := h
  exact ⟨j,i,hj,hi,by rw [e]; omega⟩

theorem critSwap {x y z r : Int} (h : Crit x y z r) : Crit x z y r :=
  ⟨h.1,faceSwap h.2.1,fun m p l f => h.2.2 m p l (faceSwap f)⟩

theorem leastNat (R : Nat → Prop) (k : Nat) (hk : R k) :
    ∃ n, R n ∧ ∀ m, m<n → ¬ R m := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    by_cases h : ∃ m, m<k ∧ R m
    · obtain ⟨m,l,hm⟩ := h
      exact ih m l hm
    · exact ⟨k,hk,fun m l hm => h ⟨m,l,hm⟩⟩

/-- Critical indices exist for positive integers. -/
theorem critExists {x y z : Int} (hx : 0<x) (hy : 0<y) : ∃ r, Crit x y z r := by
  let R := fun n : Nat => 0<n ∧ Face y z ((n:Int)*x)
  have t : R y.toNat := ⟨by omega,⟨x,0,by omega,by omega,by
    rw [show (y.toNat:Int)=y by omega,Int.mul_comm]; omega⟩⟩
  obtain ⟨n,hn,mn⟩ := leastNat R _ t
  refine ⟨n,by have := hn.1; omega,hn.2,fun m p l f => ?_⟩
  exact mn m.toNat (by omega) ⟨by omega,by rw [show (m.toNat:Int)=m by omega]; exact f⟩

/-- A nonnegative relation among positive integers is trivial. -/
theorem relZero {a b d i j k : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hi : 0≤i) (hj : 0≤j) (hk : 0≤k) (h : i*a+j*b+k*d=0) : i=0 ∧ j=0 ∧ k=0 := by
  have u := Int.mul_nonneg hi (Int.le_of_lt ha)
  have v := Int.mul_nonneg hj (Int.le_of_lt hb)
  have w := Int.mul_nonneg hk (Int.le_of_lt hd)
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction; intro n
    have := Int.mul_pos (show 0<i by omega) ha; omega
  · apply Classical.byContradiction; intro n
    have := Int.mul_pos (show 0<j by omega) hb; omega
  · apply Classical.byContradiction; intro n
    have := Int.mul_pos (show 0<k by omega) hd; omega

/-- Reduction of a coefficient below the neighbouring critical index. -/
theorem reduced {x y z rx ry u1 v1 u2 v2 : Int} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (cy : Crit y x z ry) (n1 : 0<u1)
    (e1 : rx*x=u1*y+v1*z) (e2 : ry*y=u2*x+v2*z) (pos : 0<v1+v2) : u2<rx := by
  apply Classical.byContradiction
  intro no
  have key : (ry-u1)*y=(u2-rx)*x+(v1+v2)*z := by
    rw [Int.sub_mul,Int.sub_mul,Int.add_mul]; omega
  by_cases l : u1<ry
  · exact cy.2.2 (ry-u1) (by omega) (by omega) ⟨u2-rx,v1+v2,by omega,by omega,key⟩
  · have k2 : (u1-ry)*y+(u2-rx)*x+(v1+v2)*z=0 := by
      rw [Int.sub_mul,Int.sub_mul,Int.add_mul]; omega
    have z0 := relZero hy hx hz (by omega) (by omega) (by omega) k2
    omega

theorem posCase {x y z r w s t : Int} (c : Crit x y z r) (p : 0<w) (l : w<r)
    (hs : 0≤s) (ht : 0≤t) (e : w*x=s*y+t*z) : False :=
  c.2.2 w p l ⟨s,t,hs,ht,e⟩

theorem negCase {x y z r w s t : Int} (c : Crit x y z r) (p : 0<w)
    (hs : 0≤s) (ht : 0≤t) (e : w*x=s*y+t*z) : r≤w := by
  apply Classical.byContradiction; intro n
  exact c.2.2 w p (by omega) ⟨s,t,hs,ht,e⟩

/-- Herzog's theorem, nonsymmetric case: the three critical relations sum to zero. -/
theorem herzog {a b d ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b) :
    ra=x2+x3 ∧ rb=x1+y3 ∧ rd=y1+y2 := by
  have r1 : x2<ra := reduced ha hb hd cb (by omega) e1 e2 (by omega)
  have r2 : x3<ra := reduced (u1:=y1) (v1:=x1) (u2:=x3) (v2:=y3) ha hd hb cd (by omega)
    (by rw [e1]; omega) e3 (by omega)
  have r3 : x1<rb := reduced hb ha hd ca (by omega) e2 e1 (by omega)
  have r4 : y3<rb := reduced (u1:=y2) (v1:=x2) (u2:=y3) (v2:=x3) hb hd ha (critSwap cd) (by omega)
    (by rw [e2]; omega) (by rw [e3]; omega) (by omega)
  have r5 : y1<rd := reduced (u1:=x3) (v1:=y3) (u2:=y1) (v2:=x1) hd ha hb (critSwap ca) (by omega)
    e3 (by rw [e1]; omega) (by omega)
  have r6 : y2<rd := reduced (u1:=y3) (v1:=x3) (u2:=y2) (v2:=x2) hd hb ha (critSwap cb) (by omega)
    (by rw [e3]; omega) (by rw [e2]; omega) (by omega)
  -- the sum of the three relations
  have sa : (ra-x2-x3)*a=ra*a-x2*a-x3*a := by rw [Int.sub_mul,Int.sub_mul]
  have sb : (rb-x1-y3)*b=rb*b-x1*b-y3*b := by rw [Int.sub_mul,Int.sub_mul]
  have sd : (rd-y1-y2)*d=rd*d-y1*d-y2*d := by rw [Int.sub_mul,Int.sub_mul]
  have na : (x2+x3-ra)*a=x2*a+x3*a-ra*a := by rw [Int.sub_mul,Int.add_mul]
  have nb : (x1+y3-rb)*b=x1*b+y3*b-rb*b := by rw [Int.sub_mul,Int.add_mul]
  have nd : (y1+y2-rd)*d=y1*d+y2*d-rd*d := by rw [Int.sub_mul,Int.add_mul]
  -- signs
  by_cases A : 0<ra-x2-x3 ∧ ra-x2-x3≤ra-x2-x3 ∧ rb-x1-y3≤0 ∧ rd-y1-y2≤0
  · exact (posCase ca A.1 (by omega) (s:=x1+y3-rb) (t:=y1+y2-rd) (by omega) (by omega)
      (by rw [sa,nb,nd]; omega)).elim
  by_cases B : 0<rb-x1-y3 ∧ ra-x2-x3≤0 ∧ rd-y1-y2≤0
  · exact (posCase cb B.1 (by omega) (s:=x2+x3-ra) (t:=y1+y2-rd) (by omega) (by omega)
      (by rw [sb,na,nd]; omega)).elim
  by_cases C : 0<rd-y1-y2 ∧ ra-x2-x3≤0 ∧ rb-x1-y3≤0
  · exact (posCase cd C.1 (by omega) (s:=x2+x3-ra) (t:=x1+y3-rb) (by omega) (by omega)
      (by rw [sd,na,nb]; omega)).elim
  by_cases A' : ra-x2-x3<0 ∧ 0≤rb-x1-y3 ∧ 0≤rd-y1-y2
  · have := negCase ca (w:=x2+x3-ra) (s:=rb-x1-y3) (t:=rd-y1-y2) (by omega) A'.2.1 A'.2.2
      (by rw [na,sb,sd]; omega)
    omega
  by_cases B' : rb-x1-y3<0 ∧ 0≤ra-x2-x3 ∧ 0≤rd-y1-y2
  · have := negCase cb (w:=x1+y3-rb) (s:=ra-x2-x3) (t:=rd-y1-y2) (by omega) B'.2.1 B'.2.2
      (by rw [nb,sa,sd]; omega)
    omega
  by_cases C' : rd-y1-y2<0 ∧ 0≤ra-x2-x3 ∧ 0≤rb-x1-y3
  · have := negCase cd (w:=y1+y2-rd) (s:=ra-x2-x3) (t:=rb-x1-y3) (by omega) C'.2.1 C'.2.2
      (by rw [nd,sa,sb]; omega)
    omega
  -- all of one sign: the relation is trivial
  by_cases P : 0≤ra-x2-x3 ∧ 0≤rb-x1-y3 ∧ 0≤rd-y1-y2
  · have := relZero ha hb hd P.1 P.2.1 P.2.2 (by rw [sa,sb,sd]; omega)
    omega
  have := relZero ha hb hd (i:=x2+x3-ra) (j:=x1+y3-rb) (k:=y1+y2-rd)
    (by omega) (by omega) (by omega) (by rw [na,nb,nd]; omega)
  omega

/-- In the nonsymmetric case each critical relation is determined by the others. -/
theorem herzogUnique {a b d ra rb rd x1 y1 x2 y2 x3 y3 x1' y1' : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (p1' : 0<x1') (q1' : 0<y1')
    (e1 : ra*a=x1*b+y1*d) (e1' : ra*a=x1'*b+y1'*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b) :
    x1=x1' ∧ y1=y1' := by
  have h := herzog ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  have h' := herzog ha hb hd ca cb cd p1' q1' p2 q2 p3 q3 e1' e2 e3
  omega

/-- The two endpoint expressions of E10 (4.2), in the notation
`ra=C_a, x1=β1, y1=δ1, x2=α1, y2=δ2, x3=α2, y3=β2`. -/
theorem endpoints {a b d ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b) :
    ((ra-1)*a-b+(y2-1)*d=-a+(x1-1)*b+(rd-1)*d ∧
      (ra-1)*a-b+(y2-1)*d=(x3-1)*a+(rb-1)*b-d) ∧
    (-a+(rb-1)*b+(y1-1)*d=(x2-1)*a-b+(rd-1)*d ∧
      -a+(rb-1)*b+(y1-1)*d=(ra-1)*a+(y3-1)*b-d) := by
  have h := herzog ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨s1,s2,s3⟩ := h
  -- express everything through the nine products
  have u : ∀ m n : Int, (m-1)*n=m*n-n := fun m n => by rw [Int.sub_mul,Int.one_mul]
  rw [u ra a,u y2 d,u x1 b,u rd d,u x3 a,u rb b,u y1 d,u x2 a,u y3 b]
  subst s1 s2 s3
  rw [Int.add_mul] at e1 e2 e3 ⊢
  simp only [Int.add_mul] at *
  omega

/-- Membership in the three-generator monoid `⟨a,b,d⟩`. -/
def Mem3 (a b d v : Int) : Prop := ∃ i j k : Int, 0≤i ∧ 0≤j ∧ 0≤k ∧ v=i*a+j*b+k*d

/-- The first endpoint `h1=(C_a-1)a-b+(δ2-1)d` is a pseudo-Frobenius element of
`⟨a,b,d⟩` in the nonsymmetric case: it is outside, and adding any generator
lands inside. -/
theorem endpointPF {a b d ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b) :
    ¬ Mem3 a b d ((ra-1)*a-b+(y2-1)*d) ∧
    Mem3 a b d ((ra-1)*a-b+(y2-1)*d+a) ∧ Mem3 a b d ((ra-1)*a-b+(y2-1)*d+b) ∧
    Mem3 a b d ((ra-1)*a-b+(y2-1)*d+d) := by
  obtain ⟨⟨f2,f3⟩,_⟩ := endpoints ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨s1,s2,s3⟩ := herzog ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  have u : ∀ m n : Int, (m-1)*n=m*n-n := fun m n => by rw [Int.sub_mul,Int.one_mul]
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨i,j,k,hi,hj,hk,e⟩
    -- (ra-1-i)·a + (y2-1-k)·d = (j+1)·b
    have key : (ra-1-i)*a+(y2-1-k)*d=(j+1)*b := by
      rw [Int.sub_mul,Int.sub_mul,Int.sub_mul,Int.sub_mul,Int.add_mul,Int.one_mul,Int.one_mul]
      rw [u ra a,u y2 d] at e; omega
    by_cases A : 0≤ra-1-i
    · by_cases D : 0≤y2-1-k
      · -- (j+1)·b is in ⟨a,d⟩, so j+1 ≥ rb; subtract the critical relation of b
        have big := negCase cb (w:=j+1) (s:=ra-1-i) (t:=y2-1-k) (by omega) A D (by rw [← key])
        have key2 : (ra-1-i-x2)*a=(y2-(y2-1-k))*d+(j+1-rb)*b := by
          have t1 : (ra-1-i-x2)*a=(ra-1-i)*a-x2*a := Int.sub_mul _ _ _
          have t2 : (y2-(y2-1-k))*d=y2*d-(y2-1-k)*d := Int.sub_mul _ _ _
          have t3 : (j+1-rb)*b=(j+1)*b-rb*b := Int.sub_mul _ _ _
          omega
        by_cases P : 0<ra-1-i-x2
        · exact posCase ca P (by omega) (s:=j+1-rb) (t:=y2-(y2-1-k)) (by omega) (by omega)
            (by rw [key2]; omega)
        · have l : (ra-1-i-x2)*a≤0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          have r1 := Int.mul_pos (show 0<y2-(y2-1-k) by omega) hd
          have r2 := Int.mul_nonneg (show 0≤j+1-rb by omega) (Int.le_of_lt hb)
          omega
      · -- (y2-1-k)<0 : (ra-1-i)·a = (j+1)·b + (k+1-y2)·d forces ra-1-i ≥ ra
        have big := negCase ca (w:=ra-1-i) (s:=j+1) (t:=k+1-y2) (by
            apply Classical.byContradiction; intro z
            have : ra-1-i=0 := by omega
            rw [this,Int.zero_mul] at key
            have := Int.mul_pos (show 0<j+1 by omega) hb
            have := Int.mul_pos (show 0<k+1-y2 by omega) hd
            rw [show y2-1-k=-(k+1-y2) by omega,Int.neg_mul] at key; omega)
          (by omega) (by omega) (by rw [show y2-1-k=-(k+1-y2) by omega,Int.neg_mul] at key; omega)
        omega
    · -- (ra-1-i)<0 : (y2-1-k)·d = (j+1)·b + (i+1-ra)·a forces y2-1-k ≥ rd > y2
      have big := negCase cd (w:=y2-1-k) (s:=i+1-ra) (t:=j+1) (by
          apply Classical.byContradiction; intro z
          have := Int.mul_pos (show 0<j+1 by omega) hb
          have := Int.mul_pos (show 0<i+1-ra by omega) ha
          have := Int.mul_nonpos_of_nonpos_of_nonneg (show y2-1-k≤0 by omega) (Int.le_of_lt hd)
          rw [show ra-1-i=-(i+1-ra) by omega,Int.neg_mul] at key; omega)
        (by omega) (by omega) (by rw [show ra-1-i=-(i+1-ra) by omega,Int.neg_mul] at key; omega)
      omega
  · exact ⟨0,x1-1,rd-1,by omega,by omega,by omega,by rw [f2,u x1 b,u rd d]; omega⟩
  · exact ⟨ra-1,0,y2-1,by omega,by omega,by omega,by rw [u ra a,u y2 d]; omega⟩
  · exact ⟨x3-1,rb-1,0,by omega,by omega,by omega,by rw [f3,u x3 a,u rb b]; omega⟩

/-- The second endpoint `h2=-a+(C_b-1)b+(δ1-1)d`, by exchanging `a` and `b`. -/
theorem endpointPF2 {a b d ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b) :
    ¬ Mem3 a b d (-a+(rb-1)*b+(y1-1)*d) ∧
    Mem3 a b d (-a+(rb-1)*b+(y1-1)*d+a) ∧ Mem3 a b d (-a+(rb-1)*b+(y1-1)*d+b) ∧
    Mem3 a b d (-a+(rb-1)*b+(y1-1)*d+d) := by
  have sw : ∀ v, Mem3 b a d v ↔ Mem3 a b d v := fun v =>
    ⟨fun ⟨i,j,k,hi,hj,hk,e⟩ => ⟨j,i,k,hj,hi,hk,by omega⟩,
     fun ⟨i,j,k,hi,hj,hk,e⟩ => ⟨j,i,k,hj,hi,hk,by omega⟩⟩
  have h := endpointPF (a:=b) (b:=a) (d:=d) (x1:=x2) (y1:=y2) (x2:=x1) (y2:=y1) (x3:=y3) (y3:=x3)
    hb ha hd cb ca (critSwap cd) p2 q2 p1 q1 q3 p3 e2 e1 (by rw [e3]; omega)
  have e : (rb-1)*b-a+(y1-1)*d=-a+(rb-1)*b+(y1-1)*d := by omega
  rw [e] at h
  exact ⟨fun m => h.1 ((sw _).mpr m),(sw _).mp h.2.2.1,(sw _).mp h.2.1,(sw _).mp h.2.2.2⟩

/-! ### The three critical relations generate the relation lattice

`T x a` is `|x|·a`; `N` is the weighted size `|u|a+|v|b+|w|d` of a relation.
A nonzero relation has a coordinate whose sign is opposite to the other two;
adding or subtracting the critical relation of that coordinate strictly lowers
the size.  Hence every relation is an integer combination of the three critical
relations (positivity of all six coefficients is the only hypothesis). -/

def T (x a : Int) : Int := if 0≤x then x*a else -(x*a)

theorem tPos {x a : Int} (h : 0≤x) : T x a=x*a := if_pos h
theorem tNeg {x a : Int} (h : ¬ 0≤x) : T x a=-(x*a) := if_neg h

/-- The descent step at a lone positive coordinate. -/
theorem stepPos {A B C R X Y p q s : Int} (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (c : Crit A B C R) (hX : 0<X) (hY : 0<Y) (e : R*A=X*B+Y*C)
    (rel : p*A+q*B+s*C=0) (hp : 0<p) (hq : q≤0) (hs : s≤0) :
    T (p-R) A+T (q+X) B+T (s+Y) C<T p A+T q B+T s C ∧ R≤p := by
  have big := negCase c (w:=p) (s:=-q) (t:=-s) hp (by omega) (by omega)
    (by rw [Int.neg_mul,Int.neg_mul]; omega)
  have pa := Int.mul_pos hp hA
  have qb := Int.mul_nonpos_of_nonpos_of_nonneg hq (Int.le_of_lt hB)
  have sc := Int.mul_nonpos_of_nonpos_of_nonneg hs (Int.le_of_lt hC)
  have xb := Int.mul_pos hX hB
  have yc := Int.mul_pos hY hC
  have e1 : (p-R)*A=p*A-R*A := Int.sub_mul _ _ _
  have e2 : (q+X)*B=q*B+X*B := Int.add_mul _ _ _
  have e3 : (s+Y)*C=s*C+Y*C := Int.add_mul _ _ _
  rw [tPos (show 0≤p-R by omega),tPos (Int.le_of_lt hp)]
  refine ⟨?_,big⟩
  by_cases a : 0≤q
  · have : q=0 := by omega
    subst this
    by_cases b : 0≤s
    · have : s=0 := by omega
      subst this; simp at rel; omega
    rw [tPos a,tNeg b,tPos (show 0≤0+X by omega)]
    by_cases b' : 0≤s+Y
    · rw [tPos b']; omega
    · rw [tNeg b']; omega
  rw [tNeg a]
  by_cases b : 0≤s
  · have : s=0 := by omega
    subst this
    rw [tPos b,tPos (show 0≤0+Y by omega)]
    by_cases a' : 0≤q+X
    · rw [tPos a']; omega
    · rw [tNeg a']; omega
  rw [tNeg b]
  by_cases a' : 0≤q+X <;> by_cases b' : 0≤s+Y
  · rw [tPos a',tPos b']; omega
  · rw [tPos a',tNeg b']; omega
  · rw [tNeg a',tPos b']; omega
  · rw [tNeg a',tNeg b']; omega

/-- The descent step at a lone negative coordinate. -/
theorem stepNeg {A B C R X Y p q s : Int} (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (c : Crit A B C R) (hX : 0<X) (hY : 0<Y) (e : R*A=X*B+Y*C)
    (rel : p*A+q*B+s*C=0) (hp : p<0) (hq : 0≤q) (hs : 0≤s) :
    T (p+R) A+T (q-X) B+T (s-Y) C<T p A+T q B+T s C := by
  have rel' : (-p)*A+(-q)*B+(-s)*C=0 := by rw [Int.neg_mul,Int.neg_mul,Int.neg_mul]; omega
  have h := stepPos hA hB hC c hX hY e rel' (by omega) (by omega) (by omega)
  have flip : ∀ x a, T (-x) a=T x a := by
    intro x a
    by_cases z : 0≤x
    · by_cases z' : 0≤-x
      · have : x=0 := by omega
        subst this; simp [T]
      · rw [tNeg z',tPos z,Int.neg_mul,Int.neg_neg]
    · rw [tPos (show 0≤-x by omega),tNeg z,Int.neg_mul]
  have := h.1
  rw [show -p-R=-(p+R) by omega,show -q+X=-(q-X) by omega,show -s+Y=-(s-Y) by omega,
    flip,flip,flip,flip,flip,flip] at this
  exact this

theorem tNonneg (x : Int) {a : Int} (ha : 0<a) : 0≤T x a := by
  by_cases z : 0≤x
  · rw [tPos z]; exact Int.mul_nonneg z (Int.le_of_lt ha)
  · rw [tNeg z]; have := Int.mul_nonpos_of_nonpos_of_nonneg (show x≤0 by omega) (Int.le_of_lt ha)
    omega

/-- Every relation `u·a+v·b+w·d=0` is an integer combination of the three
critical relations `(ra,-x1,-y1)`, `(-x2,rb,-y2)`, `(-x3,-y3,rd)`. -/
theorem lattice {a b d ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b) :
    ∀ u v w : Int, u*a+v*b+w*d=0 → ∃ m n l : Int,
      u=m*ra-n*x2-l*x3 ∧ v=-(m*x1)+n*rb-l*y3 ∧ w=-(m*y1)-n*y2+l*rd := by
  have main : ∀ k : Nat, ∀ u v w : Int, u*a+v*b+w*d=0 → T u a+T v b+T w d≤k → ∃ m n l : Int,
      u=m*ra-n*x2-l*x3 ∧ v=-(m*x1)+n*rb-l*y3 ∧ w=-(m*y1)-n*y2+l*rd := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro u v w rel bound
      have tu := tNonneg u ha; have tv := tNonneg v hb; have tw := tNonneg w hd
      -- shift by a combination and use the induction hypothesis
      have go : ∀ u' v' w' : Int, u'*a+v'*b+w'*d=0 →
          T u' a+T v' b+T w' d<T u a+T v b+T w d → ∃ m n l : Int,
          u'=m*ra-n*x2-l*x3 ∧ v'=-(m*x1)+n*rb-l*y3 ∧ w'=-(m*y1)-n*y2+l*rd := by
        intro u' v' w' r' lt
        have := tNonneg u' ha; have := tNonneg v' hb; have := tNonneg w' hd
        exact ih (T u' a+T v' b+T w' d).toNat (by omega) u' v' w' r' (by omega)
      have mr : ∀ m n l : Int, (m+1)*ra=m*ra+ra ∧ (m+1)*x1=m*x1+x1 ∧ (m+1)*y1=m*y1+y1 ∧
          (m-1)*ra=m*ra-ra ∧ (m-1)*x1=m*x1-x1 ∧ (m-1)*y1=m*y1-y1 ∧
          (n+1)*x2=n*x2+x2 ∧ (n+1)*rb=n*rb+rb ∧ (n+1)*y2=n*y2+y2 ∧
          (n-1)*x2=n*x2-x2 ∧ (n-1)*rb=n*rb-rb ∧ (n-1)*y2=n*y2-y2 ∧
          (l+1)*x3=l*x3+x3 ∧ (l+1)*y3=l*y3+y3 ∧ (l+1)*rd=l*rd+rd ∧
          (l-1)*x3=l*x3-x3 ∧ (l-1)*y3=l*y3-y3 ∧ (l-1)*rd=l*rd-rd := by
        intro m n l
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
          simp only [Int.add_mul,Int.sub_mul,Int.one_mul]
      -- relation identities for the shifted vectors
      have s1 : (u-ra)*a+(v+x1)*b+(w+y1)*d=0 := by
        simp only [Int.add_mul,Int.sub_mul]; omega
      have s1' : (u+ra)*a+(v-x1)*b+(w-y1)*d=0 := by
        simp only [Int.add_mul,Int.sub_mul]; omega
      have s2 : (u+x2)*a+(v-rb)*b+(w+y2)*d=0 := by
        simp only [Int.add_mul,Int.sub_mul]; omega
      have s2' : (u-x2)*a+(v+rb)*b+(w-y2)*d=0 := by
        simp only [Int.add_mul,Int.sub_mul]; omega
      have s3 : (u+x3)*a+(v+y3)*b+(w-rd)*d=0 := by
        simp only [Int.add_mul,Int.sub_mul]; omega
      have s3' : (u-x3)*a+(v-y3)*b+(w+rd)*d=0 := by
        simp only [Int.add_mul,Int.sub_mul]; omega
      have relB : v*b+u*a+w*d=0 := by omega
      have relC : w*d+u*a+v*b=0 := by omega
      have e2' : rb*b=x2*a+y2*d := e2
      by_cases A : 0<u ∧ v≤0 ∧ w≤0
      · have st := stepPos ha hb hd ca p1 q1 e1 rel A.1 A.2.1 A.2.2
        obtain ⟨m,n,l,h1,h2,h3⟩ := go _ _ _ s1 st.1
        refine ⟨m+1,n,l,?_,?_,?_⟩ <;> have := mr m n l <;> omega
      by_cases A' : u<0 ∧ 0≤v ∧ 0≤w
      · have st := stepNeg ha hb hd ca p1 q1 e1 rel A'.1 A'.2.1 A'.2.2
        obtain ⟨m,n,l,h1,h2,h3⟩ := go _ _ _ s1' st
        refine ⟨m-1,n,l,?_,?_,?_⟩ <;> have := mr m n l <;> omega
      by_cases B : 0<v ∧ u≤0 ∧ w≤0
      · have st := stepPos hb ha hd cb p2 q2 e2' relB B.1 B.2.1 B.2.2
        obtain ⟨m,n,l,h1,h2,h3⟩ := go _ _ _ s2 (by omega)
        refine ⟨m,n+1,l,?_,?_,?_⟩ <;> have := mr m n l <;> omega
      by_cases B' : v<0 ∧ 0≤u ∧ 0≤w
      · have st := stepNeg hb ha hd cb p2 q2 e2' relB B'.1 B'.2.1 B'.2.2
        obtain ⟨m,n,l,h1,h2,h3⟩ := go _ _ _ s2' (by omega)
        refine ⟨m,n-1,l,?_,?_,?_⟩ <;> have := mr m n l <;> omega
      by_cases C : 0<w ∧ u≤0 ∧ v≤0
      · have st := stepPos hd ha hb cd p3 q3 e3 relC C.1 C.2.1 C.2.2
        obtain ⟨m,n,l,h1,h2,h3⟩ := go _ _ _ s3 (by omega)
        refine ⟨m,n,l+1,?_,?_,?_⟩ <;> have := mr m n l <;> omega
      by_cases C' : w<0 ∧ 0≤u ∧ 0≤v
      · have st := stepNeg hd ha hb cd p3 q3 e3 relC C'.1 C'.2.1 C'.2.2
        obtain ⟨m,n,l,h1,h2,h3⟩ := go _ _ _ s3' (by omega)
        refine ⟨m,n,l-1,?_,?_,?_⟩ <;> have := mr m n l <;> omega
      -- all coordinates of one sign: the relation is zero
      by_cases P : 0≤u ∧ 0≤v ∧ 0≤w
      · have := relZero ha hb hd P.1 P.2.1 P.2.2 rel
        exact ⟨0,0,0,by simp; omega,by simp; omega,by simp; omega⟩
      have := relZero ha hb hd (i:=-u) (j:=-v) (k:=-w) (by omega) (by omega) (by omega)
        (by rw [Int.neg_mul,Int.neg_mul,Int.neg_mul]; omega)
      exact ⟨0,0,0,by simp; omega,by simp; omega,by simp; omega⟩
  intro u v w rel
  have := tNonneg u ha; have := tNonneg v hb; have := tNonneg w hd
  exact main (T u a+T v b+T w d).toNat u v w rel (by omega)

/-- Two factorizations in `⟨a,b,d⟩` of one element differ by an integer
combination of the three critical relations. -/
theorem factorDiff {a b d ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {i j k i' j' k' : Int} (h : i*a+j*b+k*d=i'*a+j'*b+k'*d) : ∃ m n l : Int,
      i-i'=m*ra-n*x2-l*x3 ∧ j-j'=-(m*x1)+n*rb-l*y3 ∧ k-k'=-(m*y1)-n*y2+l*rd :=
  lattice ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 _ _ _
    (by simp only [Int.sub_mul]; omega)

/-- `factorDiff` with the third critical relation eliminated (`v3=-v1-v2`). -/
theorem factorDiff2 {a b d ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {i j k i' j' k' : Int} (h : i*a+j*b+k*d=i'*a+j'*b+k'*d) : ∃ M N : Int,
      i-i'=M*ra-N*x2 ∧ j-j'=-(M*x1)+N*rb ∧ k-k'=-(M*y1)-N*y2 := by
  obtain ⟨m,n,l,h1,h2,h3⟩ := factorDiff ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 h
  obtain ⟨s1,s2,s3⟩ := herzog ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  refine ⟨m-l,n-l,?_,?_,?_⟩
  · have : l*x3=l*ra-l*x2 := by rw [s1,Int.mul_add]; omega
    rw [Int.sub_mul,Int.sub_mul]; omega
  · have : n*rb=n*x1+n*y3 := by rw [s2,Int.mul_add]
    have : (n-l)*rb=n*x1+n*y3-l*x1-l*y3 := by rw [Int.sub_mul,s2,Int.mul_add,Int.mul_add]; omega
    rw [Int.sub_mul]; omega
  · have : l*rd=l*y1+l*y2 := by rw [s3,Int.mul_add]
    rw [Int.sub_mul,Int.sub_mul]; omega

/-- The Apéry set of `a` is the L-shaped region: for `j<C_b`, `k<C_d` outside the
corner `j≥β1, k≥δ1`, the element `j·b+k·d-a` is not in `⟨a,b,d⟩`. -/
theorem apery {a b d ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {j k : Int} (_hj : 0≤j) (_hk : 0≤k) (jb : j<rb) (kd : k<rd) (corner : j<x1 ∨ k<y1) :
    ¬ Mem3 a b d (j*b+k*d-a) := by
  rintro ⟨i',j',k',hi,hj',hk',e⟩
  obtain ⟨s1,s2,s3⟩ := herzog ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨M,N,A,B,C⟩ := factorDiff2 ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
    (i:=0) (j:=j) (k:=k) (i':=i'+1) (j':=j') (k':=k') (by rw [Int.zero_mul,Int.add_mul,Int.one_mul]; omega)
  by_cases n1 : 1≤N
  · have t1 : (N-1)*rb=N*rb-rb := by rw [Int.sub_mul,Int.one_mul]
    have t2 := Int.mul_nonneg (show 0≤N-1 by omega) (show 0≤rb by omega)
    have mpos : 0<M := by
      apply Classical.byContradiction; intro z
      have := Int.mul_nonpos_of_nonpos_of_nonneg (show M≤0 by omega) (show 0≤x1 by omega)
      omega
    have t3 : M*ra=M*x2+M*x3 := by rw [s1,Int.mul_add]
    have t4 := Int.mul_pos mpos p3
    have t5 : (N-M)*x2=N*x2-M*x2 := Int.sub_mul _ _ _
    have nm : M<N := by
      apply Classical.byContradiction; intro z
      have := Int.mul_nonpos_of_nonpos_of_nonneg (show N-M≤0 by omega) (show 0≤x2 by omega)
      omega
    have t6 := Int.mul_nonneg (show 0≤N-1-M by omega) (show 0≤x1 by omega)
    have t7 := Int.mul_nonneg (show 0≤N-1 by omega) (show 0≤y3 by omega)
    have t8 : (N-1)*rb=(N-1)*x1+(N-1)*y3 := by rw [s2,Int.mul_add]
    have t9 : (N-1-M)*x1=(N-1)*x1-M*x1 := Int.sub_mul _ _ _
    omega
  · have t1 := Int.mul_nonpos_of_nonpos_of_nonneg (show N≤0 by omega) (show 0≤x2 by omega)
    have mneg : M<0 := by
      apply Classical.byContradiction; intro z
      have := Int.mul_nonneg (show 0≤M by omega) (show 0≤ra by omega)
      omega
    have t2 : (-M-1)*y1=(-M)*y1-y1 := by rw [Int.sub_mul,Int.one_mul]
    have t3 := Int.mul_nonneg (show 0≤-M-1 by omega) (show 0≤y1 by omega)
    have t4 : (-M)*y1=-(M*y1) := Int.neg_mul _ _
    by_cases n0 : N=0
    · subst n0
      have t5 : (-M-1)*x1=(-M)*x1-x1 := by rw [Int.sub_mul,Int.one_mul]
      have t6 := Int.mul_nonneg (show 0≤-M-1 by omega) (show 0≤x1 by omega)
      have t7 : (-M)*x1=-(M*x1) := Int.neg_mul _ _
      simp at B C
      omega
    · have t5 : (-N-1)*y2=(-N)*y2-y2 := by rw [Int.sub_mul,Int.one_mul]
      have t6 := Int.mul_nonneg (show 0≤-N-1 by omega) (show 0≤y2 by omega)
      have t7 : (-N)*y2=-(N*y2) := Int.neg_mul _ _
      omega

/-- In the nonsymmetric case `⟨a,b,d⟩` has exactly the two pseudo-Frobenius
elements `h1=-a+(β1-1)b+(C_d-1)d` and `h2=-a+(C_b-1)b+(δ1-1)d`. -/
theorem pfTwo {a b d ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {f : Int} (out : ¬ Mem3 a b d f) (fa : Mem3 a b d (f+a)) (fb : Mem3 a b d (f+b))
    (fd : Mem3 a b d (f+d)) :
    f=-a+(x1-1)*b+(rd-1)*d ∨ f=-a+(rb-1)*b+(y1-1)*d := by
  obtain ⟨s1,s2,s3⟩ := herzog ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  have ap := fun {j k : Int} => apery (j:=j) (k:=k) ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨i,j,k,hi,hj,hk,e⟩ := fa
  have i0 : i=0 := by
    apply Classical.byContradiction; intro z
    exact out ⟨i-1,j,k,by omega,hj,hk,by rw [Int.sub_mul,Int.one_mul]; omega⟩
  subst i0
  simp at e
  have jb : j<rb := by
    apply Classical.byContradiction; intro z
    exact out ⟨x2-1,j-rb,k+y2,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.one_mul,Int.sub_mul,Int.add_mul]; omega⟩
  have kd : k<rd := by
    apply Classical.byContradiction; intro z
    exact out ⟨x3-1,j+y3,k-rd,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.one_mul,Int.sub_mul,Int.add_mul]; omega⟩
  have cr : j<x1 ∨ k<y1 := by
    apply Classical.byContradiction; intro z
    exact out ⟨ra-1,j-x1,k-y1,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.one_mul,Int.sub_mul,Int.sub_mul]; omega⟩
  -- the two upward neighbours leave the region
  have nb : ¬ (j+1<rb ∧ (j+1<x1 ∨ k<y1)) := by
    rintro ⟨u,v⟩
    apply ap (by omega) hk u kd v
    obtain ⟨i',j',k',h1,h2,h3,h4⟩ := fb
    exact ⟨i',j',k',h1,h2,h3,by rw [Int.add_mul,Int.one_mul]; omega⟩
  have nd : ¬ (k+1<rd ∧ (j<x1 ∨ k+1<y1)) := by
    rintro ⟨u,v⟩
    apply ap hj (by omega) jb u v
    obtain ⟨i',j',k',h1,h2,h3,h4⟩ := fd
    exact ⟨i',j',k',h1,h2,h3,by rw [Int.add_mul,Int.one_mul]; omega⟩
  have u : ∀ m n : Int, (m-1)*n=m*n-n := fun m n => by rw [Int.sub_mul,Int.one_mul]
  rw [u x1 b,u rd d,u rb b,u y1 d]
  by_cases kk : k<y1
  · have j1 : j=rb-1 := by omega
    have k1 : k=y1-1 := by omega
    subst j1 k1
    right; rw [u rb b,u y1 d] at e; omega
  · have j1 : j=x1-1 := by omega
    have k1 : k=rd-1 := by omega
    subst j1 k1
    left; rw [u x1 b,u rd d] at e; omega

/-- Slot lemma: an element outside `⟨a,b,d⟩` whose translates by `a` and `b` lie
inside sits on a `d`-line below an endpoint, `f=h1-λd` with `0≤λ<δ2` or
`f=h2-λd` with `0≤λ<δ1` (E10 §4.1, the slots of a mixed packet on the face `ab`). -/
theorem slotAB {a b d ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {f : Int} (out : ¬ Mem3 a b d f) (fa : Mem3 a b d (f+a)) (fb : Mem3 a b d (f+b)) :
    (∃ l, 0≤l ∧ l<y2 ∧ f=-a+(x1-1)*b+(rd-1)*d-l*d) ∨
    (∃ l, 0≤l ∧ l<y1 ∧ f=-a+(rb-1)*b+(y1-1)*d-l*d) := by
  obtain ⟨s1,s2,s3⟩ := herzog ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  have ap := fun {j k : Int} => apery (j:=j) (k:=k) ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨i,j,k,hi,hj,hk,e⟩ := fa
  have i0 : i=0 := by
    apply Classical.byContradiction; intro z
    exact out ⟨i-1,j,k,by omega,hj,hk,by rw [Int.sub_mul,Int.one_mul]; omega⟩
  subst i0
  simp at e
  have jb : j<rb := by
    apply Classical.byContradiction; intro z
    exact out ⟨x2-1,j-rb,k+y2,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.one_mul,Int.sub_mul,Int.add_mul]; omega⟩
  have kd : k<rd := by
    apply Classical.byContradiction; intro z
    exact out ⟨x3-1,j+y3,k-rd,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.one_mul,Int.sub_mul,Int.add_mul]; omega⟩
  have cr : j<x1 ∨ k<y1 := by
    apply Classical.byContradiction; intro z
    exact out ⟨ra-1,j-x1,k-y1,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.one_mul,Int.sub_mul,Int.sub_mul]; omega⟩
  have nb : ¬ (j+1<rb ∧ (j+1<x1 ∨ k<y1)) := by
    rintro ⟨u,v⟩
    apply ap (by omega) hk u kd v
    obtain ⟨i',j',k',h1,h2,h3,h4⟩ := fb
    exact ⟨i',j',k',h1,h2,h3,by rw [Int.add_mul,Int.one_mul]; omega⟩
  have u : ∀ m n : Int, (m-1)*n=m*n-n := fun m n => by rw [Int.sub_mul,Int.one_mul]
  have w : ∀ m : Int, (rd-1-m)*d=rd*d-d-m*d := fun m => by rw [Int.sub_mul,Int.sub_mul,Int.one_mul]
  have w' : ∀ m : Int, (y1-1-m)*d=y1*d-d-m*d := fun m => by rw [Int.sub_mul,Int.sub_mul,Int.one_mul]
  by_cases kk : k<y1
  · have j1 : j=rb-1 := by omega
    subst j1
    right
    refine ⟨y1-1-k,by omega,by omega,?_⟩
    rw [u rb b,u y1 d] at *
    have := w' k
    rw [show (y1-1-k)*d=y1*d-d-k*d from this]; omega
  · have j1 : j=x1-1 := by omega
    subst j1
    left
    refine ⟨rd-1-k,by omega,by omega,?_⟩
    rw [u x1 b,u rd d] at *
    rw [w k]; omega

/-- Two elements on one line `h-λd` with nonnegative `λ` differ by a multiple of `d`. -/
theorem lineDiff {h d l l' : Int} : (h-l*d)-(h-l'*d)=(l'-l)*d := by
  rw [Int.sub_mul]; omega
end P20.Herzog
