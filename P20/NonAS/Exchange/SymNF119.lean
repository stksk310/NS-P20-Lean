module

public import P20.NonAS.Exchange.Sym119

@[expose] public section

namespace P20.Herzog

/-! Normal forms in the symmetric residual semigroup `H=⟨a,b,d⟩`.

With `ra·a=rb·b` (pure, critical) and `rd·d=γ·a+ε·b` (`0≤γ<ra`), every integer
combination of `a,b,d` has a unique normal form `i·a+j·b+l·d` with `0≤i<ra`,
`0≤l<rd`, and it lies in `H` exactly when `j≥0`.  This turns every membership
question of the symmetric exchange case into linear arithmetic on coordinates. -/

/-- Normalized symmetric residual data. -/
structure Sy (a b d ra rb rd γ ε : Int) : Prop where
  ha : 0<a
  hb : 0<b
  hd : 0<d
  ca : Crit a b d ra
  cb : Crit b a d rb
  cd : Crit d a b rd
  e1 : ra*a=rb*b
  ed : rd*d=γ*a+ε*b
  g0 : 0≤γ
  g1 : γ<ra
  e0 : 0≤ε
  ra2 : 2≤ra
  rb2 : 2≤rb
  rd2 : 2≤rd

variable {a b d ra rb rd γ ε : Int}

/-- Lattice vectors are relations. -/
theorem latVal (s : Sy a b d ra rb rd γ ε) (M N : Int) :
    (M*ra+N*γ)*a+(-(M*rb)+N*ε)*b+(-(N*rd))*d=0 := by
  have h1 : M*(ra*a)=M*(rb*b) := by rw [s.e1]
  have h2 : N*(rd*d)=N*(γ*a)+N*(ε*b) := by rw [s.ed,Int.mul_add]
  simp only [Int.add_mul,Int.neg_mul,Int.mul_assoc]
  omega

/-- Shifting coordinates by a lattice vector keeps the value. -/
theorem shiftVal (s : Sy a b d ra rb rd γ ε) (qx qz x y z : Int) :
    x*a+y*b+z*d=(x+qz*γ-qx*ra)*a+(y+qz*ε+qx*rb)*b+(z-qz*rd)*d := by
  have := latVal s qx (-qz)
  simp only [Int.add_mul,Int.sub_mul,Int.neg_mul,Int.mul_assoc] at this ⊢
  omega

theorem mulSmall {r N : Int} (hr : 0<r) (h1 : -r<N*r) (h2 : N*r<r) : N=0 := by
  apply Classical.byContradiction; intro h
  rcases (show 1≤N ∨ N≤-1 by omega) with k|k
  · have := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt hr); omega
  · have := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt hr); omega

/-- Existence of normal forms (nonnegative input gives a nonnegative `b`-coordinate). -/
theorem nfExists (s : Sy a b d ra rb rd γ ε) (x y z : Int) :
    ∃ i j l : Int, 0≤i ∧ i<ra ∧ 0≤l ∧ l<rd ∧ x*a+y*b+z*d=i*a+j*b+l*d ∧
      (0≤x → 0≤y → 0≤z → 0≤j) := by
  have r0 : 0<rd := by have := s.rd2; omega
  have a0 : 0<ra := by have := s.ra2; omega
  have qz := Int.emod_add_mul_ediv z rd
  have z0 := Int.emod_nonneg z (show rd≠0 by omega)
  have z1 := Int.emod_lt_of_pos z r0
  have qx := Int.emod_add_mul_ediv (x+(z/rd)*γ) ra
  have x0 := Int.emod_nonneg (x+(z/rd)*γ) (show ra≠0 by omega)
  have x1 := Int.emod_lt_of_pos (x+(z/rd)*γ) a0
  refine ⟨(x+(z/rd)*γ)%ra, y+(z/rd)*ε+((x+(z/rd)*γ)/ra)*rb, z%rd, x0, x1, z0, z1, ?_, ?_⟩
  · rw [shiftVal s ((x+(z/rd)*γ)/ra) (z/rd) x y z]
    rw [Int.mul_comm rd (z/rd)] at qz
    rw [Int.mul_comm ra] at qx
    have e1 : x+z/rd*γ-(x+z/rd*γ)/ra*ra=(x+(z/rd)*γ)%ra := by omega
    have e2 : z-z/rd*rd=z%rd := by omega
    rw [e1,e2]
  · intro hx hy hz
    have q0 : 0≤z/rd := Int.ediv_nonneg hz (by omega)
    have t0 := Int.mul_nonneg q0 s.g0
    have t1 := Int.mul_nonneg q0 s.e0
    have q1 : 0≤(x+(z/rd)*γ)/ra := Int.ediv_nonneg (by omega) (by omega)
    have t2 := Int.mul_nonneg q1 (show 0≤rb by have := s.rb2; omega)
    omega

/-- Uniqueness of normal forms. -/
theorem nfUnique (s : Sy a b d ra rb rd γ ε) {i j l i' j' l' : Int}
    (hi : 0≤i) (hi' : i<ra) (hl : 0≤l) (hl' : l<rd)
    (ki : 0≤i') (ki' : i'<ra) (kl : 0≤l') (kl' : l'<rd)
    (h : i*a+j*b+l*d=i'*a+j'*b+l'*d) : i=i' ∧ j=j' ∧ l=l' := by
  have h0 : (i-i')*a+(j-j')*b+(l-l')*d=0 := by
    simp only [Int.sub_mul]; omega
  obtain ⟨M,N,eM,eN,eL⟩ := symLattice s.ha s.hb s.hd s.ca s.cb s.cd s.e1 s.ed h0
  have N0 : N=0 := mulSmall (show 0<rd by have := s.rd2; omega) (by omega) (by omega)
  subst N0
  simp at eM eN eL
  have M0 : M=0 := mulSmall (show 0<ra by have := s.ra2; omega) (by omega) (by omega)
  subst M0
  simp at eM eN
  omega

/-- `Hc x y z`: the element with coordinates `(x,y,z)` lies in `H`. -/
def Hc (a b d x y z : Int) : Prop := Mem3 a b d (x*a+y*b+z*d)

/-- Membership of a normal form is the sign of its `b`-coordinate. -/
theorem hcNorm (s : Sy a b d ra rb rd γ ε) {i j l : Int}
    (hi : 0≤i) (hi' : i<ra) (hl : 0≤l) (hl' : l<rd) : Hc a b d i j l ↔ 0≤j := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,e⟩
    obtain ⟨i',j',l',ki,ki',kl,kl',e',pos⟩ := nfExists s x y z
    have hh : i*a+j*b+l*d=i'*a+j'*b+l'*d := by rw [e]; exact e'
    have := nfUnique s hi hi' hl hl' ki ki' kl kl' hh
    have := pos hx hy hz
    omega
  · intro hj
    exact ⟨i,j,l,hi,hj,hl,rfl⟩

/-- Membership after an explicit normalizing shift. -/
theorem hcEval (s : Sy a b d ra rb rd γ ε) (qx qz : Int) {x y z : Int}
    (h1 : 0≤x+qz*γ-qx*ra) (h2 : x+qz*γ-qx*ra<ra) (h3 : 0≤z-qz*rd) (h4 : z-qz*rd<rd) :
    Hc a b d x y z ↔ 0≤y+qz*ε+qx*rb := by
  unfold Hc
  rw [shiftVal s qx qz x y z]
  exact hcNorm s h1 h2 h3 h4

/-! Evaluations used for packets `X=(ix,jx,lx)` and PF labels `p=(ip,jp,lp)`
in normal form. -/

theorem evB (s : Sy a b d ra rb rd γ ε) {x y z : Int}
    (h1 : 0≤x) (h2 : x<ra) (h3 : 0≤z) (h4 : z<rd) : Hc a b d x (y-1) z ↔ 1≤y := by
  rw [hcNorm s h1 h2 h3 h4]; omega

theorem evPB (s : Sy a b d ra rb rd γ ε) {x y z : Int}
    (h1 : 0≤x) (h2 : x<ra) (h3 : 0≤z) (h4 : z<rd) : Hc a b d x (y+1) z ↔ 0≤y+1 := by
  rw [hcNorm s h1 h2 h3 h4]

theorem evA (s : Sy a b d ra rb rd γ ε) {x y z : Int}
    (h1 : 0≤x) (h2 : x<ra) (h3 : 0≤z) (h4 : z<rd) :
    Hc a b d (x-1) y z ↔ (1≤x ∧ 0≤y) ∨ (x=0 ∧ rb≤y) := by
  by_cases hx : 1≤x
  · rw [hcNorm s (by omega) (by omega) h3 h4]; omega
  · rw [hcEval s (-1) 0 (by omega) (by omega) (by omega) (by omega)]; omega

theorem evPA (s : Sy a b d ra rb rd γ ε) {x y z : Int}
    (h1 : 0≤x) (h2 : x<ra) (h3 : 0≤z) (h4 : z<rd) :
    Hc a b d (x+1) y z ↔ (x+1<ra ∧ 0≤y) ∨ (x=ra-1 ∧ 0≤y+rb) := by
  by_cases hx : x+1<ra
  · rw [hcNorm s (by omega) hx h3 h4]; omega
  · rw [hcEval s 1 0 (by omega) (by omega) (by omega) (by omega)]; omega

theorem evD (s : Sy a b d ra rb rd γ ε) {x y z : Int}
    (h1 : 0≤x) (h2 : x<ra) (h3 : 0≤z) (h4 : z<rd) :
    Hc a b d x y (z-1) ↔ (1≤z ∧ 0≤y) ∨ (z=0 ∧ γ≤x ∧ ε≤y) ∨ (z=0 ∧ x<γ ∧ ε+rb≤y) := by
  have := s.g0; have := s.g1
  by_cases hz : 1≤z
  · rw [hcNorm s h1 h2 (by omega) (by omega)]; omega
  by_cases hg : γ≤x
  · rw [hcEval s 0 (-1) (by omega) (by omega) (by omega) (by omega)]; omega
  · rw [hcEval s (-1) (-1) (by omega) (by omega) (by omega) (by omega)]; omega

theorem evPD (s : Sy a b d ra rb rd γ ε) {x y z : Int}
    (h1 : 0≤x) (h2 : x<ra) (h3 : 0≤z) (h4 : z<rd) :
    Hc a b d x y (z+1) ↔ (z+1<rd ∧ 0≤y) ∨ (z=rd-1 ∧ x+γ<ra ∧ 0≤y+ε) ∨
      (z=rd-1 ∧ ra≤x+γ ∧ 0≤y+ε+rb) := by
  have := s.g0; have := s.g1
  by_cases hz : z+1<rd
  · rw [hcNorm s h1 h2 (by omega) hz]; omega
  by_cases hg : x+γ<ra
  · rw [hcEval s 0 1 (by omega) (by omega) (by omega) (by omega)]; omega
  · rw [hcEval s 1 1 (by omega) (by omega) (by omega) (by omega)]; omega

end P20.Herzog
