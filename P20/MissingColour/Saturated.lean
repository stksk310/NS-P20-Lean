module

public import P20.MissingColour.RelationFive

@[expose] public section

namespace P20.NS
variable (S : NS) {p : Int} {x t w : Plane5} {A B : Ix5 → Nat}

theorem relDiv (y : S.Wheel x p) (hp : S.P p) (mid : S.Mid p)
    (r : WheelRows x p A B) {m k : Int} (pos : 0<m)
    (scaled : ∀ i, rel5 A B t i=m*w i) (e : deg5 x w=k*p) (j) : m ∣ t j := by
  apply Classical.byContradiction
  intro nd
  have u := S.remLarge y hp mid r pos scaled e j nd
  have s (i) : rel5 A B (fun i => -t i) i=m*(-w i) := by
    have a := scaled i
    simp only [rel5,Int.neg_mul,Int.mul_neg] at a ⊢
    omega
  have a : deg5 x (fun i => -w i)=(-k)*p := by
    simp only [deg5,sum5,Int.neg_mul] at e ⊢
    omega
  have v := S.remLarge y hp mid r pos (w:=fun i => -w i) s a j
    (fun z => nd (Int.dvd_neg.mp z))
  have bound (i) : t i % m+(-t i)%m≤m := by
    rw [Int.neg_emod,Int.natAbs_of_nonneg (show 0≤m by omega)]
    have := Int.emod_lt_of_pos (t i) pos
    split <;> omega
  have := bound 0
  have := bound 1
  have := bound 2
  have := bound 3
  have := bound 4
  simp only [sum5] at u v
  omega

theorem relFaith (y : S.Wheel x p) (hp : S.P p) (mid : S.Mid p)
    (r : WheelRows x p A B) : Faithful5 (rel5 A B) := by
  intro t eq i
  let m : Int := ↑((t i).natAbs+1)
  have h := S.relDiv y hp mid r (t:=t) (w:=fun _ => 0) (k:=0) (m:=m)
    (by unfold m; omega) (by intro j; simp [eq]) (by simp [deg5,sum5]) i
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by unfold m; rw [Int.natAbs_natCast]; omega)

theorem saturatedWheel (y : S.Wheel x p) (hp : S.P p) (mid : S.Mid p)
    (r : WheelRows x p A B) {k : Int} (e : deg5 x w=k*p) :
    ∃ u, (∀ i, rel5 A B u i=w i) ∧ sum5 u=k := by
  obtain ⟨t,m,pos,d⟩ := scaledSolve (relLinear A B) (S.relFaith y hp mid r) w
  have h := S.relDiv y hp mid r pos d e
  let u : Plane5 := fun i => t i / m
  have eq : t=lin5 m u 0 u := by
    funext i
    simp only [lin5,u,Int.zero_mul,Int.add_zero]
    rw [Int.mul_comm,Int.ediv_mul_cancel (h i)]
  have ok (i) : rel5 A B u i=w i := by
    have z := d i
    rw [eq,relLinear,Int.zero_mul,Int.add_zero] at z
    exact (Int.mul_eq_mul_left_iff (by omega : m≠0)).mp z
  have st := S.relSum hp r (m:=1) (t:=u) (w:=w) (fun i => by rw [ok,Int.one_mul]) e
  exact ⟨u,ok,by omega⟩
end P20.NS
