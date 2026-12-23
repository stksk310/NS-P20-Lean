module

public import P20.Rectangle.Stairs.Layers110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def Ap110 (b z : Int) := S.mem z ∧ ¬ S.mem (z-b)

theorem apResidue110 (hb : S.Atom b) (hr : 0≤z) (lt : z<b) :
    ∃ p, S.Ap110 b p ∧ p%b=z := by
  have bp := hb.2.1
  have gf := S.positive
  have big := Int.mul_nonneg (show 0≤S.F+1 by omega) (show 0≤b-1 by omega)
  rw [Int.mul_sub,Int.mul_one] at big
  let w := z+(S.F+1)*b
  have high : S.F<w := by unfold w;omega
  have er : w%b=z := by
    rw [←Int.emod_eq_of_lt hr lt] -- use congruence below
    have t : w%b=z%b := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.dvd_iff_emod_eq_zero.mp ⟨S.F+1,by unfold w;rw [Int.mul_comm b];omega⟩)
    exact t
  have r0 : (w.toNat:Int)=w := by omega
  obtain ⟨n,⟨m,r⟩,low⟩ := least (fun n => S.mem (n:Int) ∧ (n:Int)%b=z) w.toNat
    (by rw [r0];exact ⟨S.tail high,er⟩)
  refine ⟨n,⟨m,?_⟩,r⟩
  intro g
  have := S.pos g
  apply low ((n:Int)-b).toNat (by omega)
  rw [Int.toNat_of_nonneg this]
  exact ⟨g,(Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.dvd_iff_emod_eq_zero.mp ⟨-1,by simp;omega⟩)).trans r⟩

theorem apLt110 (hb : S.Atom b) (t : S.Ap110 b q) (mp : S.mem p)
    (eq : p%b=q%b) : ¬p<q := by
  intro lt
  obtain ⟨i,h⟩ := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm)
  have hi : 0<i := by
    by_cases e0 : 0<i
    · exact e0
    have := Int.mul_nonneg (Int.le_of_lt hb.2.1) (show 0≤ -i by omega)
    rw [Int.mul_neg] at this
    omega
  have m0 := S.mult_mem hb.1 (i-1).toNat
  rw [multValue,Int.toNat_of_nonneg (by omega),Int.sub_mul,Int.one_mul,Int.mul_comm i] at m0
  exact t.2 (S.via (S.add mp m0) (by omega))

theorem apSplit110 (hs : S.AS) (hb : S.Atom b) :
    S.Ap110 b p ↔ S.Div110 b p ∨ S.P (p-b) := by
  constructor
  · rintro ⟨m,t⟩
    by_cases r : S.mem (S.F+b-p)
    · exact .inl ⟨m,r⟩
    exact .inr ⟨hs _ t (fun g => r (S.via g (by omega))),fun e0 => r (S.via S.zero (by omega))⟩
  rintro (⟨m,t⟩|g)
  · exact ⟨m,fun r => S.gap (S.via (S.add t r) (by omega))⟩
  exact ⟨S.via (g.1.2 _ hb.1 hb.2.1) (by omega),g.1.1⟩
end P20.NS
