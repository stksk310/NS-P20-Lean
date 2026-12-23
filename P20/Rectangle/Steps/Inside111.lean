module

public import P20.Rectangle.Steps.Border111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem inside111 (f : S.Box111 a b x y c k i v)
    (hp : S.Outer108 a b x y k 3 p) {u m n h}
    (le : u≤1) (eq : p+b=block111 a x y c u m n h) :
    S.mem (S.F+b-(p+b)) := by
  obtain ⟨nx,ny,nxy,nac⟩ := S.border111 f hp
  obtain ⟨nxc,nc,nay,nayc⟩ := S.bans111 f hp.1.1
  have sub {U M N H} (uu : U≤u) (mm : M≤m) (nn : N≤n) (hh : H≤h) :
      S.mem (p+b-block111 a x y c U M N H) := eq.symm ▸ S.sub111 f.toFrame uu mm nn hh
  have mk : m<k := Nat.lt_of_not_ge fun gt => nx (by
    simpa [block111] using sub (Nat.zero_le _) gt (Nat.zero_le _) (Nat.zero_le _))
  have nl : n<3 := Nat.lt_of_not_ge fun gt => ny (by
    simpa [block111] using sub (Nat.zero_le _) (Nat.zero_le _) gt (Nat.zero_le _))
  have hv : h<v+1 := Nat.lt_of_not_ge fun gt => nc (by
    simpa [block111] using sub (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) gt)
  have xy : i≤m → 2≤n → False := fun m0 n0 => nxy (by
    simpa [block111,nextMult,Int.add_assoc] using sub (Nat.zero_le _) m0 n0 (Nat.zero_le _))
  have ac : 1≤u → i-1≤m → 1≤h → False := fun u0 m0 h0 => nac (by
    simpa [block111,nextMult] using sub u0 m0 (Nat.zero_le _) h0)
  have xc : i≤m → 1≤h → False := fun m0 h0 => nxc (by
    simpa [block111,nextMult] using sub (Nat.zero_le _) m0 (Nat.zero_le _) h0)
  have ay : 1≤u → 2≤n → False := fun u0 n0 => nay (by
    simpa [block111,nextMult,Int.add_assoc] using sub u0 (Nat.zero_le _) n0 (Nat.zero_le _))
  have ayc : 1≤u → 1≤n → 1≤h → False := fun u0 n0 h0 => nayc (by
    simpa [block111,nextMult] using sub u0 (Nat.zero_le _) n0 h0)
  have xy' : ¬(i≤m ∧ 2≤n) := fun g => xy g.1 g.2
  have ac' : ¬(1≤u ∧ i-1≤m ∧ 1≤h) := fun g => ac g.1 g.2.1 g.2.2
  have xc' : ¬(i≤m ∧ 1≤h) := fun g => xc g.1 g.2
  have ay' : ¬(1≤u ∧ 2≤n) := fun g => ay g.1 g.2
  have ayc' : ¬(1≤u ∧ 1≤n ∧ 1≤h) := fun g => ayc g.1 g.2.1 g.2.2
  rw [eq]
  have := f.width
  have := f.kl
  by_cases w : h=0 ∧ n≤1
  · have e0 : S.F+b=block111 a x y c 1 (k-1) 1 0 := by
      have e1 := f.eq
      have := f.aa
      have := predMult x (show 0<k by omega)
      simp only [block111,nextMult,zeroMult] at e1 ⊢
      omega
    rw [e0]
    exact S.sub111 f.toFrame le (by omega) (by omega) (by omega)
  have base := f.base
  by_cases z0 : u=0
  · have e0 : S.F+b=block111 a x y c 0 (i-1) 2 v := by
      simp only [block111,nextMult,zeroMult];omega
    rw [e0]
    exact S.sub111 f.toFrame (by omega) (by omega) (by omega) (by omega)
  have e0 : S.F+b=block111 a x y c 2 (i-1-1) 0 v := by
    have := f.aa
    have := predMult x (show 0<i-1 by omega)
    simp only [block111,nextMult,zeroMult]
    omega
  rw [e0]
  exact S.sub111 f.toFrame (by omega) (by omega) (by omega) (by omega)

theorem noBox111 {L G} (big : S.LargeAS L G) (f : S.Box111 a b x y c k i v) : False := by
  obtain ⟨p,hp,hq⟩ := S.outer108 big f.toRect108
  obtain ⟨u,m,n,h,le,eq⟩ := S.norm111 f hp.1.1
  exact hq.1.1.1 (S.via (S.inside111 f hp le eq) (by omega))

end P20.NS
