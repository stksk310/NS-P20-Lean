module

public import P20.Rectangle.Flat.Unique113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem notLow113 (B : S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s) (dm : d≤m) (ii : I=m) (jj : J=1) : False := by
  obtain ⟨i',j',h',I',J',s',A⟩ := S.block113 (S.flip113 B.toLevel113)
  have := A.lim
  have := A.dm
  have := A.ik
  have := A.g.tall
  have := A.ll
  rcases S.kind113 A with hi|lo
  · exact S.lowNoX113 B ii jj dm hi.2.2.2.2.2
  have := (S.low113 A (by omega) (by omega)).1
  have uy := S.usesDiff A.f.hj (show 0<j' by omega)
  simp only [Uses,zeroMult] at uy
  have := A.pa
  exact S.lowNoY113 B ii jj (S.via (S.add (S.add (S.mult_mem A.f.hi.1 i') uy)
    (S.mult_mem A.f.hk.1 h')) (by omega))

theorem left113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w) (dm : d≤m) :
    ∃ i, p+a=mult x i+mult c (w+1) ∧ S.Single (mult c (w+1)) c ∧
      S.Uses (q+c) x ∧ v<w+1 ∧ 2*d+i≤k := by
  obtain ⟨i,j,h,I,J,s,B⟩ := S.block113 E
  have := B.lim
  have := B.dm
  have := B.step
  rcases S.kind113 B with hi|lo
  · have pa := B.pa
    have pure := B.pure
    rw [hi.2.2.1,zeroMult,Int.add_zero,hi.2.2.2.1] at pa
    rw [hi.2.2.2.1] at pure
    exact ⟨i,pa,pure,hi.2.2.2.2.2,by omega,by omega⟩
  exact (S.notLow113 B dm (by omega) (by omega)).elim

theorem leftMid113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w) (dm : d≤m) : p=q := by
  obtain ⟨i,pa,_⟩ := S.left113 E dm
  obtain ⟨j,qa,_⟩ := S.left113 (S.flip113 E) dm
  by_cases le : i≤j
  · exact (S.cap111 E.hq.1.1 E.hp.1.1 (S.via (S.diffMult E.f.hi.1 le) (by omega))).symm
  exact S.cap111 E.hp.1.1 E.hq.1.1 (S.via (S.diffMult E.f.hi.1 (show j≤i by omega)) (by omega))

end P20.NS
