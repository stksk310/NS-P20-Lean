module

public import P20.Rectangle.Replacement.Join109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem stripTail109 (f : S.Strip109 x y z p k l i j n)
    (hx : S.Atom x) (hy : S.Atom y) (hz : S.Atom z) :
    S.mem (p-z) ∧ (0<i → S.mem (p-z-x)) ∧ (0<j → S.mem (p-z-y)) := by
  have r := f.eq
  unfold xyz109 at r
  have a0 := S.usesDiff hz f.pos
  simp only [Uses,zeroMult] at a0
  have m := S.mult_mem hx.1 i
  have t := S.mult_mem hy.1 j
  refine ⟨S.via (S.add (S.add m t) a0) (by omega),?_,?_⟩
  · intro g
    have s := S.usesDiff hx g
    simp only [Uses,zeroMult] at s
    exact S.via (S.add (S.add s t) a0) (by omega)
  intro g
  have s := S.usesDiff hy g
  simp only [Uses,zeroMult] at s
  exact S.via (S.add (S.add m s) a0) (by omega)

theorem third109 (hx : S.Atom x) (hy : S.Atom y) (hb : S.Atom b)
    (hz : S.Atom z) (hw : S.Atom w) (uz : S.Uses (x+y) z) (uw : S.Uses (x+y) w)
    (sum : p+q=S.F)
    (r : S.Strip109 x y b (p+w) k l d e h)
    (t : S.Strip109 x y z (q+b) k l i j n)
    (s : S.Strip109 x y w (q+z) k l I J N) :
    (0<d → j=0 ∧ J=0) ∧ (0<e → i=0 ∧ I=0) := by
  have m := S.stripTail109 r hx hy hb
  have g := S.stripTail109 t hx hy hz
  have f := S.stripTail109 s hx hy hw
  unfold Uses at uz uw
  constructor
  · intro pos
    have v := m.2.1 pos
    constructor
    · exact Nat.eq_zero_of_not_pos fun h0 => S.gap (S.via
        (S.add (S.add (S.add v (g.2.2 h0)) hz.1) uw) (by omega))
    exact Nat.eq_zero_of_not_pos fun h0 => S.gap (S.via
      (S.add (S.add (S.add v (f.2.2 h0)) hb.1) uz) (by omega))
  intro pos
  have v := m.2.2 pos
  constructor
  · exact Nat.eq_zero_of_not_pos fun h0 => S.gap (S.via
      (S.add (S.add (S.add v (g.2.1 h0)) hz.1) uw) (by omega))
  exact Nat.eq_zero_of_not_pos fun h0 => S.gap (S.via
    (S.add (S.add (S.add v (f.2.1 h0)) hb.1) uz) (by omega))

theorem thirdPure109 (hx : S.Atom x) (hy : S.Atom y) (hb : S.Atom b)
    (hz : S.Atom z) (hw : S.Atom w) (uz : S.Uses (x+y) z) (uw : S.Uses (x+y) w)
    (sum : p+q=S.F)
    (r : S.Lane109 x y b (p+w) k l)
    (t : S.Strip109 x y z (q+b) k l i j n)
    (s : S.Strip109 x y w (q+z) k l I J N)
    (mx : 0<i+I) (my : 0<j+J) : ∃ H, p+w=mult b H ∧ S.Single (p+w) b := by
  obtain ⟨d,e,h,f⟩ := r
  have := S.third109 hx hy hb hz hw uz uw sum f t s
  have eq := f.eq
  simp only [xyz109,show d=0 by omega,show e=0 by omega,zeroMult,Int.zero_add] at eq
  exact ⟨h,eq,eq.symm ▸ f.pure⟩

theorem equalP109 (hp : S.P p) (hq : S.P q) (hb : S.Atom b)
    (u : p+w=mult b n) (v : q+w=mult b N) : p=q := by
  by_cases h : p=q
  · exact h
  rcases Nat.le_total n N with a|a
  · have m := S.diffMult hb.1 a
    have := S.pos m
    exact (hq.1.1 (S.via (hp.1.2 _ m (by omega)) (by omega))).elim
  have m := S.diffMult hb.1 a
  have := S.pos m
  exact (hp.1.1 (S.via (hq.1.2 _ m (by omega)) (by omega))).elim
end P20.NS
