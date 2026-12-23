module

public import P20.Owned.Pent120
public import P20.Owned.Tee120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

theorem frameRefl {a x i j k : Int} (fr : S.Frame a x i j k) : S.Frame i x a k j := by
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := distinct5 fr.nd
  refine ⟨fr.hi, fr.hx, fr.ha, fr.hk, fr.hj, fun z hz => ?_, nodup5 (by omega)⟩
  rcases fr.gen z hz with h|h|h|h|h <;> omega

theorem frameStep {a x i j k : Int} (fr : S.Frame a x i j k) : S.Frame a j x k i := by
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := distinct5 fr.nd
  refine ⟨fr.ha, fr.hj, fr.hx, fr.hk, fr.hi, fun z hz => ?_, nodup5 (by omega)⟩
  rcases fr.gen z hz with h|h|h|h|h <;> omega

theorem cohSwap {v a b A B : Int}
    (c : ∀ X I : Int, 1 ≤ X → 1 ≤ I → v = X*a + I*b → 1 ≤ A ∧ 1 ≤ B) :
    ∀ X I : Int, 1 ≤ X → 1 ≤ I → v = X*b + I*a → 1 ≤ B ∧ 1 ≤ A :=
  fun X I hX hI e => (c I X hI hX (by omega)).symm

/-- The pentagon shape C of E119R with chosen words (cohabitation preferred). -/
structure PentCfg (p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4 qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4 : Int) : Prop where
  R : S.Rig p q n0 n1 n2 n3 n4
  P0 : S.Row p n0 n4 n1
  P1 : S.Row p n1 n0 n2
  P2 : S.Row p n2 n1 n3
  P3 : S.Row p n3 n2 n4
  P4 : S.Row p n4 n3 n0
  Q0 : S.Row q n0 n3 n2
  Q1 : S.Row q n1 n4 n3
  Q2 : S.Row q n2 n0 n4
  Q3 : S.Row q n3 n1 n0
  Q4 : S.Row q n4 n2 n1
  hpa0 : 0 ≤ pa0
  hpb0 : 0 ≤ pb0
  hpa1 : 0 ≤ pa1
  hpb1 : 0 ≤ pb1
  hpa2 : 0 ≤ pa2
  hpb2 : 0 ≤ pb2
  hpa3 : 0 ≤ pa3
  hpb3 : 0 ≤ pb3
  hpa4 : 0 ≤ pa4
  hpb4 : 0 ≤ pb4
  hqa0 : 0 ≤ qa0
  hqb0 : 0 ≤ qb0
  hqa1 : 0 ≤ qa1
  hqb1 : 0 ≤ qb1
  hqa2 : 0 ≤ qa2
  hqb2 : 0 ≤ qb2
  hqa3 : 0 ≤ qa3
  hqb3 : 0 ≤ qb3
  hqa4 : 0 ≤ qa4
  hqb4 : 0 ≤ qb4
  ep0 : p + n0 = pa0*n4 + pb0*n1
  ep1 : p + n1 = pa1*n0 + pb1*n2
  ep2 : p + n2 = pa2*n1 + pb2*n3
  ep3 : p + n3 = pa3*n2 + pb3*n4
  ep4 : p + n4 = pa4*n3 + pb4*n0
  eq0 : q + n0 = qa0*n3 + qb0*n2
  eq1 : q + n1 = qa1*n4 + qb1*n3
  eq2 : q + n2 = qa2*n0 + qb2*n4
  eq3 : q + n3 = qa3*n1 + qb3*n0
  eq4 : q + n4 = qa4*n2 + qb4*n1
  cp0 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → p + n0 = X*n4 + I*n1 → 1 ≤ pa0 ∧ 1 ≤ pb0
  cp1 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → p + n1 = X*n0 + I*n2 → 1 ≤ pa1 ∧ 1 ≤ pb1
  cp2 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → p + n2 = X*n1 + I*n3 → 1 ≤ pa2 ∧ 1 ≤ pb2
  cp3 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → p + n3 = X*n2 + I*n4 → 1 ≤ pa3 ∧ 1 ≤ pb3
  cp4 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → p + n4 = X*n3 + I*n0 → 1 ≤ pa4 ∧ 1 ≤ pb4
  cq0 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → q + n0 = X*n3 + I*n2 → 1 ≤ qa0 ∧ 1 ≤ qb0
  cq1 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → q + n1 = X*n4 + I*n3 → 1 ≤ qa1 ∧ 1 ≤ qb1
  cq2 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → q + n2 = X*n0 + I*n4 → 1 ≤ qa2 ∧ 1 ≤ qb2
  cq3 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → q + n3 = X*n1 + I*n0 → 1 ≤ qa3 ∧ 1 ≤ qb3
  cq4 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → q + n4 = X*n2 + I*n1 → 1 ≤ qa4 ∧ 1 ≤ qb4

/-- Rotation n'_j = n_{j+1}. -/
theorem PentCfg.rot {p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4 qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4 : Int}
    (C : S.PentCfg p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4 qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4) :
    S.PentCfg p q n1 n2 n3 n4 n0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4 pa0 pb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4 qa0 qb0 :=
  ⟨C.R.rot,
   C.P1,
   C.P2,
   C.P3,
   C.P4,
   C.P0,
   C.Q1,
   C.Q2,
   C.Q3,
   C.Q4,
   C.Q0,
   C.hpa1,
   C.hpb1,
   C.hpa2,
   C.hpb2,
   C.hpa3,
   C.hpb3,
   C.hpa4,
   C.hpb4,
   C.hpa0,
   C.hpb0,
   C.hqa1,
   C.hqb1,
   C.hqa2,
   C.hqb2,
   C.hqa3,
   C.hqb3,
   C.hqa4,
   C.hqb4,
   C.hqa0,
   C.hqb0,
   (by have := C.ep1; omega),
   (by have := C.ep2; omega),
   (by have := C.ep3; omega),
   (by have := C.ep4; omega),
   (by have := C.ep0; omega),
   (by have := C.eq1; omega),
   (by have := C.eq2; omega),
   (by have := C.eq3; omega),
   (by have := C.eq4; omega),
   (by have := C.eq0; omega),
   C.cp1,
   C.cp2,
   C.cp3,
   C.cp4,
   C.cp0,
   C.cq1,
   C.cq2,
   C.cq3,
   C.cq4,
   C.cq0⟩

/-- Reflection n'_j = n_{2-j}. -/
theorem PentCfg.refl {p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4 qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4 : Int}
    (C : S.PentCfg p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4 qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4) :
    S.PentCfg p q n2 n1 n0 n4 n3 pb2 pa2 pb1 pa1 pb0 pa0 pb4 pa4 pb3 pa3 qb2 qa2 qb1 qa1 qb0 qa0 qb4 qa4 qb3 qa3 :=
  ⟨⟨C.R.asym, C.R.nc, C.R.hp, C.R.hq, C.R.pq, C.R.ne, frameRefl C.R.frame, C.R.tour⟩,
   C.P2.swap,
   C.P1.swap,
   C.P0.swap,
   C.P4.swap,
   C.P3.swap,
   C.Q2.swap,
   C.Q1.swap,
   C.Q0.swap,
   C.Q4.swap,
   C.Q3.swap,
   C.hpb2,
   C.hpa2,
   C.hpb1,
   C.hpa1,
   C.hpb0,
   C.hpa0,
   C.hpb4,
   C.hpa4,
   C.hpb3,
   C.hpa3,
   C.hqb2,
   C.hqa2,
   C.hqb1,
   C.hqa1,
   C.hqb0,
   C.hqa0,
   C.hqb4,
   C.hqa4,
   C.hqb3,
   C.hqa3,
   (by have := C.ep2; omega),
   (by have := C.ep1; omega),
   (by have := C.ep0; omega),
   (by have := C.ep4; omega),
   (by have := C.ep3; omega),
   (by have := C.eq2; omega),
   (by have := C.eq1; omega),
   (by have := C.eq0; omega),
   (by have := C.eq4; omega),
   (by have := C.eq3; omega),
   cohSwap C.cp2,
   cohSwap C.cp1,
   cohSwap C.cp0,
   cohSwap C.cp4,
   cohSwap C.cp3,
   cohSwap C.cq2,
   cohSwap C.cq1,
   cohSwap C.cq0,
   cohSwap C.cq4,
   cohSwap C.cq3⟩

/-- Layer exchange with n'_j = n_{-2j}. -/
theorem PentCfg.step {p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4 qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4 : Int}
    (C : S.PentCfg p q n0 n1 n2 n3 n4 pa0 pb0 pa1 pb1 pa2 pb2 pa3 pb3 pa4 pb4 qa0 qb0 qa1 qb1 qa2 qb2 qa3 qb3 qa4 qb4) :
    S.PentCfg q p n0 n3 n1 n4 n2 qb0 qa0 qb3 qa3 qb1 qa1 qb4 qa4 qb2 qa2 pa0 pb0 pa3 pb3 pa1 pb1 pa4 pb4 pa2 pb2 :=
  ⟨(⟨C.R.asym, C.R.nc, C.R.hp, C.R.hq, C.R.pq, C.R.ne, frameStep C.R.frame, C.R.tour⟩ : S.Rig p q n0 n3 n1 n4 n2).swap,
   C.Q0.swap,
   C.Q3.swap,
   C.Q1.swap,
   C.Q4.swap,
   C.Q2.swap,
   C.P0,
   C.P3,
   C.P1,
   C.P4,
   C.P2,
   C.hqb0,
   C.hqa0,
   C.hqb3,
   C.hqa3,
   C.hqb1,
   C.hqa1,
   C.hqb4,
   C.hqa4,
   C.hqb2,
   C.hqa2,
   C.hpa0,
   C.hpb0,
   C.hpa3,
   C.hpb3,
   C.hpa1,
   C.hpb1,
   C.hpa4,
   C.hpb4,
   C.hpa2,
   C.hpb2,
   (by have := C.eq0; omega),
   (by have := C.eq3; omega),
   (by have := C.eq1; omega),
   (by have := C.eq4; omega),
   (by have := C.eq2; omega),
   (by have := C.ep0; omega),
   (by have := C.ep3; omega),
   (by have := C.ep1; omega),
   (by have := C.ep4; omega),
   (by have := C.ep2; omega),
   cohSwap C.cq0,
   cohSwap C.cq3,
   cohSwap C.cq1,
   cohSwap C.cq4,
   cohSwap C.cq2,
   C.cp0,
   C.cp3,
   C.cp1,
   C.cp4,
   C.cp2⟩

end
end P20.NS
