module

public import P20.Owned.Hub120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

theorem frameD {a x i j k : Int} (fr : S.Frame a x i j k) : S.Frame x a i k j := by
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := distinct5 fr.nd
  refine ⟨fr.hx, fr.ha, fr.hi, fr.hk, fr.hj, fun z hz => ?_, nodup5 (by omega)⟩
  rcases fr.gen z hz with h|h|h|h|h <;> omega

/-- The shape D of E119R (two triangles through `h`) with words. -/
structure DCfg (p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1 g0 g1 k0 k1 : Int) : Prop where
  R : S.Rig p q X0 X1 h Y0 Y1
  A0 : S.Row p X0 X1 h
  A1 : S.Row p X1 X0 h
  B0 : S.Row q X0 h Y1
  B1 : S.Row q X1 h Y0
  C0 : S.Row p Y0 X0 Y1
  C1 : S.Row p Y1 X1 Y0
  Rr : S.Row p h Y0 Y1
  Tt : S.Row q h Y0 Y1
  G0 : S.Row q Y0 X0 X1
  G1 : S.Row q Y1 X0 X1
  ha0 : 0 ≤ a0
  ha1 : 0 ≤ a1
  hb0 : 0 ≤ b0
  hb1 : 0 ≤ b1
  hc0 : 0 ≤ c0
  hc1 : 0 ≤ c1
  hd0 : 0 ≤ d0
  hd1 : 0 ≤ d1
  he0 : 0 ≤ e0
  he1 : 0 ≤ e1
  hf0 : 0 ≤ f0
  hf1 : 0 ≤ f1
  hr0 : 0 ≤ r0
  hr1 : 0 ≤ r1
  hs0 : 0 ≤ s0
  hs1 : 0 ≤ s1
  hg0 : 0 ≤ g0
  hg1 : 0 ≤ g1
  hk0 : 0 ≤ k0
  hk1 : 0 ≤ k1
  eA0 : p + X0 = a0*X1 + b0*h
  eA1 : p + X1 = a1*X0 + b1*h
  eB0 : q + X0 = d0*h + c0*Y1
  eB1 : q + X1 = d1*h + c1*Y0
  eC0 : p + Y0 = e0*X0 + f0*Y1
  eC1 : p + Y1 = e1*X1 + f1*Y0
  eRr : p + h = r0*Y0 + r1*Y1
  eTt : q + h = s0*Y0 + s1*Y1
  eG0 : q + Y0 = g0*X0 + k0*X1
  eG1 : q + Y1 = g1*X0 + k1*X1

/-- Exchange of the indices 0 and 1. -/
theorem DCfg.swap {p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1 g0 g1 k0 k1 : Int}
    (C : S.DCfg p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1 g0 g1 k0 k1) :
    S.DCfg p q X1 X0 h Y1 Y0 a1 a0 b1 b0 c1 c0 d1 d0 e1 e0 f1 f0 r1 r0 s1 s0 k1 k0 g1 g0 :=
  ⟨⟨C.R.asym, C.R.nc, C.R.hp, C.R.hq, C.R.pq, C.R.ne, frameD C.R.frame, C.R.tour⟩,
   C.A1,
   C.A0,
   C.B1,
   C.B0,
   C.C1,
   C.C0,
   C.Rr.swap,
   C.Tt.swap,
   C.G1.swap,
   C.G0.swap,
   C.ha1,
   C.ha0,
   C.hb1,
   C.hb0,
   C.hc1,
   C.hc0,
   C.hd1,
   C.hd0,
   C.he1,
   C.he0,
   C.hf1,
   C.hf0,
   C.hr1,
   C.hr0,
   C.hs1,
   C.hs0,
   C.hk1,
   C.hk0,
   C.hg1,
   C.hg0,
   (by have := C.eA1; omega),
   (by have := C.eA0; omega),
   (by have := C.eB1; omega),
   (by have := C.eB0; omega),
   (by have := C.eC1; omega),
   (by have := C.eC0; omega),
   (by have := C.eRr; omega),
   (by have := C.eTt; omega),
   (by have := C.eG1; omega),
   (by have := C.eG0; omega)⟩

theorem DCfg.setA0 {p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1 g0 g1 k0 k1 a0' b0' : Int}
    (C : S.DCfg p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1 g0 g1 k0 k1) (ha : 0 ≤ a0') (hb : 0 ≤ b0')
    (e : p + X0 = a0'*X1 + b0'*h) : S.DCfg p q X0 X1 h Y0 Y1 a0' a1 b0' b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1 g0 g1 k0 k1 :=
  ⟨C.R, C.A0, C.A1, C.B0, C.B1, C.C0, C.C1, C.Rr, C.Tt, C.G0, C.G1, ha, C.ha1, hb, C.hb1, C.hc0, C.hc1, C.hd0, C.hd1, C.he0, C.he1, C.hf0, C.hf1, C.hr0, C.hr1, C.hs0, C.hs1, C.hg0, C.hg1, C.hk0, C.hk1, e, C.eA1, C.eB0, C.eB1, C.eC0, C.eC1, C.eRr, C.eTt, C.eG0, C.eG1⟩

theorem DCfg.setA1 {p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1 g0 g1 k0 k1 a1' b1' : Int}
    (C : S.DCfg p q X0 X1 h Y0 Y1 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1 g0 g1 k0 k1) (ha : 0 ≤ a1') (hb : 0 ≤ b1')
    (e : p + X1 = a1'*X0 + b1'*h) : S.DCfg p q X0 X1 h Y0 Y1 a0 a1' b0 b1' c0 c1 d0 d1 e0 e1 f0 f1 r0 r1 s0 s1 g0 g1 k0 k1 :=
  ⟨C.R, C.A0, C.A1, C.B0, C.B1, C.C0, C.C1, C.Rr, C.Tt, C.G0, C.G1, C.ha0, ha, C.hb0, hb, C.hc0, C.hc1, C.hd0, C.hd1, C.he0, C.he1, C.hf0, C.hf1, C.hr0, C.hr1, C.hs0, C.hs1, C.hg0, C.hg1, C.hk0, C.hk1, C.eA0, e, C.eB0, C.eB1, C.eC0, C.eC1, C.eRr, C.eTt, C.eG0, C.eG1⟩

end
end P20.NS
