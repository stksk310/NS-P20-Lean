module

public import P20.Owned.PentC120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

theorem frameH {a x i j k : Int} (fr : S.Frame a x i j k) : S.Frame a i j k x := by
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := distinct5 fr.nd
  refine ⟨fr.ha, fr.hi, fr.hj, fr.hk, fr.hx, fun z hz => ?_, nodup5 (by omega)⟩
  rcases fr.gen z hz with h|h|h|h|h <;> omega

/-- The hub shape H of E119R (centre `h`, directed square `x0→x1→x2→x3`) with chosen words. -/
structure HubCfg (p q h x0 x1 x2 x3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 u0 u1 u2 u3 : Int) : Prop where
  R : S.Rig p q h x0 x1 x2 x3
  A0 : S.Row p x0 h x1
  A1 : S.Row q x1 h x2
  A2 : S.Row p x2 h x3
  A3 : S.Row q x3 h x0
  B0 : S.Row q x0 x2 x1
  B1 : S.Row p x1 x3 x2
  B2 : S.Row q x2 x0 x3
  B3 : S.Row p x3 x1 x0
  Z0 : S.Row p h x0 x2
  Z1 : S.Row q h x1 x3
  ha0 : 0 ≤ a0
  ha1 : 0 ≤ a1
  ha2 : 0 ≤ a2
  ha3 : 0 ≤ a3
  hb0 : 0 ≤ b0
  hb1 : 0 ≤ b1
  hb2 : 0 ≤ b2
  hb3 : 0 ≤ b3
  hc0 : 0 ≤ c0
  hc1 : 0 ≤ c1
  hc2 : 0 ≤ c2
  hc3 : 0 ≤ c3
  hd0 : 0 ≤ d0
  hd1 : 0 ≤ d1
  hd2 : 0 ≤ d2
  hd3 : 0 ≤ d3
  hu0 : 0 ≤ u0
  hu1 : 0 ≤ u1
  hu2 : 0 ≤ u2
  hu3 : 0 ≤ u3
  eA0 : p + x0 = a0*h + b0*x1
  eA1 : q + x1 = a1*h + b1*x2
  eA2 : p + x2 = a2*h + b2*x3
  eA3 : q + x3 = a3*h + b3*x0
  eB0 : q + x0 = c0*x2 + d0*x1
  eB1 : p + x1 = c1*x3 + d1*x2
  eB2 : q + x2 = c2*x0 + d2*x3
  eB3 : p + x3 = c3*x1 + d3*x0
  eZ0 : p + h = u0*x0 + u2*x2
  eZ1 : q + h = u1*x1 + u3*x3
  cA0 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → p + x0 = X*h + I*x1 → 1 ≤ a0 ∧ 1 ≤ b0
  cA1 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → q + x1 = X*h + I*x2 → 1 ≤ a1 ∧ 1 ≤ b1
  cA2 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → p + x2 = X*h + I*x3 → 1 ≤ a2 ∧ 1 ≤ b2
  cA3 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → q + x3 = X*h + I*x0 → 1 ≤ a3 ∧ 1 ≤ b3
  cB0 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → q + x0 = X*x2 + I*x1 → 1 ≤ c0 ∧ 1 ≤ d0
  cB1 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → p + x1 = X*x3 + I*x2 → 1 ≤ c1 ∧ 1 ≤ d1
  cB2 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → q + x2 = X*x0 + I*x3 → 1 ≤ c2 ∧ 1 ≤ d2
  cB3 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → p + x3 = X*x1 + I*x0 → 1 ≤ c3 ∧ 1 ≤ d3
  cZ0 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → p + h = X*x0 + I*x2 → 1 ≤ u0 ∧ 1 ≤ u2
  cZ1 : ∀ X I : Int, 1 ≤ X → 1 ≤ I → q + h = X*x1 + I*x3 → 1 ≤ u1 ∧ 1 ≤ u3

/-- Rotation of the square with exchange of the layers. -/
theorem HubCfg.rot {p q h x0 x1 x2 x3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 u0 u1 u2 u3 : Int}
    (C : S.HubCfg p q h x0 x1 x2 x3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 u0 u1 u2 u3) :
    S.HubCfg q p h x1 x2 x3 x0 a1 a2 a3 a0 b1 b2 b3 b0 c1 c2 c3 c0 d1 d2 d3 d0 u1 u2 u3 u0 :=
  ⟨(⟨C.R.asym, C.R.nc, C.R.hp, C.R.hq, C.R.pq, C.R.ne, frameH C.R.frame, C.R.tour⟩ : S.Rig p q h x1 x2 x3 x0).swap,
   C.A1,
   C.A2,
   C.A3,
   C.A0,
   C.B1,
   C.B2,
   C.B3,
   C.B0,
   C.Z1,
   C.Z0.swap,
   C.ha1,
   C.ha2,
   C.ha3,
   C.ha0,
   C.hb1,
   C.hb2,
   C.hb3,
   C.hb0,
   C.hc1,
   C.hc2,
   C.hc3,
   C.hc0,
   C.hd1,
   C.hd2,
   C.hd3,
   C.hd0,
   C.hu1,
   C.hu2,
   C.hu3,
   C.hu0,
   (by have := C.eA1; omega),
   (by have := C.eA2; omega),
   (by have := C.eA3; omega),
   (by have := C.eA0; omega),
   (by have := C.eB1; omega),
   (by have := C.eB2; omega),
   (by have := C.eB3; omega),
   (by have := C.eB0; omega),
   (by have := C.eZ1; omega),
   (by have := C.eZ0; omega),
   C.cA1,
   C.cA2,
   C.cA3,
   C.cA0,
   C.cB1,
   C.cB2,
   C.cB3,
   C.cB0,
   C.cZ1,
   cohSwap C.cZ0⟩

/-- Replace the chosen word of the row `A3`. -/
theorem HubCfg.setA3 {p q h x0 x1 x2 x3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 u0 u1 u2 u3 a3' b3' : Int}
    (C : S.HubCfg p q h x0 x1 x2 x3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 u0 u1 u2 u3) (ha : 0 ≤ a3') (hb : 0 ≤ b3')
    (e : q + x3 = a3'*h + b3'*x0)
    (c : ∀ X I : Int, 1 ≤ X → 1 ≤ I → q + x3 = X*h + I*x0 → 1 ≤ a3' ∧ 1 ≤ b3') :
    S.HubCfg p q h x0 x1 x2 x3 a0 a1 a2 a3' b0 b1 b2 b3' c0 c1 c2 c3 d0 d1 d2 d3 u0 u1 u2 u3 :=
  ⟨C.R, C.A0, C.A1, C.A2, C.A3, C.B0, C.B1, C.B2, C.B3, C.Z0, C.Z1, C.ha0, C.ha1, C.ha2, ha, C.hb0, C.hb1, C.hb2, hb, C.hc0, C.hc1, C.hc2, C.hc3, C.hd0, C.hd1, C.hd2, C.hd3, C.hu0, C.hu1, C.hu2, C.hu3, C.eA0, C.eA1, C.eA2, e, C.eB0, C.eB1, C.eB2, C.eB3, C.eZ0, C.eZ1, C.cA0, C.cA1, C.cA2, c, C.cB0, C.cB1, C.cB2, C.cB3, C.cZ0, C.cZ1⟩

end
end P20.NS
