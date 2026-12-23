module

public import P20.NonAS.Exchange.Chain119

@[expose] public section

namespace P20.NS
open P20.Herzog
variable (S : NS) {c k g a b d : Int}

/-! Endpoint externals (E10 Doc 17, Doc 26–27 entry, §7.3).  An external whose
packet uses all three residual atoms is a pseudo-Frobenius element of
`⟨a,b,d⟩`, hence one of the two endpoints.  Each endpoint expression with a
negative coefficient on `w` turns a packet using `w` into a factorization of `K`
with a critical-minus-one pure coordinate, which no singleton cap allows. -/

/-- A singleton on `z` forbids `K-(C_z-1)z ∈ S`. -/
theorem capKill119 (t : S.PacketNG c k g) {z x y rz X Y s : Int}
    (hz : S.Atom z) (hx : S.Atom x) (hy : S.Atom y) (zx : z≠x)
    (p1 : 0<X) (q1 : 0<Y) (ez : rz*z=X*x+Y*y)
    (hs : S.ExternalNG g s) (sg : S.Single (S.F+c-s) z)
    (hm : S.mem (S.F+c-(rz-1)*z)) : False := by
  obtain ⟨m,_,_⟩ := t.packet s hs
  obtain ⟨u,u0,ur,eu⟩ := S.singleBelow119 m hz hx hy zx sg p1 q1 ez
  apply hs.1.1.1
  have := S.add hm (S.intMul119 hz.1 (show 0≤rz-1-u by omega))
  exact S.via this (by simp only [Int.sub_mul,Int.one_mul] at eu ⊢; omega)

/-- An endpoint external whose packet uses all three residual atoms excludes
every singleton external.  `end` selects the endpoint `h1` or `h2`. -/
theorem endNoSingle119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {p s z : Int} (hp : S.ExternalNG g p)
    (ep : p=-a+(x1-1)*b+(rd-1)*d ∨ p=-a+(rb-1)*b+(y1-1)*d)
    (ua : S.Uses (S.F+c-p) a) (ub : S.Uses (S.F+c-p) b) (ud : S.Uses (S.F+c-p) d)
    (hs : S.ExternalNG g s) (hz : z=a ∨ z=b ∨ z=d) (sg : S.Single (S.F+c-s) z) : False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have t := e.packet
  obtain ⟨⟨f2,f3⟩,⟨g2,g3⟩⟩ := endpoints ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  have mul := fun {w : Int} (hw : S.Atom w) {n : Int} (hn : 0≤n) => S.intMul119 hw.1 hn
  unfold Uses at ua ub ud
  rcases hz with h|h|h <;> subst h <;> rcases ep with h|h
  · -- h1 = (C_a-1)a-b+(δ2-1)d, packet uses b
    exact S.capKill119 t ha hb hd nd.2.2.1.1 p1 q1 e1 hs sg
      (S.via (S.add ub (mul hd (show 0≤y2-1 by omega))) (by omega))
  · -- h2 = (C_a-1)a+(β2-1)b-d, packet uses d
    exact S.capKill119 t ha hb hd nd.2.2.1.1 p1 q1 e1 hs sg
      (S.via (S.add ud (mul hb (show 0≤y3-1 by omega))) (by omega))
  · -- h1 = (α2-1)a+(C_b-1)b-d, packet uses d
    exact S.capKill119 t hb ha hd (Ne.symm nd.2.2.1.1) p2 q2 e2 hs sg
      (S.via (S.add ud (mul ha (show 0≤x3-1 by omega))) (by omega))
  · -- h2 = -a+(C_b-1)b+(δ1-1)d, packet uses a
    exact S.capKill119 t hb ha hd (Ne.symm nd.2.2.1.1) p2 q2 e2 hs sg
      (S.via (S.add ua (mul hd (show 0≤y1-1 by omega))) (by omega))
  · -- h1 = -a+(β1-1)b+(C_d-1)d, packet uses a
    exact S.capKill119 t hd ha hb (Ne.symm nd.2.2.1.2) p3 q3 e3 hs sg
      (S.via (S.add ua (mul hb (show 0≤x1-1 by omega))) (by omega))
  · -- h2 = (α1-1)a-b+(C_d-1)d, packet uses b
    exact S.capKill119 t hd ha hb (Ne.symm nd.2.2.1.2) p3 q3 e3 hs sg
      (S.via (S.add ub (mul ha (show 0≤x2-1 by omega))) (by omega))

/-- With both endpoints occupied by externals, no third external has a packet
using two residual atoms: it would complete along the third axis onto an
occupied endpoint. -/
theorem lineKill119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {p q r : Int} (hp : S.ExternalNG g p) (lp : p=-a+(x1-1)*b+(rd-1)*d)
    (hq : S.ExternalNG g q) (mq : q=-a+(rb-1)*b+(y1-1)*d)
    (hr : S.ExternalNG g r) (rp : r≠p) (rq : r≠q)
    (two : (S.Uses (S.F+c-r) a ∧ S.Uses (S.F+c-r) b) ∨ (S.Uses (S.F+c-r) a ∧ S.Uses (S.F+c-r) d) ∨
      (S.Uses (S.F+c-r) b ∧ S.Uses (S.F+c-r) d)) : False := by
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  obtain ⟨⟨f2,f3⟩,⟨g2,g3⟩⟩ := endpoints ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  have pf := fun {w : Int} (h : S.ExternalNG g w) => h.1.1
  have onLine : ∀ {z h : Int}, S.Atom z → (h=p ∨ h=q) → ∀ l : Int, 0≤l → r=h-l*z → False := by
    intro z h hz hh l l0' e'
    have hp' : S.PF (h-0*z) := by
      simp; rcases hh with h'|h' <;> subst h' <;> first | exact pf hp | exact pf hq
    have hr' : S.PF (h-l*z) := by rw [← e']; exact pf hr
    have := S.lineOne119 hz.1 hp' hr'
    have := hz.2.1
    rcases (show l=0 ∨ 1≤l by omega) with h'|h'
    · subst h'; simp at e'; rcases hh with h''|h'' <;> subst h'' <;> omega
    · have := Int.mul_le_mul_of_nonneg_right h' (Int.le_of_lt hz.2.1); simp at *; omega
  rcases two with ⟨ua,ub⟩|⟨ua,ud⟩|⟨ub,ud⟩
  · rcases S.slotExternal119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hr ua ub with
        ⟨l,l0',_,el⟩|⟨l,l0',_,el⟩
    · exact onLine hd (.inl rfl) l l0' (by omega)
    · exact onLine hd (.inr rfl) l l0' (by omega)
  · rcases S.slotExternal119 (S.exSwap119 e) (critSwap ca) cd cb q1 p1 p3 q3 p2 q2
      (by omega) e3 (by omega) hr ua ud with ⟨l,l0',_,el⟩|⟨l,l0',_,el⟩
    · exact onLine hb (.inr rfl) l l0' (by omega)
    · exact onLine hb (.inl rfl) l l0' (by omega)
  · rcases S.slotExternal119 (S.exRot119 e) (critSwap cb) (critSwap cd) ca q2 p2 q3 p3 p1 q1
      (by omega) (by omega) e1 hr ub ud with ⟨l,l0',_,el⟩|⟨l,l0',_,el⟩
    · exact onLine ha (.inl rfl) l l0' (by omega)
    · exact onLine ha (.inr rfl) l l0' (by omega)

end P20.NS
