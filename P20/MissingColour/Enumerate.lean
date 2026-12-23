module

public import P20.MissingColour.Layout

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
def Sum2 (a b c d : Int) := (0≤a ∧ a≤1) ∧ (0≤b ∧ b≤1) ∧ (0≤c ∧ c≤1) ∧ (0≤d ∧ d≤1) ∧ a+b+c+d=2
theorem either107 {a : Int} (h : 0≤a ∧ a≤1) : a=0 ∨ a=1 := by omega
theorem fixed01 {a b c d r : Int} (s : Sum2 a b c d) (h : a=r) (k : b=r) (e : r=0 ∨ r=1) : c=1-r ∧ d=1-r := by unfold Sum2 at s; omega
theorem fixed02 {a b c d r : Int} (s : Sum2 a b c d) (h : a=r) (k : c=r) (e : r=0 ∨ r=1) : b=1-r ∧ d=1-r := by unfold Sum2 at s; omega
theorem fixed03 {a b c d r : Int} (s : Sum2 a b c d) (h : a=r) (k : d=r) (e : r=0 ∨ r=1) : b=1-r ∧ c=1-r := by unfold Sum2 at s; omega
theorem fixed12 {a b c d r : Int} (s : Sum2 a b c d) (h : b=r) (k : c=r) (e : r=0 ∨ r=1) : a=1-r ∧ d=1-r := by unfold Sum2 at s; omega
theorem fixed13 {a b c d r : Int} (s : Sum2 a b c d) (h : b=r) (k : d=r) (e : r=0 ∨ r=1) : a=1-r ∧ c=1-r := by unfold Sum2 at s; omega
theorem fixed23 {a b c d r : Int} (s : Sum2 a b c d) (h : c=r) (k : d=r) (e : r=0 ∨ r=1) : a=1-r ∧ b=1-r := by unfold Sum2 at s; omega
def Matches107 (C : Prop) (r01 r02 r03 r04 r10 r12 r13 r14 r20 r21 r23 r24 r30 r31 r32 r34 r40 r41 r42 r43 : Int) :=
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=1 ∧ r13=1 ∧ r14=0 ∧ r20=1 ∧ r21=0 ∧ r23=0 ∧ r24=1 ∧ r30=1 ∧ r31=0 ∧ r32=0 ∧ r34=1 ∧ r40=0 ∧ r41=1 ∧ r42=0 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=1 ∧ r13=1 ∧ r14=0 ∧ r20=1 ∧ r21=0 ∧ r23=0 ∧ r24=1 ∧ r30=0 ∧ r31=1 ∧ r32=0 ∧ r34=1 ∧ r40=1 ∧ r41=0 ∧ r42=0 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=1 ∧ r13=1 ∧ r14=0 ∧ r20=0 ∧ r21=1 ∧ r23=0 ∧ r24=1 ∧ r30=1 ∧ r31=0 ∧ r32=0 ∧ r34=1 ∧ r40=1 ∧ r41=0 ∧ r42=0 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=1 ∧ r13=1 ∧ r14=0 ∧ r20=0 ∧ r21=0 ∧ r23=1 ∧ r24=1 ∧ r30=1 ∧ r31=0 ∧ r32=0 ∧ r34=1 ∧ r40=1 ∧ r41=1 ∧ r42=0 ∧ r43=0 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=1 ∧ r13=0 ∧ r14=1 ∧ r20=1 ∧ r21=0 ∧ r23=1 ∧ r24=0 ∧ r30=1 ∧ r31=0 ∧ r32=0 ∧ r34=1 ∧ r40=0 ∧ r41=1 ∧ r42=0 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=1 ∧ r13=0 ∧ r14=1 ∧ r20=1 ∧ r21=0 ∧ r23=1 ∧ r24=0 ∧ r30=0 ∧ r31=1 ∧ r32=0 ∧ r34=1 ∧ r40=1 ∧ r41=0 ∧ r42=0 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=1 ∧ r13=0 ∧ r14=1 ∧ r20=0 ∧ r21=1 ∧ r23=1 ∧ r24=0 ∧ r30=1 ∧ r31=0 ∧ r32=0 ∧ r34=1 ∧ r40=1 ∧ r41=0 ∧ r42=0 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=1 ∧ r13=0 ∧ r14=1 ∧ r20=0 ∧ r21=0 ∧ r23=1 ∧ r24=1 ∧ r30=1 ∧ r31=1 ∧ r32=0 ∧ r34=0 ∧ r40=1 ∧ r41=0 ∧ r42=0 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=1 ∧ r21=1 ∧ r23=0 ∧ r24=0 ∧ r30=1 ∧ r31=0 ∧ r32=0 ∧ r34=1 ∧ r40=0 ∧ r41=0 ∧ r42=1 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=1 ∧ r21=1 ∧ r23=0 ∧ r24=0 ∧ r30=0 ∧ r31=0 ∧ r32=1 ∧ r34=1 ∧ r40=1 ∧ r41=0 ∧ r42=0 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=1 ∧ r21=0 ∧ r23=1 ∧ r24=0 ∧ r30=1 ∧ r31=0 ∧ r32=0 ∧ r34=1 ∧ r40=0 ∧ r41=1 ∧ r42=1 ∧ r43=0 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=1 ∧ r21=0 ∧ r23=1 ∧ r24=0 ∧ r30=0 ∧ r31=1 ∧ r32=0 ∧ r34=1 ∧ r40=1 ∧ r41=0 ∧ r42=1 ∧ r43=0 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=1 ∧ r21=0 ∧ r23=1 ∧ r24=0 ∧ r30=0 ∧ r31=0 ∧ r32=1 ∧ r34=1 ∧ r40=1 ∧ r41=1 ∧ r42=0 ∧ r43=0 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=1 ∧ r21=0 ∧ r23=0 ∧ r24=1 ∧ r30=1 ∧ r31=1 ∧ r32=0 ∧ r34=0 ∧ r40=0 ∧ r41=0 ∧ r42=1 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=1 ∧ r21=0 ∧ r23=0 ∧ r24=1 ∧ r30=1 ∧ r31=0 ∧ r32=1 ∧ r34=0 ∧ r40=0 ∧ r41=1 ∧ r42=0 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=1 ∧ r21=0 ∧ r23=0 ∧ r24=1 ∧ r30=0 ∧ r31=1 ∧ r32=1 ∧ r34=0 ∧ r40=1 ∧ r41=0 ∧ r42=0 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=0 ∧ r21=1 ∧ r23=1 ∧ r24=0 ∧ r30=1 ∧ r31=0 ∧ r32=0 ∧ r34=1 ∧ r40=1 ∧ r41=0 ∧ r42=1 ∧ r43=0 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=0 ∧ r21=1 ∧ r23=0 ∧ r24=1 ∧ r30=1 ∧ r31=0 ∧ r32=1 ∧ r34=0 ∧ r40=1 ∧ r41=0 ∧ r42=0 ∧ r43=1 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=0 ∧ r21=0 ∧ r23=1 ∧ r24=1 ∧ r30=1 ∧ r31=1 ∧ r32=0 ∧ r34=0 ∧ r40=1 ∧ r41=0 ∧ r42=1 ∧ r43=0 → C) ∧
  (r01=1 ∧ r02=1 ∧ r03=0 ∧ r04=0 ∧ r10=0 ∧ r12=0 ∧ r13=1 ∧ r14=1 ∧ r20=0 ∧ r21=0 ∧ r23=1 ∧ r24=1 ∧ r30=1 ∧ r31=0 ∧ r32=1 ∧ r34=0 ∧ r40=1 ∧ r41=1 ∧ r42=0 ∧ r43=0 → C)
theorem enumerate107 {C : Prop} (r01 r02 r03 r04 r10 r12 r13 r14 r20 r21 r23 r24 r30 r31 r32 r34 r40 r41 r42 r43 : Int)
    (bounds : (0≤r01 ∧ r01≤1) ∧ (0≤r02 ∧ r02≤1) ∧ (0≤r03 ∧ r03≤1) ∧ (0≤r04 ∧ r04≤1) ∧ (0≤r10 ∧ r10≤1) ∧ (0≤r12 ∧ r12≤1) ∧ (0≤r13 ∧ r13≤1) ∧ (0≤r14 ∧ r14≤1) ∧ (0≤r20 ∧ r20≤1) ∧ (0≤r21 ∧ r21≤1) ∧ (0≤r23 ∧ r23≤1) ∧ (0≤r24 ∧ r24≤1) ∧ (0≤r30 ∧ r30≤1) ∧ (0≤r31 ∧ r31≤1) ∧ (0≤r32 ∧ r32≤1) ∧ (0≤r34 ∧ r34≤1) ∧ (0≤r40 ∧ r40≤1) ∧ (0≤r41 ∧ r41≤1) ∧ (0≤r42 ∧ r42≤1) ∧ (0≤r43 ∧ r43≤1))
    (o0 : r01+r02+r03+r04=2)
    (i0 : r10+r20+r30+r40=2)
    (o1 : r10+r12+r13+r14=2)
    (i1 : r01+r21+r31+r41=2)
    (o2 : r20+r21+r23+r24=2)
    (i2 : r02+r12+r32+r42=2)
    (o3 : r30+r31+r32+r34=2)
    (i3 : r03+r13+r23+r43=2)
    (o4 : r40+r41+r42+r43=2)
    (i4 : r04+r14+r24+r34=2)
    (u : r01=1) (v : r02=1) (w : r10=0) (m : Matches107 C r01 r02 r03 r04 r10 r12 r13 r14 r20 r21 r23 r24 r30 r31 r32 r34 r40 r41 r42 r43) : C := by
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15,m16,m17,m18,m19⟩ := m
  obtain ⟨br01,br02,br03,br04,br10,br12,br13,br14,br20,br21,br23,br24,br30,br31,br32,br34,br40,br41,br42,br43⟩ := bounds
  have so0 : Sum2 r01 r02 r03 r04 := ⟨br01,br02,br03,br04,o0⟩
  have si0 : Sum2 r10 r20 r30 r40 := ⟨br10,br20,br30,br40,i0⟩
  have so1 : Sum2 r10 r12 r13 r14 := ⟨br10,br12,br13,br14,o1⟩
  have si1 : Sum2 r01 r21 r31 r41 := ⟨br01,br21,br31,br41,i1⟩
  have so2 : Sum2 r20 r21 r23 r24 := ⟨br20,br21,br23,br24,o2⟩
  have si2 : Sum2 r02 r12 r32 r42 := ⟨br02,br12,br32,br42,i2⟩
  have so3 : Sum2 r30 r31 r32 r34 := ⟨br30,br31,br32,br34,o3⟩
  have si3 : Sum2 r03 r13 r23 r43 := ⟨br03,br13,br23,br43,i3⟩
  have so4 : Sum2 r40 r41 r42 r43 := ⟨br40,br41,br42,br43,o4⟩
  have si4 : Sum2 r04 r14 r24 r34 := ⟨br04,br14,br24,br34,i4⟩
  have hr01 := u
  have hr02 := v
  have hr10 := w
  have hr03 : r03=0 := (fixed01 so0 hr01 hr02 (.inr rfl)).1
  have hr04 : r04=0 := (fixed01 so0 hr01 hr02 (.inr rfl)).2
  rcases either107 br23 with hr23|hr23
  · skip
    have hr13 : r13=1 := (fixed02 si3 hr03 hr23 (.inl rfl)).1
    have hr43 : r43=1 := (fixed02 si3 hr03 hr23 (.inl rfl)).2
    rcases either107 br21 with hr21|hr21
    · skip
      have hr20 : r20=1 := (fixed12 so2 hr21 hr23 (.inl rfl)).1
      have hr24 : r24=1 := (fixed12 so2 hr21 hr23 (.inl rfl)).2
      rcases either107 br12 with hr12|hr12
      · skip
        have hr14 : r14=1 := (fixed01 so1 hr10 hr12 (.inl rfl)).2
        have hr34 : r34=0 := (fixed12 si4 hr14 hr24 (.inr rfl)).2
        rcases either107 br30 with hr30|hr30
        · skip
          have hr40 : r40=1 := (fixed02 si0 hr10 hr30 (.inl rfl)).2
          have hr31 : r31=1 := (fixed03 so3 hr30 hr34 (.inl rfl)).1
          have hr32 : r32=1 := (fixed03 so3 hr30 hr34 (.inl rfl)).2
          have hr41 : r41=0 := (fixed03 so4 hr40 hr43 (.inr rfl)).1
          have hr42 : r42=0 := (fixed03 so4 hr40 hr43 (.inr rfl)).2
          exact m15 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
        · skip
          have hr40 : r40=0 := (fixed12 si0 hr20 hr30 (.inr rfl)).2
          rcases either107 br31 with hr31|hr31
          · skip
            have hr41 : r41=1 := (fixed12 si1 hr21 hr31 (.inl rfl)).2
            have hr32 : r32=1 := (fixed13 so3 hr31 hr34 (.inl rfl)).2
            have hr42 : r42=0 := (fixed13 so4 hr41 hr43 (.inr rfl)).2
            exact m14 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
          · skip
            have hr41 : r41=0 := (fixed02 si1 hr01 hr31 (.inr rfl)).2
            have hr32 : r32=0 := (fixed01 so3 hr30 hr31 (.inr rfl)).1
            have hr42 : r42=1 := (fixed01 so4 hr40 hr41 (.inl rfl)).1
            exact m13 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
      · skip
        have hr14 : r14=0 := (fixed12 so1 hr12 hr13 (.inr rfl)).2
        have hr32 : r32=0 := (fixed01 si2 hr02 hr12 (.inr rfl)).1
        have hr42 : r42=0 := (fixed01 si2 hr02 hr12 (.inr rfl)).2
        have hr34 : r34=1 := (fixed01 si4 hr04 hr14 (.inl rfl)).2
        rcases either107 br30 with hr30|hr30
        · skip
          have hr40 : r40=1 := (fixed02 si0 hr10 hr30 (.inl rfl)).2
          have hr31 : r31=1 := (fixed02 so3 hr30 hr32 (.inl rfl)).1
          have hr41 : r41=0 := (fixed03 so4 hr40 hr43 (.inr rfl)).1
          exact m1 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
        · skip
          have hr40 : r40=0 := (fixed12 si0 hr20 hr30 (.inr rfl)).2
          have hr31 : r31=0 := (fixed03 so3 hr30 hr34 (.inr rfl)).1
          have hr41 : r41=1 := (fixed02 so4 hr40 hr42 (.inl rfl)).1
          exact m0 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
    · skip
      have hr31 : r31=0 := (fixed01 si1 hr01 hr21 (.inr rfl)).1
      have hr41 : r41=0 := (fixed01 si1 hr01 hr21 (.inr rfl)).2
      rcases either107 br20 with hr20|hr20
      · skip
        have hr30 : r30=1 := (fixed01 si0 hr10 hr20 (.inl rfl)).1
        have hr40 : r40=1 := (fixed01 si0 hr10 hr20 (.inl rfl)).2
        have hr24 : r24=1 := (fixed02 so2 hr20 hr23 (.inl rfl)).2
        have hr42 : r42=0 := (fixed03 so4 hr40 hr43 (.inr rfl)).2
        rcases either107 br12 with hr12|hr12
        · skip
          have hr14 : r14=1 := (fixed01 so1 hr10 hr12 (.inl rfl)).2
          have hr32 : r32=1 := (fixed13 si2 hr12 hr42 (.inl rfl)).2
          have hr34 : r34=0 := (fixed02 so3 hr30 hr32 (.inr rfl)).2
          exact m17 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
        · skip
          have hr14 : r14=0 := (fixed12 so1 hr12 hr13 (.inr rfl)).2
          have hr32 : r32=0 := (fixed01 si2 hr02 hr12 (.inr rfl)).1
          have hr34 : r34=1 := (fixed12 so3 hr31 hr32 (.inl rfl)).2
          exact m2 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
      · skip
        have hr24 : r24=0 := (fixed01 so2 hr20 hr21 (.inr rfl)).2
        have hr14 : r14=1 := (fixed02 si4 hr04 hr24 (.inl rfl)).1
        have hr34 : r34=1 := (fixed02 si4 hr04 hr24 (.inl rfl)).2
        have hr12 : r12=0 := (fixed23 so1 hr13 hr14 (.inr rfl)).2
        rcases either107 br30 with hr30|hr30
        · skip
          have hr40 : r40=1 := (fixed02 si0 hr10 hr30 (.inl rfl)).2
          have hr32 : r32=1 := (fixed01 so3 hr30 hr31 (.inl rfl)).1
          have hr42 : r42=0 := (fixed03 so4 hr40 hr43 (.inr rfl)).2
          exact m9 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
        · skip
          have hr40 : r40=0 := (fixed12 si0 hr20 hr30 (.inr rfl)).2
          have hr32 : r32=0 := (fixed03 so3 hr30 hr34 (.inr rfl)).2
          have hr42 : r42=1 := (fixed01 so4 hr40 hr41 (.inl rfl)).1
          exact m8 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
  · skip
    rcases either107 br12 with hr12|hr12
    · skip
      have hr13 : r13=1 := (fixed01 so1 hr10 hr12 (.inl rfl)).1
      have hr14 : r14=1 := (fixed01 so1 hr10 hr12 (.inl rfl)).2
      have hr43 : r43=0 := (fixed12 si3 hr13 hr23 (.inr rfl)).2
      rcases either107 br20 with hr20|hr20
      · skip
        have hr30 : r30=1 := (fixed01 si0 hr10 hr20 (.inl rfl)).1
        have hr40 : r40=1 := (fixed01 si0 hr10 hr20 (.inl rfl)).2
        rcases either107 br21 with hr21|hr21
        · skip
          have hr24 : r24=1 := (fixed01 so2 hr20 hr21 (.inl rfl)).2
          have hr34 : r34=0 := (fixed12 si4 hr14 hr24 (.inr rfl)).2
          rcases either107 br31 with hr31|hr31
          · skip
            have hr41 : r41=1 := (fixed12 si1 hr21 hr31 (.inl rfl)).2
            have hr32 : r32=1 := (fixed13 so3 hr31 hr34 (.inl rfl)).2
            have hr42 : r42=0 := (fixed01 so4 hr40 hr41 (.inr rfl)).1
            exact m19 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
          · skip
            have hr41 : r41=0 := (fixed02 si1 hr01 hr31 (.inr rfl)).2
            have hr32 : r32=0 := (fixed01 so3 hr30 hr31 (.inr rfl)).1
            have hr42 : r42=1 := (fixed13 so4 hr41 hr43 (.inl rfl)).2
            exact m18 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
        · skip
          have hr31 : r31=0 := (fixed01 si1 hr01 hr21 (.inr rfl)).1
          have hr41 : r41=0 := (fixed01 si1 hr01 hr21 (.inr rfl)).2
          have hr24 : r24=0 := (fixed12 so2 hr21 hr23 (.inr rfl)).2
          have hr42 : r42=1 := (fixed13 so4 hr41 hr43 (.inl rfl)).2
          have hr34 : r34=1 := (fixed02 si4 hr04 hr24 (.inl rfl)).2
          have hr32 : r32=0 := (fixed03 si2 hr02 hr42 (.inr rfl)).2
          exact m16 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
      · skip
        have hr21 : r21=0 := (fixed02 so2 hr20 hr23 (.inr rfl)).1
        have hr24 : r24=0 := (fixed02 so2 hr20 hr23 (.inr rfl)).2
        have hr34 : r34=1 := (fixed02 si4 hr04 hr24 (.inl rfl)).2
        rcases either107 br30 with hr30|hr30
        · skip
          have hr40 : r40=1 := (fixed02 si0 hr10 hr30 (.inl rfl)).2
          rcases either107 br31 with hr31|hr31
          · skip
            have hr41 : r41=1 := (fixed12 si1 hr21 hr31 (.inl rfl)).2
            have hr32 : r32=1 := (fixed01 so3 hr30 hr31 (.inl rfl)).1
            have hr42 : r42=0 := (fixed01 so4 hr40 hr41 (.inr rfl)).1
            exact m12 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
          · skip
            have hr41 : r41=0 := (fixed02 si1 hr01 hr31 (.inr rfl)).2
            have hr32 : r32=0 := (fixed13 so3 hr31 hr34 (.inr rfl)).2
            have hr42 : r42=1 := (fixed13 so4 hr41 hr43 (.inl rfl)).2
            exact m11 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
        · skip
          have hr40 : r40=0 := (fixed12 si0 hr20 hr30 (.inr rfl)).2
          have hr31 : r31=0 := (fixed03 so3 hr30 hr34 (.inr rfl)).1
          have hr32 : r32=0 := (fixed03 so3 hr30 hr34 (.inr rfl)).2
          have hr41 : r41=1 := (fixed03 so4 hr40 hr43 (.inl rfl)).1
          have hr42 : r42=1 := (fixed03 so4 hr40 hr43 (.inl rfl)).2
          exact m10 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
    · skip
      have hr32 : r32=0 := (fixed01 si2 hr02 hr12 (.inr rfl)).1
      have hr42 : r42=0 := (fixed01 si2 hr02 hr12 (.inr rfl)).2
      rcases either107 br20 with hr20|hr20
      · skip
        have hr30 : r30=1 := (fixed01 si0 hr10 hr20 (.inl rfl)).1
        have hr40 : r40=1 := (fixed01 si0 hr10 hr20 (.inl rfl)).2
        rcases either107 br13 with hr13|hr13
        · skip
          have hr14 : r14=1 := (fixed02 so1 hr10 hr13 (.inl rfl)).2
          have hr43 : r43=1 := (fixed01 si3 hr03 hr13 (.inl rfl)).2
          have hr41 : r41=0 := (fixed03 so4 hr40 hr43 (.inr rfl)).1
          rcases either107 br21 with hr21|hr21
          · skip
            have hr31 : r31=1 := (fixed13 si1 hr21 hr41 (.inl rfl)).2
            have hr24 : r24=1 := (fixed01 so2 hr20 hr21 (.inl rfl)).2
            have hr34 : r34=0 := (fixed01 so3 hr30 hr31 (.inr rfl)).2
            exact m7 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
          · skip
            have hr31 : r31=0 := (fixed01 si1 hr01 hr21 (.inr rfl)).1
            have hr24 : r24=0 := (fixed12 so2 hr21 hr23 (.inr rfl)).2
            have hr34 : r34=1 := (fixed12 so3 hr31 hr32 (.inl rfl)).2
            exact m6 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
        · skip
          have hr14 : r14=0 := (fixed12 so1 hr12 hr13 (.inr rfl)).2
          have hr43 : r43=0 := (fixed12 si3 hr13 hr23 (.inr rfl)).2
          have hr41 : r41=1 := (fixed23 so4 hr42 hr43 (.inl rfl)).2
          have hr24 : r24=1 := (fixed01 si4 hr04 hr14 (.inl rfl)).1
          have hr34 : r34=1 := (fixed01 si4 hr04 hr14 (.inl rfl)).2
          have hr21 : r21=0 := (fixed03 si1 hr01 hr41 (.inr rfl)).1
          have hr31 : r31=0 := (fixed03 si1 hr01 hr41 (.inr rfl)).2
          exact m3 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
      · skip
        have hr21 : r21=0 := (fixed02 so2 hr20 hr23 (.inr rfl)).1
        have hr24 : r24=0 := (fixed02 so2 hr20 hr23 (.inr rfl)).2
        have hr14 : r14=1 := (fixed02 si4 hr04 hr24 (.inl rfl)).1
        have hr34 : r34=1 := (fixed02 si4 hr04 hr24 (.inl rfl)).2
        have hr13 : r13=0 := (fixed13 so1 hr12 hr14 (.inr rfl)).2
        have hr43 : r43=1 := (fixed01 si3 hr03 hr13 (.inl rfl)).2
        rcases either107 br30 with hr30|hr30
        · skip
          have hr40 : r40=1 := (fixed02 si0 hr10 hr30 (.inl rfl)).2
          have hr31 : r31=1 := (fixed02 so3 hr30 hr32 (.inl rfl)).1
          have hr41 : r41=0 := (fixed03 so4 hr40 hr43 (.inr rfl)).1
          exact m5 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
        · skip
          have hr40 : r40=0 := (fixed12 si0 hr20 hr30 (.inr rfl)).2
          have hr31 : r31=0 := (fixed03 so3 hr30 hr34 (.inr rfl)).1
          have hr41 : r41=1 := (fixed02 so4 hr40 hr42 (.inl rfl)).1
          exact m4 ⟨hr01,hr02,hr03,hr04,hr10,hr12,hr13,hr14,hr20,hr21,hr23,hr24,hr30,hr31,hr32,hr34,hr40,hr41,hr42,hr43⟩
end P20.NS
