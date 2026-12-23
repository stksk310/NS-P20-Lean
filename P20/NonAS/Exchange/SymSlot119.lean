module

public import P20.NonAS.Exchange.SymNF119

@[expose] public section

namespace P20.Herzog

/-! Pure coordinate arithmetic of the symmetric exchange case.

`K=(i0,j0,κ)` is the normal form of the source level; an external PF label
`p=(ip,jp,lp)` and its packet `X=K-p=(ix,jx,lx)` are in normal form.  The
deletion rule and CORE become the linear facts collected in `ExtC`.  Every
external sits in one of four slots, a slot holds at most one external, and each
of the four ways to fill three slots makes all three residual pair sums divide
`K` or a packet (and excludes `a+b=n·d`). -/

structure Par (ra rb rd γ ε i0 j0 κ : Int) : Prop where
  ra2 : 2≤ra
  rb2 : 2≤rb
  rd2 : 2≤rd
  g0 : 0≤γ
  g1 : γ<ra
  e0 : 0≤ε
  i0a : 0≤i0
  i0b : i0<ra
  k0a : 0≤κ
  k0b : κ<rd
  j0a : 0≤j0

/-- The coordinate facts of one external. -/
structure ExtC (ra rb rd γ ε i0 j0 κ ip jp lp ix jx lx : Int) : Prop where
  rp : 0≤ip ∧ ip<ra ∧ 0≤lp ∧ lp<rd
  rx : 0≤ix ∧ ix<ra ∧ 0≤lx ∧ lx<rd
  sum : (lx+lp-κ=0 ∧ ((ix+ip-i0=0 ∧ jx+jp-j0=0) ∨ (ix+ip-i0=ra ∧ jx+jp-j0=-rb) ∨
          (ix+ip-i0=2*ra ∧ jx+jp-j0=-2*rb))) ∨
        (lx+lp-κ=rd ∧ ((ix+ip-i0=-γ ∧ jx+jp-j0=-ε) ∨ (ix+ip-i0=ra-γ ∧ jx+jp-j0=-rb-ε) ∨
          (ix+ip-i0=2*ra-γ ∧ jx+jp-j0=-2*rb-ε)))
  gap : jp≤-1
  xm : 0≤jx
  db : 1≤jx → 0≤jp+1
  da : (1≤ix ∨ (ix=0 ∧ rb≤jx)) → (ip=ra-1 ∧ 0≤jp+rb)
  dd : (1≤lx ∨ (lx=0 ∧ γ≤ix ∧ ε≤jx) ∨ (lx=0 ∧ ix<γ ∧ ε+rb≤jx)) →
       (lp=rd-1 ∧ ((ip+γ<ra ∧ 0≤jp+ε) ∨ (ra≤ip+γ ∧ 0≤jp+ε+rb)))
  pos : ¬(ix=0 ∧ jx=0 ∧ lx=0)
  na : ¬(ix=1 ∧ jx=0 ∧ lx=0)
  nb : ¬(ix=0 ∧ jx=1 ∧ lx=0)
  nd : ¬(ix=0 ∧ jx=0 ∧ lx=1)

def S1 (ra i0 κ ip lp ix lx jx jp j0 rb : Int) : Prop :=
  ix=i0+1 ∧ lx=0 ∧ ip=ra-1 ∧ lp=κ ∧ jx+jp=j0-rb
def S2 (ra rd κ ip lp ix lx : Int) : Prop := 1≤ix ∧ lx=κ+1 ∧ ip=ra-1 ∧ lp=rd-1
def S3 (i0 j0 κ ip jp lp ix jx lx : Int) : Prop :=
  ix=0 ∧ lx=0 ∧ ip=i0 ∧ lp=κ ∧ jp=-1 ∧ jx=j0+1
def S4 (rd κ lp ix lx : Int) : Prop := ix=0 ∧ lx=κ+1 ∧ lp=rd-1

variable {ra rb rd γ ε i0 j0 κ : Int}

/-- Every external lies in one of the four slots. -/
theorem slot (P : Par ra rb rd γ ε i0 j0 κ) {ip jp lp ix jx lx : Int}
    (h : ExtC ra rb rd γ ε i0 j0 κ ip jp lp ix jx lx) :
    S1 ra i0 κ ip lp ix lx jx jp j0 rb ∨ S2 ra rd κ ip lp ix lx ∨
    S3 i0 j0 κ ip jp lp ix jx lx ∨ S4 rd κ lp ix lx := by
  have := P.ra2; have := P.rb2; have := P.rd2; have := P.g0; have := P.g1; have := P.e0
  have := P.i0a; have := P.i0b; have := P.k0a; have := P.k0b; have := P.j0a
  obtain ⟨p1,p2,p3,p4⟩ := h.rp
  obtain ⟨x1,x2,x3,x4⟩ := h.rx
  have := h.gap; have := h.xm; have := h.pos
  unfold S1 S2 S3 S4
  by_cases ix1 : 1≤ix
  · obtain ⟨ea,_⟩ := h.da (.inl ix1)
    by_cases lx1 : 1≤lx
    · obtain ⟨ed,_⟩ := h.dd (.inl lx1)
      right; left
      rcases h.sum with ⟨s1,s2⟩|⟨s1,s2⟩ <;> omega
    · left
      rcases h.sum with ⟨s1,s2|s2|s2⟩|⟨s1,s2⟩ <;> omega
  · by_cases lx1 : 1≤lx
    · obtain ⟨ed,_⟩ := h.dd (.inl lx1)
      right; right; right
      rcases h.sum with ⟨s1,s2⟩|⟨s1,s2⟩ <;> omega
    · right; right; left
      have j1 : 1≤jx := by omega
      have := h.db j1
      rcases h.sum with ⟨s1,s2|s2|s2⟩|⟨s1,s2⟩ <;> omega

/-- A slot holds at most one external. -/
theorem sameSlot (P : Par ra rb rd γ ε i0 j0 κ) {ip jp lp ix jx lx iq jq lq iy jy ly : Int}
    (h : ExtC ra rb rd γ ε i0 j0 κ ip jp lp ix jx lx)
    (k : ExtC ra rb rd γ ε i0 j0 κ iq jq lq iy jy ly)
    (same : (S1 ra i0 κ ip lp ix lx jx jp j0 rb ∧ S1 ra i0 κ iq lq iy ly jy jq j0 rb) ∨
      (S2 ra rd κ ip lp ix lx ∧ S2 ra rd κ iq lq iy ly) ∨
      (S3 i0 j0 κ ip jp lp ix jx lx ∧ S3 i0 j0 κ iq jq lq iy jy ly) ∨
      (S4 rd κ lp ix lx ∧ S4 rd κ lq iy ly)) :
    ip=iq ∧ jp=jq ∧ lp=lq := by
  have := P.ra2; have := P.rb2; have := P.rd2; have := P.g0; have := P.g1; have := P.e0
  have := P.i0a; have := P.i0b; have := P.k0a; have := P.k0b; have := P.j0a
  obtain ⟨p1,p2,p3,p4⟩ := h.rp
  obtain ⟨x1,x2,x3,x4⟩ := h.rx
  obtain ⟨q1,q2,q3,q4⟩ := k.rp
  obtain ⟨y1,y2,y3,y4⟩ := k.rx
  have := h.gap; have := h.xm; have := h.db
  have := k.gap; have := k.xm; have := k.db
  unfold S1 S2 S3 S4 at same
  rcases h.sum with ⟨s1,s2|s2|s2⟩|⟨s1,s2|s2|s2⟩ <;>
    rcases k.sum with ⟨t1,t2|t2|t2⟩|⟨t1,t2|t2|t2⟩ <;> omega

/-- The deletion premise at `d`, evaluated on a packet `(x,y,z)`. -/
def DP (γ ε rb x y z : Int) : Prop := 1≤z ∨ (z=0 ∧ γ≤x ∧ ε≤y) ∨ (z=0 ∧ x<γ ∧ ε+rb≤y)

/-- Configuration A: slots 1,3,4.  `K` contains `a+b+d` and `a+b≠n·d`. -/
theorem configA (P : Par ra rb rd γ ε i0 j0 κ)
    {ip1 jp1 lp1 ix1 jx1 lx1 ip3 jp3 lp3 ix3 jx3 lx3 ip4 jp4 lp4 ix4 jx4 lx4 : Int}
    (h1 : ExtC ra rb rd γ ε i0 j0 κ ip1 jp1 lp1 ix1 jx1 lx1) (s1 : S1 ra i0 κ ip1 lp1 ix1 lx1 jx1 jp1 j0 rb)
    (h3 : ExtC ra rb rd γ ε i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3) (s3 : S3 i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3)
    (h4 : ExtC ra rb rd γ ε i0 j0 κ ip4 jp4 lp4 ix4 jx4 lx4) (s4 : S4 rd κ lp4 ix4 lx4)
    (c1 : ∀ M N : Int, ip3+1+ip1-i0=M*ra+N*γ → jp3+jp1+1-j0=-(M*rb)+N*ε →
      lp3+lp1-κ=-(N*rd) → (1≤ix3 ∨ (ix3=0 ∧ rb≤jx3)))
    (c2 : ∀ M N : Int, ip1+ip4+1-i0=M*ra+N*γ → jp1+jp4-j0=-(M*rb)+N*ε →
      lp1+1+lp4-κ=-(N*rd) → DP γ ε rb ix1 jx1 lx1) :
    1≤i0 ∧ 1≤j0 ∧ 1≤κ ∧ ¬(γ=1 ∧ ε=1) := by
  have := P.ra2; have := P.rb2; have := P.rd2; have := P.g0; have := P.g1; have := P.e0
  have := P.i0a; have := P.i0b; have := P.k0a; have := P.k0b; have := P.j0a
  unfold S1 at s1; unfold S3 at s3; unfold S4 at s4
  obtain ⟨s1a,s1b,s1c,s1d,s1e⟩ := s1
  obtain ⟨s3a,s3b,s3c,s3d,s3e,s3f⟩ := s3
  obtain ⟨s4a,s4b,s4c⟩ := s4
  obtain ⟨x1,x2,x3,x4⟩ := h4.rx
  obtain ⟨y1,y2,y3,y4⟩ := h1.rx
  obtain ⟨z1,z2,z3,z4⟩ := h3.rx
  obtain ⟨w1,w2,w3,w4⟩ := h4.rp
  obtain ⟨v1,v2,v3,v4⟩ := h1.rp
  obtain ⟨u1,u2,u3,u4⟩ := h3.rp
  have := h1.gap; have := h1.xm; have := h1.db; have := h1.na
  have := h3.nb; have := h4.gap; have := h4.xm; have := h4.db
  have a3 : ¬ (rb≤jx3) := fun h => by have := (h3.da (.inr ⟨s3a,h⟩)).1; omega
  have j1 : jx1=0 := by omega
  have d1 : ¬ DP γ ε rb ix1 jx1 lx1 := fun h => by have := (h1.dd h).1; omega
  have k1 : 1≤κ := by
    apply Classical.byContradiction; intro k
    rcases c1 1 0 (by omega) (by omega) (by omega) with h|h <;> omega
  refine ⟨by omega,by omega,k1,?_⟩
  rintro ⟨g1,e1⟩
  subst g1; subst e1
  have d4 := (h4.dd (.inl (by omega))).2
  have ip : ip4=i0-1 := by rcases h4.sum with ⟨s,t|t|t⟩|⟨s,t|t|t⟩ <;> omega
  have jp : jp4=-1 := by omega
  exact d1 (c2 1 (-1) (by omega) (by omega) (by omega))

/-- Configuration B: slots 1,2,3. -/
theorem configB (P : Par ra rb rd γ ε i0 j0 κ)
    {ip1 jp1 lp1 ix1 jx1 lx1 ip2 jp2 lp2 ix2 jx2 lx2 ip3 jp3 lp3 ix3 jx3 lx3 : Int}
    (h1 : ExtC ra rb rd γ ε i0 j0 κ ip1 jp1 lp1 ix1 jx1 lx1) (s1 : S1 ra i0 κ ip1 lp1 ix1 lx1 jx1 jp1 j0 rb)
    (h2 : ExtC ra rb rd γ ε i0 j0 κ ip2 jp2 lp2 ix2 jx2 lx2) (s2 : S2 ra rd κ ip2 lp2 ix2 lx2)
    (h3 : ExtC ra rb rd γ ε i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3) (s3 : S3 i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3)
    (c1 : ∀ M N : Int, ip3+1+ip1-i0=M*ra+N*γ → jp3+jp1+1-j0=-(M*rb)+N*ε →
      lp3+lp1-κ=-(N*rd) → (1≤ix3 ∨ (ix3=0 ∧ rb≤jx3)))
    (c2 : ∀ M N : Int, ip3+ip2-i0=M*ra+N*γ → jp3+jp2+1-j0=-(M*rb)+N*ε →
      lp3+1+lp2-κ=-(N*rd) → DP γ ε rb ix3 jx3 lx3) :
    1≤i0 ∧ 1≤j0 ∧ 1≤κ ∧ ¬(γ=1 ∧ ε=1) := by
  have := P.ra2; have := P.rb2; have := P.rd2; have := P.g0; have := P.g1; have := P.e0
  have := P.i0a; have := P.i0b; have := P.k0a; have := P.k0b; have := P.j0a
  unfold S1 at s1; unfold S2 at s2; unfold S3 at s3
  obtain ⟨s1a,s1b,s1c,s1d,s1e⟩ := s1
  obtain ⟨s2a,s2b,s2c,s2d⟩ := s2
  obtain ⟨s3a,s3b,s3c,s3d,s3e,s3f⟩ := s3
  obtain ⟨x1,x2,x3,x4⟩ := h2.rx
  obtain ⟨y1,y2,y3,y4⟩ := h1.rx
  obtain ⟨z1,z2,z3,z4⟩ := h3.rx
  obtain ⟨w1,w2,w3,w4⟩ := h2.rp
  obtain ⟨v1,v2,v3,v4⟩ := h1.rp
  obtain ⟨u1,u2,u3,u4⟩ := h3.rp
  have := h1.gap; have := h1.xm; have := h1.db; have := h1.na
  have := h3.nb; have := h2.gap; have := h2.xm; have := h2.db
  have a3 : ¬ (rb≤jx3) := fun h => by have := (h3.da (.inr ⟨s3a,h⟩)).1; omega
  have j1 : jx1=0 := by omega
  have d3 : ¬ DP γ ε rb ix3 jx3 lx3 := fun h => by have := (h3.dd h).1; omega
  have k1 : 1≤κ := by
    apply Classical.byContradiction; intro k
    rcases c1 1 0 (by omega) (by omega) (by omega) with h|h <;> omega
  refine ⟨by omega,by omega,k1,?_⟩
  rintro ⟨g1,e1⟩
  subst g1; subst e1
  have ix : ix2=i0 ∧ jx2+jp2-j0=-rb-1 := by
    rcases h2.sum with ⟨s,t|t|t⟩|⟨s,t|t|t⟩ <;> omega
  have jp : jp2=j0-rb-1 := by omega
  exact d3 (c2 1 (-1) (by omega) (by omega) (by omega))

/-- Configuration C: slots 1,2,4. -/
theorem configC (P : Par ra rb rd γ ε i0 j0 κ)
    {ip1 jp1 lp1 ix1 jx1 lx1 ip2 jp2 lp2 ix2 jx2 lx2 ip4 jp4 lp4 ix4 jx4 lx4 : Int}
    (h1 : ExtC ra rb rd γ ε i0 j0 κ ip1 jp1 lp1 ix1 jx1 lx1) (s1 : S1 ra i0 κ ip1 lp1 ix1 lx1 jx1 jp1 j0 rb)
    (h2 : ExtC ra rb rd γ ε i0 j0 κ ip2 jp2 lp2 ix2 jx2 lx2) (s2 : S2 ra rd κ ip2 lp2 ix2 lx2)
    (h4 : ExtC ra rb rd γ ε i0 j0 κ ip4 jp4 lp4 ix4 jx4 lx4) (s4 : S4 rd κ lp4 ix4 lx4)
    (c2 : ∀ M N : Int, ip1+ip4+1-i0=M*ra+N*γ → jp1+jp4-j0=-(M*rb)+N*ε →
      lp1+1+lp4-κ=-(N*rd) → DP γ ε rb ix1 jx1 lx1) :
    ((1≤jx1 ∧ ¬ DP γ ε rb ix1 jx1 lx1) ∨ (1≤i0 ∧ 1≤j0 ∧ ¬(γ=1 ∧ ε=1))) ∧
    (1≤jx4 ∨ (1≤j0 ∧ 1≤κ)) := by
  have := P.ra2; have := P.rb2; have := P.rd2; have := P.g0; have := P.g1; have := P.e0
  have := P.i0a; have := P.i0b; have := P.k0a; have := P.k0b; have := P.j0a
  unfold S1 at s1; unfold S2 at s2; unfold S4 at s4
  obtain ⟨s1a,s1b,s1c,s1d,s1e⟩ := s1
  obtain ⟨s2a,s2b,s2c,s2d⟩ := s2
  obtain ⟨s4a,s4b,s4c⟩ := s4
  obtain ⟨x1,x2,x3,x4⟩ := h2.rx
  obtain ⟨y1,y2,y3,y4⟩ := h1.rx
  obtain ⟨z1,z2,z3,z4⟩ := h4.rx
  obtain ⟨w1,w2,w3,w4⟩ := h2.rp
  obtain ⟨v1,v2,v3,v4⟩ := h1.rp
  obtain ⟨u1,u2,u3,u4⟩ := h4.rp
  have := h1.gap; have := h1.xm; have := h1.db; have := h1.na
  have := h2.gap; have := h2.xm; have := h2.db
  have := h4.gap; have := h4.xm; have := h4.db; have := h4.nd
  have d1 : ¬ DP γ ε rb ix1 jx1 lx1 := fun h => by have := (h1.dd h).1; omega
  have a2 := (h2.da (.inl s2a)).2
  have d2 := (h2.dd (.inl (by omega))).2
  have d4 := (h4.dd (.inl (by omega))).2
  have J : 1≤j0 := by
    apply Classical.byContradiction; intro j
    rcases h2.sum with ⟨s,t|t|t⟩|⟨s,t|t|t⟩ <;> rcases h4.sum with ⟨s',t'|t'|t'⟩|⟨s',t'|t'|t'⟩ <;>
      omega
  refine ⟨?_,by omega⟩
  by_cases j1 : 1≤jx1
  · exact .inl ⟨j1,d1⟩
  refine .inr ⟨by omega,J,?_⟩
  rintro ⟨g1,e1⟩
  subst g1; subst e1
  have ip : ip4=i0-1 := by rcases h4.sum with ⟨s,t|t|t⟩|⟨s,t|t|t⟩ <;> omega
  have jp : jp4=-1 := by omega
  exact d1 (c2 1 (-1) (by omega) (by omega) (by omega))

/-- Configuration D: slots 2,3,4. -/
theorem configD (P : Par ra rb rd γ ε i0 j0 κ)
    {ip2 jp2 lp2 ix2 jx2 lx2 ip3 jp3 lp3 ix3 jx3 lx3 ip4 jp4 lp4 ix4 jx4 lx4 : Int}
    (h2 : ExtC ra rb rd γ ε i0 j0 κ ip2 jp2 lp2 ix2 jx2 lx2) (s2 : S2 ra rd κ ip2 lp2 ix2 lx2)
    (h3 : ExtC ra rb rd γ ε i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3) (s3 : S3 i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3)
    (h4 : ExtC ra rb rd γ ε i0 j0 κ ip4 jp4 lp4 ix4 jx4 lx4) (s4 : S4 rd κ lp4 ix4 lx4)
    (c2 : ∀ M N : Int, ip3+ip2-i0=M*ra+N*γ → jp3+jp2+1-j0=-(M*rb)+N*ε →
      lp3+1+lp2-κ=-(N*rd) → DP γ ε rb ix3 jx3 lx3) :
    1≤i0 ∧ 1≤j0 ∧ ¬(γ=1 ∧ ε=1) ∧ (1≤jx4 ∨ (1≤j0 ∧ 1≤κ)) := by
  have := P.ra2; have := P.rb2; have := P.rd2; have := P.g0; have := P.g1; have := P.e0
  have := P.i0a; have := P.i0b; have := P.k0a; have := P.k0b; have := P.j0a
  unfold S2 at s2; unfold S3 at s3; unfold S4 at s4
  obtain ⟨s2a,s2b,s2c,s2d⟩ := s2
  obtain ⟨s3a,s3b,s3c,s3d,s3e,s3f⟩ := s3
  obtain ⟨s4a,s4b,s4c⟩ := s4
  obtain ⟨x1,x2,x3,x4⟩ := h2.rx
  obtain ⟨y1,y2,y3,y4⟩ := h3.rx
  obtain ⟨z1,z2,z3,z4⟩ := h4.rx
  obtain ⟨w1,w2,w3,w4⟩ := h2.rp
  obtain ⟨v1,v2,v3,v4⟩ := h3.rp
  obtain ⟨u1,u2,u3,u4⟩ := h4.rp
  have := h2.gap; have := h2.xm; have := h2.db
  have := h3.nb
  have := h4.gap; have := h4.xm; have := h4.db; have := h4.nd
  have a3 : rb≤jx3 → ip3=ra-1 := fun h => (h3.da (.inr ⟨s3a,h⟩)).1
  have d3 : ¬ DP γ ε rb ix3 jx3 lx3 := fun h => by have := (h3.dd h).1; omega
  have a2 := (h2.da (.inl s2a)).2
  have d2 := (h2.dd (.inl (by omega))).2
  have d4 := (h4.dd (.inl (by omega))).2
  have a4 : rb≤jx4 → ip4=ra-1 := fun h => (h4.da (.inr ⟨s4a,h⟩)).1
  have I : 1≤i0 := by
    apply Classical.byContradiction; intro j
    rcases h2.sum with ⟨s,t|t|t⟩|⟨s,t|t|t⟩ <;> omega
  refine ⟨I,by omega,?_,by omega⟩
  rintro ⟨g1,e1⟩
  subst g1; subst e1
  have ip : ip4=i0-1 ∧ jx4+jp4-j0=-1 := by rcases h4.sum with ⟨s,t|t|t⟩|⟨s,t|t|t⟩ <;> omega
  have jp : jp4=-1 := by omega
  have ix : ix2=i0 ∧ jx2+jp2-j0=-rb-1 := by
    rcases h2.sum with ⟨s,t|t|t⟩|⟨s,t|t|t⟩ <;> omega
  have jq : jp2=j0-rb-1 := by omega
  exact d3 (c2 1 (-1) (by omega) (by omega) (by omega))

end P20.Herzog
