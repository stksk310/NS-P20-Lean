module

public import P20.NonAS.Exchange.SymClose119

@[expose] public section

namespace P20.Herzog

/-- Normalizing the critical relation of `d` (`0≤γ<ra`). -/
theorem mkSy {a b d ra rb rd γ' ε' : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (e1 : ra*a=rb*b) (ed : rd*d=γ'*a+ε'*b) (g0 : 0≤γ') (e0 : 0≤ε')
    (ra2 : 2≤ra) (rb2 : 2≤rb) (rd2 : 2≤rd) : ∃ γ ε, Sy a b d ra rb rd γ ε := by
  have q := Int.emod_add_mul_ediv γ' ra
  have x0 := Int.emod_nonneg γ' (show ra≠0 by omega)
  have x1 := Int.emod_lt_of_pos γ' (show 0<ra by omega)
  have q0 : 0≤γ'/ra := Int.ediv_nonneg g0 (by omega)
  have t := Int.mul_nonneg q0 (show 0≤rb by omega)
  refine ⟨γ'%ra,ε'+(γ'/ra)*rb,⟨ha,hb,hd,ca,cb,cd,e1,?_,x0,x1,by omega,ra2,rb2,rd2⟩⟩
  have : γ'*a=(γ'%ra)*a+(γ'/ra)*(ra*a) := by
    rw [← Int.mul_assoc,← Int.add_mul,Int.mul_comm (γ'/ra) ra,q]
  rw [ed,this,e1]
  simp only [Int.add_mul,Int.mul_assoc]
  omega

end P20.Herzog

namespace P20.NS
open P20.Herzog
variable (S : NS) {c k g a b d : Int}

/-- Critical indices of atoms are at least two. -/
theorem critTwo {x y z r : Int} (hx : S.Atom x) (hy : S.Atom y) (hz : S.Atom z)
    (xy : x≠y) (xz : x≠z) (cr : Crit x y z r) : 2≤r := by
  have r0 := cr.1
  apply Classical.byContradiction; intro h
  have r1 : r=1 := by omega
  subst r1
  obtain ⟨i,j,hi,hj,e⟩ := cr.2.1
  have px := hx.2.1; have py := hy.2.1; have pz := hz.2.1
  by_cases i1 : 1≤i
  · rcases hx.2.2 y ((i-1)*y+j*z) hy.1
      (S.add (S.intMul119 hy.1 (show 0≤i-1 by omega)) (S.intMul119 hz.1 hj))
      (by simp only [Int.sub_mul,Int.one_mul] at e ⊢; omega) with h|h
    · omega
    · exact xy (by simp only [Int.sub_mul,Int.one_mul] at h; omega)
  · have : i=0 := by omega
    subst this
    by_cases j1 : 1≤j
    · rcases hx.2.2 z ((j-1)*z) hz.1 (S.intMul119 hz.1 (show 0≤j-1 by omega))
        (by simp only [Int.sub_mul,Int.one_mul] at e ⊢; omega) with h|h
      · omega
      · exact xz (by simp only [Int.sub_mul,Int.one_mul] at h; omega)
    · have : j=0 := by omega
      subst this; simp at e; omega

/-- Symmetric orientation `(a,b,d)`: `C_a·a=C_b·b`. -/
theorem symOriented (e : S.Ex119 c k g a b d) {ra rb rd : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd) (e1 : ra*a=rb*b) : False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  obtain ⟨γ',ε',g0,e0,ed⟩ := cd.2.1
  obtain ⟨γ,ε,s⟩ := mkSy ha.2.1 hb.2.1 hd.2.1 ca cb cd e1 ed g0 e0
    (S.critTwo ha hb hd (by omega) (by omega) ca) (S.critTwo hb ha hd (by omega) (by omega) cb)
    (S.critTwo hd ha hb (by omega) (by omega) cd)
  exact S.symClose119 e s

/-- The exchange setting is contradictory (both residual Herzog types, every D). -/
theorem exchangeAll119 : Exchange119 := by
  intro T c k g a b d e
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have pa := ha.2.1; have pb := hb.2.1; have pd := hd.2.1
  by_cases hz : Hz a b d
  · exact T.nonsym119 e hz
  obtain ⟨ra,ca⟩ := critExists (y:=b) (z:=d) pa pb
  obtain ⟨rb,cb⟩ := critExists (y:=a) (z:=d) pb pa
  obtain ⟨rd,cd⟩ := critExists (y:=a) (z:=b) pd pa
  by_cases A : ∀ i j : Int, 0<i → 0<j → ra*a≠i*b+j*d
  · obtain ⟨i,j,hi,hj,ea⟩ := ca.2.1
    by_cases j0 : j=0
    · subst j0
      have := symRb pa pb pd ca cb (β:=i) (by simpa using ea) A
      subst this
      exact T.symOriented e ca cb cd (by simpa using ea)
    · have i0 : i=0 := by
        apply Classical.byContradiction; intro h; exact A i j (by omega) (by omega) ea
      subst i0
      have := symRb pa pd pb (critSwap ca) cd (β:=j) (by simpa using ea)
        (fun i' j' hi' hj' h => A j' i' hj' hi' (by omega))
      subst this
      exact T.symOriented (T.exSwap119 e) (critSwap ca) cd cb (by simpa using ea)
  obtain ⟨x1,y1,p1,q1,e1'⟩ : ∃ i j : Int, 0<i ∧ 0<j ∧ ra*a=i*b+j*d := by
    apply Classical.byContradiction; intro h
    exact A (fun i j hi hj h' => h ⟨i,j,hi,hj,h'⟩)
  by_cases B : ∀ i j : Int, 0<i → 0<j → rb*b≠i*a+j*d
  · obtain ⟨i,j,hi,hj,eb⟩ := cb.2.1
    by_cases j0 : j=0
    · subst j0
      have := symRb pb pa pd cb ca (β:=i) (by simpa using eb) B
      subst this
      exact T.symOriented (T.exFlip119 e) cb ca (critSwap cd) (by simpa using eb)
    · have i0 : i=0 := by
        apply Classical.byContradiction; intro h; exact B i j (by omega) (by omega) eb
      subst i0
      have := symRb pb pd pa (critSwap cb) (critSwap cd) (β:=j) (by simpa using eb)
        (fun i' j' hi' hj' h => B j' i' hj' hi' (by omega))
      subst this
      exact T.symOriented (T.exRot119 e) (critSwap cb) (critSwap cd) ca (by simpa using eb)
  obtain ⟨x2,y2,p2,q2,e2'⟩ : ∃ i j : Int, 0<i ∧ 0<j ∧ rb*b=i*a+j*d := by
    apply Classical.byContradiction; intro h
    exact B (fun i j hi hj h' => h ⟨i,j,hi,hj,h'⟩)
  by_cases C : ∀ i j : Int, 0<i → 0<j → rd*d≠i*a+j*b
  · obtain ⟨i,j,hi,hj,ed⟩ := cd.2.1
    by_cases j0 : j=0
    · subst j0
      have := symRb pd pa pb cd (critSwap ca) (β:=i) (by simpa using ed) C
      subst this
      exact T.symOriented (T.exRot119 (T.exRot119 e)) cd (critSwap ca) (critSwap cb)
        (by simpa using ed)
    · have i0 : i=0 := by
        apply Classical.byContradiction; intro h; exact C i j (by omega) (by omega) ed
      subst i0
      have := symRb pd pb pa (critSwap cd) (critSwap cb) (β:=j) (by simpa using ed)
        (fun i' j' hi' hj' h => C j' i' hj' hi' (by omega))
      subst this
      exact T.symOriented (T.exSwap119 (T.exRot119 (T.exRot119 e))) (critSwap cd) (critSwap cb)
        (critSwap ca) (by simpa using ed)
  obtain ⟨x3,y3,p3,q3,e3'⟩ : ∃ i j : Int, 0<i ∧ 0<j ∧ rd*d=i*a+j*b := by
    apply Classical.byContradiction; intro h
    exact C (fun i j hi hj h' => h ⟨i,j,hi,hj,h'⟩)
  exact hz ⟨ra,rb,rd,x1,y1,x2,y2,x3,y3,ca,cb,cd,p1,q1,p2,q2,p3,q3,e1',e2',e3'⟩

/-- **ExchangeCase holds.** -/
theorem exchangeCase119 : ExchangeCase := exchange119 exchangeAll119

end P20.NS
