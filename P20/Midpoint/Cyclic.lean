module

public import P20.Midpoint.Distinct
public import P20.Midpoint.Prune

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (S : NS)
variable {a x i j k f r s : Int}

theorem constantCycle
    {m A P B Q C R : Nat}
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (wfa : f+a=mult x m) (pm : 2≤m)
    (wfi : f+i=mult a A+mult j P) (pA : 0<A) (pP : 0<P)
    (wfj : f+j=mult a B+mult k Q) (pB : 0<B) (pQ : 0<Q)
    (wfk : f+k=mult a C+mult i R) (pC : 0<C) (pR : 0<R)
    (ab : A≤B) (bc : B≤C) (ca : C≤A) : False := by
  obtain ⟨tx,ti,tj,tk⟩ := t
  have hf := u.hf.1
  have mid := u.mid
  have nxa := S.opposite u.mid (S.atSingle hf g.ha u.fa)
  have efa := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=m) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using wfa)
  have efi := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=A) (X:=0) (J:=P) (K:=0) (p:=f) (by simpa [word5] using wfi)
  have efj := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=B) (X:=0) (I:=0) (K:=Q) (p:=f) (by simpa [word5] using wfj)
  have efk := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=C) (X:=0) (I:=R) (J:=0) (p:=f) (by simpa [word5] using wfk)
  obtain ⟨I,J,K,wfx,pfx⟩ := S.extractijk_i g ((tx i g.hi).mpr (by simp)) nxa (S.noLoop hf x)
  have efx := dotx wfx
  have mfx := S.rowMinus g wfx
  have jP : J<P := by
    obtain ⟨r0,s0,n0,h0,_,_,_,_,er,cr,_,le0⟩ := S.stepCycle u th g.hi g.hj g.hk (Ne.symm (Frame.dai S g)) (Frame.dij S g) (Ne.symm (Frame.dxj S g)) ti wfi wfj ab
    have l := S.strictAt u g.hx (Ne.symm (Frame.dax S g)) g.hj h0.1 er cr nxa (mfx).2.2.2.1
    retain l le0; omega
  have kQ : K<Q := by
    obtain ⟨r0,s0,n0,h0,_,_,_,_,er,cr,_,le0⟩ := S.stepCycle u th g.hj g.hk g.hi (Ne.symm (Frame.daj S g)) (Frame.djk S g) (Ne.symm (Frame.dxk S g)) tj wfj wfk bc
    have l := S.strictAt u g.hx (Ne.symm (Frame.dax S g)) g.hk h0.1 er cr nxa (mfx).2.2.2.2
    retain l le0; omega
  have iR : I<R := by
    obtain ⟨r0,s0,n0,h0,_,_,_,_,er,cr,_,le0⟩ := S.stepCycle u th g.hk g.hi g.hj (Ne.symm (Frame.dak S g)) (Ne.symm (Frame.dik S g)) (Ne.symm (Frame.dxi S g)) tk wfk wfi ca
    have l := S.strictAt u g.hx (Ne.symm (Frame.dax S g)) g.hi h0.1 er cr nxa (mfx).2.2.1
    retain l le0; omega
  have neg := S.negative3 g efx efi efj efk (by retain mid pair; omega) S.gap
  simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
  coefficients
  omega

theorem peakCycle
    {m A P B Q C R : Nat}
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (wfa : f+a=mult x m) (pm : 2≤m)
    (wfi : f+i=mult a A+mult j P) (pA : 0<A) (pP : 0<P)
    (wfj : f+j=mult a B+mult k Q) (pB : 0<B) (pQ : 0<Q)
    (wfk : f+k=mult a C+mult i R) (pC : 0<C) (pR : 0<R)
    (ab : A≤B) (cb : C<B) : False := by
  obtain ⟨tx,ti,tj,tk⟩ := t
  have hf := u.hf.1
  have mid := u.mid
  have nxa := S.opposite u.mid (S.atSingle hf g.ha u.fa)
  have efa := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=m) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using wfa)
  have efi := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=A) (X:=0) (J:=P) (K:=0) (p:=f) (by simpa [word5] using wfi)
  have efj := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=B) (X:=0) (I:=0) (K:=Q) (p:=f) (by simpa [word5] using wfj)
  have efk := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=C) (X:=0) (I:=R) (J:=0) (p:=f) (by simpa [word5] using wfk)
  obtain ⟨r,s,n,hR,hS,pair,df,ra,wra,c,pn,np⟩ := S.stepCycle u th g.hi g.hj g.hk (Ne.symm (Frame.dai S g)) (Frame.dij S g) (Ne.symm (Frame.dxj S g)) ti wfi wfj ab
  have hr := hR.1
  have hs := hS.1
  have sf : s≠f := by retain mid pair df; omega
  have swap : s+r=S.F := by retain pair; omega
  have nsja := S.opposite pair (S.atSingle hr g.ha ra)
  have usk := (tx k g.hk).mpr (by simp)
  have ck := S.critUse u wfa usk
  have era := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=n) (K:=0) (p:=r) (by simpa [word5] using wra)
  obtain ⟨b,cI,d,wsj⟩ := S.extractxik_ g (hs.2 j g.hj.1 g.hj.2.1) nsja (S.noLoop hs j)
  have esj := dotj wsj
  have msj := S.rowMinus g wsj
  
  obtain ⟨gX,h,e,nK,wsa⟩ := S.extractxijk_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a)
  have esa := dota wsa
  have msa := S.rowMinus g wsa
  
  have caUse : S.Uses (mult x (m+1)) a := by
    rw [nextMult]
    exact S.via (hf.2 x g.hx.1 g.hx.2.1) (by retain wfa; omega : _=mult x m+x-a)
  have bm := S.untilCrit g.hx caUse nsja msj.2.1
  have gm := S.sameInput g.hx hf hs sf.symm wfa msa.2.1
  have en := S.sameInput g.hj hr hs (by retain pair mid df; omega) wra msa.2.2.2.1
  have dj := S.diffMult g.hj.1 np
  have ma := S.mult_mem g.ha.1 A
  have l3 : cI<R := by
    have neg := S.negative3 g efk efj era esj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  by_cases r1 : R=1
  · obtain ⟨I,J,K,wfx,pfx⟩ := S.extractijk_j g ((tx j g.hj).mpr (by simp)) nxa (S.noLoop hf x)
    have efx := dotx wfx
    have mfx := S.rowMinus g wfx
    have jn := S.strictAt u g.hx (Ne.symm (Frame.dax S g)) g.hj hr wra c nxa (mfx).2.2.2.1
    have l2 : I=0 := by
      have neg := S.negative3 g efk efa efx efj (by retain mid pair; omega) S.gap
      simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
      coefficients
      omega
    have l9 : Q+nK<d := by
      have neg := S.negative3 g esj esa efa efj (by retain mid pair; omega) S.gap
      simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
      coefficients
      omega
    have nfak := S.forbid u.fa g.hk (Ne.symm (Frame.dxk S g))
    have nrax := S.forbid ra g.hx (Frame.dxj S g)
    have l11 : d≤K := by
      have neg := S.negative3 g efx era esj (z:=⟨1,0,0,0,-1⟩) (t:=a-k) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nfak
      simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
      coefficients
      omega
    have l12 : m≤b+1 := by
      have neg := S.negative3 g esj efa efx (z:=⟨1,-1,0,0,0⟩) (t:=a-x) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nrax
      simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
      coefficients
      omega
    have nrxj := S.opposite swap ((S.wordUses g wsj).2.1 (by retain l12 pm; omega))
    have six : S.Uses (s+i) x := S.usesMore (S.usesPow g.hx (by retain pm; omega : 0<m)) (S.via (S.add ma dj) (by retain wfi wfa mid pair wra; omega))
    have nrxi := S.opposite swap six
    obtain ⟨y,z,wrx⟩ := S.extractak_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x) nrxi nrxj
    have erx := dotx wrx
    obtain ⟨tA,tX,tI,tJ,wrk⟩ := S.extractaxij_ g (hr.2 k g.hk.1 g.hk.2.1) (S.noLoop hr k)
    have erk := dotk wrk
    have l13 : y≤B := by
      have neg := S.negative3 g efj erx esj (z:=⟨-1,1,0,0,0⟩) (t:=x-a) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nxa
      simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
      coefficients
      omega
    have l14 : K+Q≤z := by
      have neg := S.negative3 g erx erk efx efj (by retain mid pair; omega) S.gap
      simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
      coefficients
      omega
    have l15 : h=0 := by
      have neg := S.negative3 g efx efi erx esa (by retain mid pair; omega) S.gap
      simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
      coefficients
      omega
    have neg := S.negative3 g esa esj efi efk (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have ip : S.mem (mult i R-i-i) := S.via (S.diffMult g.hi.1 (show 2≤R by retain r1 pR; omega)) (by retain; rw [show mult i 2=0+i+i from rfl]; omega)
  have ski : S.Uses (s+k) i := S.via (S.add (S.add (S.add ma (S.mult_mem g.ha.1 C)) g.ha.1) (S.add ip dj)) (by retain wfk wfi mid pair wra; omega : _=s+k-i)
  have nrik := S.opposite swap ski
  obtain ⟨ua,v,w,wri⟩ := S.extractaxj_ g (hr.2 i g.hi.1 g.hi.2.1) (S.noLoop hr i) nrik
  have eri := doti wri
  have mri := S.rowMinus g wri
  have vm := S.untilCrit g.hx ck nrik mri.2.1
  have wn := S.proper g.hi g.ha (Ne.symm (Frame.dai S g)) g.hj.1 wra mri.2.2.2.1
  have l4 : B≤ua+1 := by
    have neg := S.negative3 g eri era efa efj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l5 : d≤Q := by
    have neg := S.negative3 g efj efk eri esj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have nd : nK≤d := by
    by_cases nk : nK=0
    · retain nk; omega
    have c2 : 2≤C := by
      apply Nat.le_of_not_lt
      intro ct
      have ca : C≤A := by retain pA ct; omega
      obtain ⟨I,J,K,wfx,pfx⟩ := S.extractijk_i g ((tx i g.hi).mpr (by simp)) nxa (S.noLoop hf x)
      have efx := dotx wfx
      have mfx := S.rowMinus g wfx
      obtain ⟨I2,J2,K2,wfx2,pfx2⟩ := S.extractijk_k g ((tx k g.hk).mpr (by simp)) nxa (S.noLoop hf x)
      have efx2 := dotx wfx2
      have mfx2 := S.rowMinus g wfx2
      have jn := S.strictAt u g.hx (Ne.symm (Frame.dax S g)) g.hj hr wra c nxa (mfx).2.2.2.1
      have iR : I<R := by
        obtain ⟨r0,s0,n0,h0,_,_,_,_,er,cr,_,le0⟩ := S.stepCycle u th g.hk g.hi g.hj (Ne.symm (Frame.dak S g)) (Ne.symm (Frame.dik S g)) (Ne.symm (Frame.dxi S g)) tk wfk wfi ca
        have l := S.strictAt u g.hx (Ne.symm (Frame.dax S g)) g.hi h0.1 er cr nxa (mfx).2.2.1
        retain l le0; omega
      have l10 : K2≤K := by
        have neg := S.negative3 g efx efx2 efi efk (by retain mid pair; omega) S.gap
        simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
        coefficients
        omega
      have ix : S.mem (mult i I-i) := S.usesPow g.hi pfx
      have kx : S.mem (mult k K-k) := S.usesPow g.hk (by retain pfx2 l10; omega : 0<K)
      have sxk : S.Uses (s+x) k := S.via (S.add (S.add (S.add ma g.ha.1) dj) (S.add ix (S.add (S.mult_mem g.hj.1 J) kx))) (by retain wfx wfi mid pair wra; unfold word5 at wfx; simp only [zeroMult] at wfx; omega : _=s+x-k)
      have nrkx := S.opposite swap sxk
      have nrka := S.opposite swap ((S.wordUses g wsa).2.2.2.2 (by retain nk; omega))
      obtain ⟨l,z,wrk⟩ := S.extractij_ g (hr.2 k g.hk.1 g.hk.2.1) nrka nrkx (S.noLoop hr k)
      have erk := dotk wrk
      have mrk := S.rowMinus g wrk
      have zn := S.proper g.hk g.ha (Ne.symm (Frame.dak S g)) g.hj.1 wra mrk.2.2.2.1
      have l6 : R<l := by
        have neg := S.negative3 g erk era efj efk (by retain mid pair; omega) S.gap
        simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
        coefficients
        omega
      have il := S.pos (S.diffMult g.hi.1 (show R+1≤l from l6))
      rw [nextMult] at il
      have cc := S.pos (S.diffMult g.ha.1 ca)
      have nn := S.pos dj
      have zz := S.pos (S.mult_mem g.hj.1 z)
      have aa := g.ha.2.1
      simp only [word5,zeroMult] at wrk
      retain il cc nn zz aa wrk wfk wfi wra; omega
    have neg := S.negative3 g esj esa efa efk (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l8 : cI≤h := by
    have neg := S.negative3 g esa esj efa efi (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have neg := S.negative3 g esj esa efa efj (by retain mid pair; omega) S.gap
  simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
  coefficients
  omega

theorem rotateRows
    (t : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i]) :
    S.Rows f x j k i [j,k,i] [a,k] [a,i] [a,j] := by
  obtain ⟨tx,ti,tj,tk⟩ := t
  refine ⟨?_,tj,tk,ti⟩
  intro b hb
  rw [tx b hb]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨fun h => h.elim (fun e => .inr (.inr e)) (fun v => v.imp_right Or.inl),
    fun h => h.elim (fun e => .inr (.inl e)) (fun v => v.elim (fun e => .inr (.inr e)) Or.inl)⟩

theorem impossible6
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i]) : False := by
  obtain ⟨m,ea,pm,_⟩ := S.longPower th u.hf.1 g.ha g.hx u.fa
  obtain ⟨A,P,ei,pa,pp⟩ := (S.mixedWord g.ha g.hj t.2.1).mp (S.mix6i u th g t)
  obtain ⟨B,Q,ej,pb,pq⟩ := (S.mixedWord g.ha g.hk t.2.2.1).mp (S.mix6j u th g t)
  obtain ⟨C,R,ek,pc,pr⟩ := (S.mixedWord g.ha g.hi t.2.2.2).mp (S.mix6k u th g t)
  have g' := S.swapJK (S.swapIJ g)
  have t' := S.rotateRows t
  have cases : (A≤B ∧ B≤C ∧ C≤A) ∨ (A≤B ∧ C<B) ∨ (B≤C ∧ A<C) ∨ (C≤A ∧ B<A) := by omega
  rcases cases with ⟨v,w,y⟩|⟨v,w⟩|⟨v,w⟩|⟨v,w⟩
  · exact S.constantCycle u th g t ea pm ei pa pp ej pb pq ek pc pr v w y
  · exact S.peakCycle u th g t ea pm ei pa pp ej pb pq ek pc pr v w
  · exact S.peakCycle u th g' t' ea pm ej pb pq ek pc pr ei pa pp v w
  · exact S.peakCycle u th (S.swapJK (S.swapIJ g')) (S.rotateRows t')
      ea pm ek pc pr ei pa pp ej pb pq v w

end P20.NS
