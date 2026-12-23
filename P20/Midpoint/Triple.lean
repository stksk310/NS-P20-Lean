module

public import P20.Midpoint.Cyclic

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (S : NS)
variable {a x i j k f r s : Int}
-- All clauses share the same five actual words.
set_option linter.unusedVariables false

theorem shorti
    {m I J A H B D C Z K : Nat}
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (wfa : f+a=mult x m) (pm : 2≤m)
    (wfx : f+x=mult i I+mult j J) (pI : 0<I) (pJ : 0<J)
    (wfi : f+i=mult a A+mult j H) (pA : 0<A) (pH : 0<H)
    (wfj : f+j=mult a B+mult k D) (pB : 0<B) (pD : 0<D)
    (wfk : f+k=mult a C+mult x Z+mult i K) (pC : 0<C) (pZ : 0<Z) (pK : 0<K)
    {l} (c0 : S.Critical i (l+1)) : I<l := by
  obtain ⟨tx,ti,tj,tk⟩ := t
  have hf := u.hf.1
  have mid := u.mid
  have nxa := S.opposite u.mid (S.atSingle hf g.ha u.fa)
  have nkj := S.notThere tk g.hj (by simp [Ne.symm (Frame.daj S g),Ne.symm (Frame.dxj S g),Ne.symm (Frame.dij S g)])
  have nai := S.forbid u.fa g.hi (Ne.symm (Frame.dxi S g))
  have naj := S.forbid u.fa g.hj (Ne.symm (Frame.dxj S g))
  have nak := S.forbid u.fa g.hk (Ne.symm (Frame.dxk S g))
  have mz := S.proper g.hk g.ha (Ne.symm (Frame.dak S g)) g.hx.1 wfa (S.via (S.add (S.mult_mem g.ha.1 C) (S.mult_mem g.hi.1 K)) (by retain wfk; omega : _=f+k-mult x Z))
  have efa := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=m) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using wfa)
  have efx := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=I) (J:=J) (K:=0) (p:=f) (by simpa [word5] using wfx)
  have efi := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=A) (X:=0) (J:=H) (K:=0) (p:=f) (by simpa [word5] using wfi)
  have efj := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=B) (X:=0) (I:=0) (K:=D) (p:=f) (by simpa [word5] using wfj)
  have efk := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=C) (X:=Z) (I:=K) (J:=0) (p:=f) (by simpa [word5] using wfk)
  apply Nat.lt_of_not_ge
  intro big
  have upper : ∀ n, S.Critical i (n+1) → n≤I := by
    intro n hn
    rw [Nat.succ.inj (S.criticalUnique hn c0)]; exact big
  obtain ⟨r,s,n,hR,hS,pair,df,wa,wrj,cr,pn,nu⟩ := S.mustInput u g.hx (Ne.symm (Frame.dax S g)) g.hi (Ne.symm (Frame.dxi S g)) th (S.swapSupport tx) (S.via (S.mult_mem g.hj.1 J) (by retain wfx; omega : _=f+x-mult i I)) upper
  have hr := hR.1
  have hs := hS.1
  have swap : s+r=S.F := by retain pair; omega
  have erj := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n) (K:=0) (p:=r) (by simpa [word5] using wrj)
  obtain ⟨a0,b,c,h0,wra⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have era := dota wra
  have mra := S.rowMinus g wra
  obtain ⟨u0a,w,v,u0k,wrx⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have erx := dotx wrx
  have mrx := S.rowMinus g wrx
  have an := S.proper g.ha g.hj (Frame.daj S g) g.hi.1 wrj (mra).2.2.1
  have xn := S.proper g.hx g.hj (Frame.dxj S g) g.hi.1 wrj (mrx).2.2.1
  have l2 : a0=0 := by
    have neg := S.negative3 g erj era efx (z:=⟨1,0,0,-1,0⟩) (t:=a-j) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) naj
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l3 : h0=0 := by
    have neg := S.negative3 g erj era efx efk (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l4 : u0a=0 := by
    have neg := S.negative3 g erj erx efa efx (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l5 : J+v<c := by
    have neg := S.negative3 g era erx efa efx (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l6 : D<u0k := by
    have neg := S.negative3 g erx era efx efj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have kn := S.strictAt u g.hk (Ne.symm (Frame.dak S g)) g.hi hr wrj cr nkj (S.via (S.add (S.mult_mem g.ha.1 C) (S.mult_mem g.hx.1 Z)) (by retain wfk; omega : _=f+k-mult i K))
  have l1 : B≤C := by
    have neg := S.negative3 g efk efa efx efj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have neg := S.negative3 g efj efk erx (z:=⟨0,0,0,0,0⟩) (t:=0) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) hr.1
  simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
  coefficients
  omega

theorem shortj
    {m I J A H B D C Z K : Nat}
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (wfa : f+a=mult x m) (pm : 2≤m)
    (wfx : f+x=mult i I+mult j J) (pI : 0<I) (pJ : 0<J)
    (wfi : f+i=mult a A+mult j H) (pA : 0<A) (pH : 0<H)
    (wfj : f+j=mult a B+mult k D) (pB : 0<B) (pD : 0<D)
    (wfk : f+k=mult a C+mult x Z+mult i K) (pC : 0<C) (pZ : 0<Z) (pK : 0<K)
    (hj : H<J) (ba : B+C<A) {l} (c0 : S.Critical j (l+1)) : J<l := by
  obtain ⟨tx,ti,tj,tk⟩ := t
  have hf := u.hf.1
  have mid := u.mid
  have nxa := S.opposite u.mid (S.atSingle hf g.ha u.fa)
  have nkj := S.notThere tk g.hj (by simp [Ne.symm (Frame.daj S g),Ne.symm (Frame.dxj S g),Ne.symm (Frame.dij S g)])
  have nai := S.forbid u.fa g.hi (Ne.symm (Frame.dxi S g))
  have naj := S.forbid u.fa g.hj (Ne.symm (Frame.dxj S g))
  have nak := S.forbid u.fa g.hk (Ne.symm (Frame.dxk S g))
  have mz := S.proper g.hk g.ha (Ne.symm (Frame.dak S g)) g.hx.1 wfa (S.via (S.add (S.mult_mem g.ha.1 C) (S.mult_mem g.hi.1 K)) (by retain wfk; omega : _=f+k-mult x Z))
  have efa := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=m) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using wfa)
  have efx := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=I) (J:=J) (K:=0) (p:=f) (by simpa [word5] using wfx)
  have efi := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=A) (X:=0) (J:=H) (K:=0) (p:=f) (by simpa [word5] using wfi)
  have efj := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=B) (X:=0) (I:=0) (K:=D) (p:=f) (by simpa [word5] using wfj)
  have efk := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=C) (X:=Z) (I:=K) (J:=0) (p:=f) (by simpa [word5] using wfk)
  apply Nat.lt_of_not_ge
  intro big
  have upper : ∀ n, S.Critical j (n+1) → n≤J := by
    intro n hn
    rw [Nat.succ.inj (S.criticalUnique hn c0)]; exact big
  obtain ⟨r,s,n,hR,hS,pair,df,wa,wri,cr,pn,nu⟩ := S.mustInput u g.hx (Ne.symm (Frame.dax S g)) g.hj (Ne.symm (Frame.dxj S g)) th tx (S.via (S.mult_mem g.hi.1 I) (by retain wfx; omega : _=f+x-mult j J)) upper
  have hr := hR.1
  have hs := hS.1
  have swap : s+r=S.F := by retain pair; omega
  have eri := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n) (K:=0) (p:=r) (by simpa [word5] using wri)
  obtain ⟨a0,b,c,h0,wra⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have era := dota wra
  have mra := S.rowMinus g wra
  obtain ⟨u0a,w,v,u0k,wrx⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have erx := dotx wrx
  have mrx := S.rowMinus g wrx
  have an := S.proper g.ha g.hi (Frame.dai S g) g.hj.1 wri (mra).2.2.2.1
  have xn := S.proper g.hx g.hi (Frame.dxi S g) g.hj.1 wri (mrx).2.2.2.1
  have l2 : a0=0 := by
    have neg := S.negative3 g eri era efx (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nai
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l3 : h0=0 := by
    have neg := S.negative3 g eri era efx efk (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l4 : u0a=0 := by
    have neg := S.negative3 g eri erx efa efx (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l5 : I+w<b := by
    have neg := S.negative3 g era erx efa efx (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l6 : D<u0k := by
    have neg := S.negative3 g erx era efx efj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have nsji := S.opposite pair (S.atSingle hr g.hi wa)
  have nrik := S.forbid wa g.hk (Ne.symm (Frame.djk S g))
  obtain ⟨u0,v0,w0,wsj⟩ := S.extractaxk_ g (hs.2 j g.hj.1 g.hj.2.1) nsji (S.noLoop hs j)
  have esj := dotj wsj
  obtain ⟨Y0,Y1,Y2,Y3,wrj⟩ := S.extractaxik_ g (hr.2 j g.hj.1 g.hj.2.1) (S.noLoop hr j)
  have erj := dotj wrj
  have l10 : v0≤m := by
    have neg := S.negative3 g efa efx erj esj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l11 : u0+C<B := by
    have neg := S.negative3 g efj efk erx esj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l12 : w0<D := by
    have neg := S.negative3 g efj efi era esj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have neg := S.negative3 g esj efa efj (z:=⟨0,0,1,0,-1⟩) (t:=i-k) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nrik
  simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
  coefficients
  omega

theorem firstComparisons
    {m I J A H B D C Z K : Nat}
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (wfa : f+a=mult x m) (pm : 2≤m)
    (wfx : f+x=mult i I+mult j J) (pI : 0<I) (pJ : 0<J)
    (wfi : f+i=mult a A+mult j H) (pA : 0<A) (pH : 0<H)
    (wfj : f+j=mult a B+mult k D) (pB : 0<B) (pD : 0<D)
    (wfk : f+k=mult a C+mult x Z+mult i K) (pC : 0<C) (pZ : 0<Z) (pK : 0<K)
    : H<J ∧ B+C<A ∧ I≤K := by
  obtain ⟨r,s,b,hr,_,_,_,hb,_,w⟩ := S.outerPair u g.hi (Ne.symm (Frame.dxi S g))
  obtain ⟨n,_,_,c⟩ := S.longPower th hr.1 hb g.hi w
  have ii := S.shorti u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK c
  obtain ⟨tx,ti,tj,tk⟩ := t
  have hf := u.hf.1
  have mid := u.mid
  have nxa := S.opposite u.mid (S.atSingle hf g.ha u.fa)
  have nkj := S.notThere tk g.hj (by simp [Ne.symm (Frame.daj S g),Ne.symm (Frame.dxj S g),Ne.symm (Frame.dij S g)])
  have nai := S.forbid u.fa g.hi (Ne.symm (Frame.dxi S g))
  have naj := S.forbid u.fa g.hj (Ne.symm (Frame.dxj S g))
  have nak := S.forbid u.fa g.hk (Ne.symm (Frame.dxk S g))
  have mz := S.proper g.hk g.ha (Ne.symm (Frame.dak S g)) g.hx.1 wfa (S.via (S.add (S.mult_mem g.ha.1 C) (S.mult_mem g.hi.1 K)) (by retain wfk; omega : _=f+k-mult x Z))
  have efa := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=m) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using wfa)
  have efx := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=I) (J:=J) (K:=0) (p:=f) (by simpa [word5] using wfx)
  have efi := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=A) (X:=0) (J:=H) (K:=0) (p:=f) (by simpa [word5] using wfi)
  have efj := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=B) (X:=0) (I:=0) (K:=D) (p:=f) (by simpa [word5] using wfj)
  have efk := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=C) (X:=Z) (I:=K) (J:=0) (p:=f) (by simpa [word5] using wfk)
  have hj : H<J := by
    apply Nat.lt_of_not_ge
    intro l
    have v := S.diffMult g.hj.1 l
    have t := S.cutShort g.hi g.hx (Frame.dxi S g) c (S.via (S.add (S.mult_mem g.ha.1 A) v) (by retain wfi wfx; rw [nextMult]; omega : _=mult i (I+1)-x))
    exact Nat.not_lt_of_ge t ii
  have l8 : B+C<A := by
    have neg := S.negative3 g efi efx efj efk (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l9 : I≤K := by
    have neg := S.negative3 g efk efa efx efi (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  exact ⟨hj,l8,l9⟩

theorem exactSlack
    {m I J A H B D C Z K : Nat}
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (wfa : f+a=mult x m) (pm : 2≤m)
    (wfx : f+x=mult i I+mult j J) (pI : 0<I) (pJ : 0<J)
    (wfi : f+i=mult a A+mult j H) (pA : 0<A) (pH : 0<H)
    (wfj : f+j=mult a B+mult k D) (pB : 0<B) (pD : 0<D)
    (wfk : f+k=mult a C+mult x Z+mult i K) (pC : 0<C) (pZ : 0<Z) (pK : 0<K)
    (ba : B+C<A) (ki : K=I) : B<C ∧ m=Z+1 := by
  obtain ⟨tx,ti,tj,tk⟩ := t
  have hf := u.hf.1
  have mid := u.mid
  have nxa := S.opposite u.mid (S.atSingle hf g.ha u.fa)
  have nkj := S.notThere tk g.hj (by simp [Ne.symm (Frame.daj S g),Ne.symm (Frame.dxj S g),Ne.symm (Frame.dij S g)])
  have nai := S.forbid u.fa g.hi (Ne.symm (Frame.dxi S g))
  have naj := S.forbid u.fa g.hj (Ne.symm (Frame.dxj S g))
  have nak := S.forbid u.fa g.hk (Ne.symm (Frame.dxk S g))
  have mz := S.proper g.hk g.ha (Ne.symm (Frame.dak S g)) g.hx.1 wfa (S.via (S.add (S.mult_mem g.ha.1 C) (S.mult_mem g.hi.1 K)) (by retain wfk; omega : _=f+k-mult x Z))
  have efa := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=m) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using wfa)
  have efx := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=I) (J:=J) (K:=0) (p:=f) (by simpa [word5] using wfx)
  have efi := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=A) (X:=0) (J:=H) (K:=0) (p:=f) (by simpa [word5] using wfi)
  have efj := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=B) (X:=0) (I:=0) (K:=D) (p:=f) (by simpa [word5] using wfj)
  have efk := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=C) (X:=Z) (I:=K) (J:=0) (p:=f) (by simpa [word5] using wfk)
  have l1 : B≤C := by
    have neg := S.negative3 g efk efa efx efj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  rw [ki] at wfk
  have upper : ∀ n, S.Critical k (n+1) → n≤D := by
    intro n c
    apply S.cutShort g.hk g.hj (Frame.djk S g) c
    unfold Uses
    rw [nextMult]
    exact S.via (S.add (S.diffMult g.ha.1 l1) (S.add (S.mult_mem g.hx.1 Z) (S.mult_mem g.hi.1 I))) (by retain wfk wfj; omega)
  obtain ⟨r,s,n,hR,hS,pair,df,wa,wra,cr,pn,nu⟩ := S.mustInput u g.hj (Ne.symm (Frame.daj S g)) g.hk (Ne.symm (Frame.dxk S g)) th tj (S.via (S.mult_mem g.ha.1 B) (by retain wfj; omega : _=f+j-mult k D)) upper
  have hr := hR.1
  have hs := hS.1
  have swap : s+r=S.F := by retain pair; omega
  have era := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=0) (K:=n) (p:=r) (by simpa [word5] using wra)
  have delta := S.diffMult g.hk.1 nu
  have eq : s+j=mult a B+mult x m+(mult k D-mult k n) := by retain wra wfa wfj pair mid; omega
  have bc : B<C := by
    apply Nat.lt_of_not_ge
    intro h
    have e := Nat.le_antisymm l1 h
    rw [e] at eq
    have w := S.diffMult g.hx.1 (show Z+1≤m from mz)
    rw [nextMult] at w
    have l : S.mem (mult j J-j) := S.usesPow g.hj pJ
    exact hs.1 (S.via (S.add (S.add w l) (S.add delta g.hk.1)) (by retain eq wfk wfx; omega))
  refine ⟨bc,?_⟩
  apply Classical.byContradiction
  intro diff
  have gap : Z+2≤m := by retain diff mz; omega
  have sjx := S.usesMore (v:=s+j) (S.usesPow g.hx (by retain pm; omega : 0<m)) (S.via (S.add (S.mult_mem g.ha.1 B) delta) (by retain eq; omega))
  have nrxj := S.opposite swap sjx
  obtain ⟨ua,vi,wk,wrx⟩ := S.extractaik_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x) nrxj
  have erx := dotx wrx
  have mrx := S.rowMinus g wrx
  have wn := S.proper g.hx g.ha (Ne.symm (Frame.dax S g)) g.hk.1 wra mrx.2.2.2.2
  have esj : dot a x i j k ⟨B,m,0,-1,(D:Int)-n⟩=s := by
    retain eq; simp only [dot,multValue,Int.sub_mul,Int.neg_mul,Int.zero_mul,Int.one_mul] at eq ⊢
    omega
  have l15 : ua+B<C := by
    have neg := S.negative3 g efk efx erx esj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l16 : vi≤I := by
    have neg := S.negative3 g efk efi erx esj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have neg := S.negative3 g erx era efa efk (by retain mid pair; omega) S.gap
  simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
  coefficients
  omega

end P20.NS
