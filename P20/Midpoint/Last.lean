module

public import P20.Midpoint.Triple

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (S : NS)
variable {a x i j k f r s : Int}
-- The four inputs share one return table.
set_option linter.unusedVariables false

theorem inputi
    {m I J A H B D C Z K : Nat}
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (wfa : f+a=mult x m) (pm : 2≤m)
    (wfx : f+x=mult i I+mult j J) (pI : 0<I) (pJ : 0<J)
    (wfi : f+i=mult a A+mult j H) (pA : 0<A) (pH : 0<H)
    (wfj : f+j=mult a B+mult k D) (pB : 0<B) (pD : 0<D)
    (wfk : f+k=mult a C+mult x Z+mult i K) (pC : 0<C) (pZ : 0<Z) (pK : 0<K)
    (hR : S.P r) (hS : S.P s) (pair : r+s=S.F) (df : r≠f) (w : S.Single (r+i) j) : False := by
  obtain ⟨hj,ba,ik⟩ := S.firstComparisons u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK
  have slack := S.exactSlack u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK ba
  obtain ⟨n,wri,pn,c⟩ := S.longPower th hR.1 g.hi g.hj w
  have jn := S.shortj u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK hj ba c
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
  have hr := hR.1
  have hs := hS.1
  have swap : s+r=S.F := by retain pair; omega
  have eri := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n) (K:=0) (p:=r) (by simpa [word5] using wri)
  have nsji := S.opposite pair (S.atSingle hr g.hi w)
  have nria := S.forbid w g.ha (Frame.daj S g)
  have nrix := S.forbid w g.hx (Frame.dxj S g)
  have nrik := S.forbid w g.hk (Ne.symm (Frame.djk S g))
  have dj := S.diffMult g.hj.1 (Nat.le_of_lt jn)
  have jj : S.mem (mult j n-mult j J-j) := S.usesDiff g.hj jn
  have ii := S.diffMult g.hi.1 ik
  have aa := S.mult_mem g.ha.1 C
  have xx := S.mult_mem g.hx.1 Z
  have ci := S.critUse u wfa ((tx i g.hi).mpr (by simp))
  obtain ⟨u1,v,w1,wsj⟩ := S.extractaxk_ g (hs.2 j g.hj.1 g.hj.2.1) nsji (S.noLoop hs j)
  have esj := dotj wsj
  have msj := S.rowMinus g wsj
  have vm := S.untilCrit g.hx ci nsji msj.2.1
  have l18 : u1+B<A := by
    have neg := S.negative3 g efi efj eri esj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l19 : 0<w1 := by
    have neg := S.negative3 g esj efa efi (z:=⟨-1,0,1,0,0⟩) (t:=i-a) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nria
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have ki : K=I := by
    apply Classical.byContradiction
    intro d
    have ip : S.mem (mult i K-mult i I-i) := S.usesDiff g.hi (by retain d ik; omega : I<K)
    have rkj : S.Uses (r+k) j := S.via (S.add (S.add aa (S.add xx g.hx.1)) (S.add ip jj)) (by retain wri wfk wfx; omega : _=r+k-j)
    exact S.opposite pair rkj ((S.wordUses g wsj).2.2.2.2 l19)
  obtain ⟨bc,zm⟩ := slack ki
  obtain ⟨A1,I1,J1,K1,wrx⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have erx := dotx wrx
  have l20 : w1≤D := by
    have neg := S.negative3 g efj efk erx esj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l21 : 0<v := by
    have neg := S.negative3 g esj efi efj (z:=⟨-1,0,1,0,0⟩) (t:=i-a) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nria
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have neg := S.negative3 g efa efk eri esj (by retain mid pair; omega) S.gap
  simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
  coefficients
  omega

theorem inputa
    {m I J A H B D C Z K : Nat}
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (wfa : f+a=mult x m) (pm : 2≤m)
    (wfx : f+x=mult i I+mult j J) (pI : 0<I) (pJ : 0<J)
    (wfi : f+i=mult a A+mult j H) (pA : 0<A) (pH : 0<H)
    (wfj : f+j=mult a B+mult k D) (pB : 0<B) (pD : 0<D)
    (wfk : f+k=mult a C+mult x Z+mult i K) (pC : 0<C) (pZ : 0<Z) (pK : 0<K)
    (hR : S.P r) (hS : S.P s) (pair : r+s=S.F) (df : r≠f) (w : S.Single (r+a) j) : False := by
  obtain ⟨hj,ba,ik⟩ := S.firstComparisons u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK
  have slack := S.exactSlack u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK ba
  obtain ⟨n,wra,pn,c⟩ := S.longPower th hR.1 g.ha g.hj w
  have jn := S.shortj u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK hj ba c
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
  have hr := hR.1
  have hs := hS.1
  have swap : s+r=S.F := by retain pair; omega
  have era := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=n) (K:=0) (p:=r) (by simpa [word5] using wra)
  have nsja := S.opposite pair (S.atSingle hr g.ha w)
  have nrax := S.forbid w g.hx (Frame.dxj S g)
  have nrai := S.forbid w g.hi (Frame.dij S g)
  have nrak := S.forbid w g.hk (Ne.symm (Frame.djk S g))
  have dj := S.diffMult g.hj.1 (Nat.le_of_lt jn)
  have jj : S.mem (mult j n-mult j J-j) := S.usesDiff g.hj jn
  have ii := S.diffMult g.hi.1 ik
  have aa := S.mult_mem g.ha.1 C
  have xx := S.mult_mem g.hx.1 Z
  have ci := S.critUse u wfa ((tx i g.hi).mpr (by simp))
  have am : S.mem (mult a C-a) := S.usesPow g.ha pC
  have rkj : S.Uses (r+k) j := S.via (S.add (S.add am (S.add xx g.hx.1)) (S.add ii jj)) (by retain wra wfk wfx; omega : _=r+k-j)
  have nsjk := S.opposite pair rkj
  obtain ⟨u1,v,wsj⟩ := S.extractxi_ g (hs.2 j g.hj.1 g.hj.2.1) nsja (S.noLoop hs j) nsjk
  have esj := dotj wsj
  have l23 : u1<m := by
    have neg := S.negative3 g efa era esj (z:=⟨1,0,0,-1,0⟩) (t:=a-j) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) naj
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l24 : v≤I := by
    have neg := S.negative3 g efx era esj (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nai
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l25 : I≤v := by
    have neg := S.negative3 g esj efa efx (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nrai
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have vi := Nat.le_antisymm l24 l25
  have eq : mult x m=mult x (u1+1)+(mult j n-mult j (J+1)) := by
    retain vi wfa wfx pair mid wra wsj; rw [vi] at wsj
    simp only [word5,zeroMult] at wsj
    rw [nextMult,nextMult]; omega
  have d1 : n=J+1 := by
    apply Classical.byContradiction
    intro neq
    have hj := S.usesDiff g.hj (by retain neq jn; omega : J+1<n)
    exact naj (S.usesMore hj (S.via (S.mult_mem g.hx.1 (u1+1)) (by retain eq wfa; omega)))
  have um : m=u1+1 := by
    rw [d1] at eq
    apply Classical.byContradiction
    intro d
    have c := strictMult g.hx.2.1 (show u1+1<m by retain d l23; omega)
    retain eq c; omega
  obtain ⟨X,N,T,L,wsa⟩ := S.extractxijk_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a)
  have esa := dota wsa
  have l26 : X+Z<u1 := by
    have neg := S.negative3 g esj esa efk (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nkj
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have lt : I<K := by
    apply Nat.lt_of_not_ge
    intro le
    have e := (slack (Nat.le_antisymm le ik)).2
    retain e um l26; omega
  have ip : S.mem (mult i K-mult i I-i) := S.usesDiff g.hi lt
  have rki : S.Uses (r+k) i := S.via (S.add (S.add am (S.add xx g.hx.1)) (S.add ip dj)) (by retain wra wfk wfx; omega : _=r+k-i)
  have nsik := S.opposite pair rki
  obtain ⟨y,z,h,wsi⟩ := S.extractaxj_ g (hs.2 i g.hi.1 g.hi.2.1) (S.noLoop hs i) nsik
  have esi := doti wsi
  have l27 : y+B≤A := by
    have neg := S.negative3 g efi efj era esi (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l28 : z+Z<u1 := by
    have neg := S.negative3 g esj esi efk (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nkj
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have nji := S.notThere tj g.hi (by simp [Ne.symm (Frame.dai S g),(Frame.dik S g)])
  have l29 : H<h := by
    have neg := S.negative3 g esi esj efi (z:=⟨0,0,-1,1,0⟩) (t:=j-i) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nji
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have nrji := S.opposite swap ((S.wordUses g wsi).2.2.2.1 (by retain l29; omega))
  obtain ⟨g1,e,n1,wrj⟩ := S.extractaxk_ g (hr.2 j g.hj.1 g.hj.2.1) nrji (S.noLoop hr j)
  have erj := dotj wrj
  have l30 : e≤1 := by
    have neg := S.negative3 g efa efx erj esj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l31 : n1<D := by
    have neg := S.negative3 g efj efi erj esj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l32 : B≤g1 := by
    have neg := S.negative3 g erj efa efj (z:=⟨0,0,0,0,0⟩) (t:=0) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) hs.1
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have nsaj := S.opposite pair ((S.wordUses g wrj).1 (by retain pB l32; omega))
  have tz := S.noCoeff (S.wordUses g wsa).2.2.2.1 nsaj
  have l33 : L≤D := by
    have neg := S.negative3 g efj efk erj esa (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l34 : N≤I := by
    have neg := S.negative3 g efx efi era esa (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have neg := S.negative3 g esa esj efx efj (by retain mid pair; omega) S.gap
  simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
  coefficients
  omega

theorem inputk
    {m I J A H B D C Z K : Nat}
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (wfa : f+a=mult x m) (pm : 2≤m)
    (wfx : f+x=mult i I+mult j J) (pI : 0<I) (pJ : 0<J)
    (wfi : f+i=mult a A+mult j H) (pA : 0<A) (pH : 0<H)
    (wfj : f+j=mult a B+mult k D) (pB : 0<B) (pD : 0<D)
    (wfk : f+k=mult a C+mult x Z+mult i K) (pC : 0<C) (pZ : 0<Z) (pK : 0<K)
    (hR : S.P r) (hS : S.P s) (pair : r+s=S.F) (df : r≠f) (w : S.Single (r+k) j) : False := by
  obtain ⟨hj,ba,ik⟩ := S.firstComparisons u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK
  have slack := S.exactSlack u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK ba
  obtain ⟨n,wrk,pn,c⟩ := S.longPower th hR.1 g.hk g.hj w
  have jn := S.shortj u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK hj ba c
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
  have hr := hR.1
  have hs := hS.1
  have swap : s+r=S.F := by retain pair; omega
  have erk := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=0) (J:=n) (p:=r) (by simpa [word5] using wrk)
  have nsjk := S.opposite pair (S.atSingle hr g.hk w)
  have nrka := S.forbid w g.ha (Frame.daj S g)
  have nrkx := S.forbid w g.hx (Frame.dxj S g)
  have nrki := S.forbid w g.hi (Frame.dij S g)
  have dj := S.diffMult g.hj.1 (Nat.le_of_lt jn)
  have jj : S.mem (mult j n-mult j J-j) := S.usesDiff g.hj jn
  have ii := S.diffMult g.hi.1 ik
  have aa := S.mult_mem g.ha.1 C
  have xx := S.mult_mem g.hx.1 Z
  have ci := S.critUse u wfa ((tx i g.hi).mpr (by simp))
  obtain ⟨X,N,T,L,wsa⟩ := S.extractxijk_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a)
  have esa := dota wsa
  have msa := S.rowMinus g wsa
  have xm := S.sameInput g.hx hf hs (by retain df pair mid; omega) wfa msa.2.1
  have l36 : N<I := by
    have neg := S.negative3 g efx efj erk esa (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l37 : L≤1 := by
    have neg := S.negative3 g efx efk erk esa (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l38 : J<T := by
    have neg := S.negative3 g esa efa efx (z:=⟨0,0,-1,0,1⟩) (t:=k-i) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nrki
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have nrja := S.opposite swap ((S.wordUses g wsa).2.2.2.1 (by retain l38; omega))
  obtain ⟨ex,cj,ck,wrj⟩ := S.extractxik_ g (hr.2 j g.hj.1 g.hj.2.1) nrja (S.noLoop hr j)
  have erj := dotj wrj
  obtain ⟨rx,ri,rj,rk,wra⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have era := dota wra
  have l39 : cj≤I := by
    have neg := S.negative3 g efx efi erj esa (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l40 : ck+L=0 := by
    have neg := S.negative3 g efx efk erj esa (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l41 : Z+rx<ex := by
    have neg := S.negative3 g erj era efk (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nkj
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have nsxj := S.opposite pair ((S.wordUses g wrj).2.1 (by retain l41; omega))
  obtain ⟨u1,v,w1,wsx⟩ := S.extractaik_ g (hs.2 x g.hx.1 g.hx.2.1) (S.noLoop hs x) nsxj
  have esx := dotx wsx
  have l42 : v<I := by
    have neg := S.negative3 g efx efj erk esx (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l43 : w1≤1 := by
    have neg := S.negative3 g efx efk erk esx (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l44 : A≤u1 := by
    have neg := S.negative3 g esx efx efi (z:=⟨-1,0,0,0,1⟩) (t:=k-a) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nrka
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have neg := S.negative3 g efi efx erj esx (by retain mid pair; omega) S.gap
  simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
  coefficients
  omega

theorem inputx
    {m I J A H B D C Z K : Nat}
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (wfa : f+a=mult x m) (pm : 2≤m)
    (wfx : f+x=mult i I+mult j J) (pI : 0<I) (pJ : 0<J)
    (wfi : f+i=mult a A+mult j H) (pA : 0<A) (pH : 0<H)
    (wfj : f+j=mult a B+mult k D) (pB : 0<B) (pD : 0<D)
    (wfk : f+k=mult a C+mult x Z+mult i K) (pC : 0<C) (pZ : 0<Z) (pK : 0<K)
    (hR : S.P r) (hS : S.P s) (pair : r+s=S.F) (df : r≠f) (w : S.Single (r+x) j) : False := by
  obtain ⟨hj,ba,ik⟩ := S.firstComparisons u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK
  have slack := S.exactSlack u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK ba
  obtain ⟨n,wrx,pn,c⟩ := S.longPower th hR.1 g.hx g.hj w
  have jn := S.shortj u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK hj ba c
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
  have hr := hR.1
  have hs := hS.1
  have swap : s+r=S.F := by retain pair; omega
  have erx := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=0) (J:=n) (K:=0) (p:=r) (by simpa [word5] using wrx)
  have nsjx := S.opposite pair (S.atSingle hr g.hx w)
  have nrxa := S.forbid w g.ha (Frame.daj S g)
  have nrxi := S.forbid w g.hi (Frame.dij S g)
  have nrxk := S.forbid w g.hk (Ne.symm (Frame.djk S g))
  have dj := S.diffMult g.hj.1 (Nat.le_of_lt jn)
  have jj : S.mem (mult j n-mult j J-j) := S.usesDiff g.hj jn
  have ii := S.diffMult g.hi.1 ik
  have aa := S.mult_mem g.ha.1 C
  have xx := S.mult_mem g.hx.1 Z
  have ci := S.critUse u wfa ((tx i g.hi).mpr (by simp))
  obtain ⟨X,N,T,L,wsa⟩ := S.extractxijk_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a)
  have esa := dota wsa
  have msa := S.rowMinus g wsa
  have xm := S.sameInput g.hx hf hs (by retain df pair mid; omega) wfa msa.2.1
  have l36 : N<I := by
    have neg := S.negative3 g efx efj erx esa (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l37 : L≤0 := by
    have neg := S.negative3 g efx efk erx esa (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l38 : J<T := by
    have neg := S.negative3 g esa efa efx (z:=⟨0,1,-1,0,0⟩) (t:=x-i) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nrxi
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have nrja := S.opposite swap ((S.wordUses g wsa).2.2.2.1 (by retain l38; omega))
  obtain ⟨ex,cj,ck,wrj⟩ := S.extractxik_ g (hr.2 j g.hj.1 g.hj.2.1) nrja (S.noLoop hr j)
  have erj := dotj wrj
  obtain ⟨rx,ri,rj,rk,wra⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have era := dota wra
  have l39 : cj≤I := by
    have neg := S.negative3 g efx efi erj esa (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l40 : ck+L=0 := by
    have neg := S.negative3 g efx efk erj esa (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l41 : Z+rx<ex := by
    have neg := S.negative3 g erj era efk (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nkj
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have nsxj := S.opposite pair ((S.wordUses g wrj).2.1 (by retain l41; omega))
  have rkj : S.Uses (r+k) j := S.via (S.add (S.add aa xx) (S.add ii jj)) (by retain wrx wfk wfx; omega : _=r+k-j)
  have nsjk := S.opposite pair rkj
  obtain ⟨u1,v,wsj⟩ := S.extractai_ g (hs.2 j g.hj.1 g.hj.2.1) nsjx (S.noLoop hs j) nsjk
  have esj := dotj wsj
  have l46 : v≤I := by
    have neg := S.negative3 g efx erx esj (z:=⟨1,0,-1,0,0⟩) (t:=a-i) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nai
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l47 : B+C<u1 := by
    have neg := S.negative3 g esj efj efk (z:=⟨0,0,0,0,0⟩) (t:=0) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) hr.1
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have nraj := S.opposite swap ((S.wordUses g wsj).1 (by retain l47; omega))
  have ja0 := S.noCoeff (S.wordUses g wra).2.2.2.1 nraj
  have l48 : ri≤I := by
    have neg := S.negative3 g efx efi era esa (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have l49 : D<rk := by
    have neg := S.negative3 g era erj efx efj (by retain mid pair; omega) S.gap
    simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
    coefficients
    omega
  have neg := S.negative3 g efj era esj (z:=⟨1,0,0,0,-1⟩) (t:=a-k) (by retain; simp [dot] <;> omega) (by retain mid pair; omega) nak
  simp only [Vec.Neg,Vec.plus,Vec.minus] at neg
  coefficients
  omega

theorem noTriple
    {m I J A H B D C Z K : Nat}
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (wfa : f+a=mult x m) (pm : 2≤m)
    (wfx : f+x=mult i I+mult j J) (pI : 0<I) (pJ : 0<J)
    (wfi : f+i=mult a A+mult j H) (pA : 0<A) (pH : 0<H)
    (wfj : f+j=mult a B+mult k D) (pB : 0<B) (pD : 0<D)
    (wfk : f+k=mult a C+mult x Z+mult i K) (pC : 0<C) (pZ : 0<Z) (pK : 0<K)
    : False := by
  obtain ⟨r,s,b,hR,hS,pair,df,hb,ne,w⟩ := S.outerPair u g.hj (Ne.symm (Frame.dxj S g))
  rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
  · exact S.inputi u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK hR hS pair df w
  · exact S.inputa u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK hR hS pair df w
  · exact S.inputx u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK hR hS pair df w
  · exact ne rfl
  · exact S.inputk u th g t wfa pm wfx pI pJ wfi pA pH wfj pB pD wfk pC pZ pK hR hS pair df w

end P20.NS
