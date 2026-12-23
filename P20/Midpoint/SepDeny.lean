module

public import P20.Midpoint.SepCuts
public import P20.Midpoint.Extract

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (S : NS)
variable {a x i j k f r s : Int}
-- All four supports are kept even if a certificate uses fewer of them.
set_option linter.unusedVariables false

theorem deny2sepx
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+x) i j)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrj : S.Single (r+j) i) (wri : S.Single (r+i) j)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,w1,p1i⟩ := (S.longSplit th g.hi g.hj dij tx sep).1
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2j,w2,p2j⟩ := (S.longSplit th g.hi g.hj dij tx sep).2
  have e2 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3j,w3,p3a⟩ := S.extractaj_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e3 := doti w3
  obtain ⟨n4a,n4j,w4,p4j⟩ := S.extractaj_j g ((ti j g.hj).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e4 := doti w4
  obtain ⟨n5a,n5k,w5,p5a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e5 := dotj w5
  obtain ⟨n6a,n6k,w6,p6k⟩ := S.extractak_k g ((tj k g.hk).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n9x,n9i,n9j,n9k,w9⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e9 := dota w9
  obtain ⟨n10a,n10i,n10j,n10k,w10⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e10 := dotx w10
  obtain ⟨n11j,w11,p11j,_⟩ := S.longPower th hr g.hi g.hj wri
  have e11 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n11j) (K:=0) (p:=r) (by simpa [word5] using w11)
  obtain ⟨n12i,w12,p12i,_⟩ := S.longPower th hr g.hj g.hi wrj
  have e12 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n12i) (K:=0) (p:=r) (by simpa [word5] using w12)
  obtain ⟨n17a,n17x,n17k,w17⟩ := S.extractaxk_ g (hs.2 j g.hj.1 g.hj.2.1) (S.opposite pair (S.atSingle hr g.hi wri)) (S.noLoop hs j)
  have e17 := dotj w17
  obtain ⟨n18a,n18x,n18i,n18j,w18⟩ := S.extractaxij_ g (hs.2 k g.hk.1 g.hk.2.1) (S.noLoop hs k)
  have e18 := dotk w18
  exact S.cuts2sepx g u.mid pair hf hr hs
    p0x p1i p2j p3a p4j p5a p6k p11j p12i
    e0 e1 e2 e3 e4 e5 e6 e9 e10 e11 e12 e17 e18
    (S.forbid u.fa g.hi (Ne.symm dxi)) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)])) (S.forbid wri g.ha daj) (S.forbid wri g.hk (Ne.symm djk))

theorem deny2sepi
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+i) a j)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrj : S.Single (r+j) a) (wra : S.Single (r+a) j)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i⟩ := S.extractij_i g ((tx i g.hi).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e1 := dotx w1
  obtain ⟨n3a,w3,p3a⟩ := (S.longSplit th g.ha g.hj daj ti sep).1
  have e3 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4j,w4,p4j⟩ := (S.longSplit th g.ha g.hj daj ti sep).2
  have e4 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n4j) (K:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5a,n5k,w5,p5a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e5 := dotj w5
  obtain ⟨n6a,n6k,w6,p6k⟩ := S.extractak_k g ((tj k g.hk).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n7a,n7i,w7,p7a⟩ := S.extractai_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hx (by simp [(Ne.symm dax),dxi])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dij)])) (S.noLoop hf k)
  have e7 := dotk w7
  obtain ⟨n8a,n8i,w8,p8i⟩ := S.extractai_i g ((tk i g.hi).mpr (by simp)) (S.notThere tk g.hx (by simp [(Ne.symm dax),dxi])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dij)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n9j,w9,p9j,_⟩ := S.longPower th hr g.ha g.hj wra
  have e9 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=n9j) (K:=0) (p:=r) (by simpa [word5] using w9)
  obtain ⟨n11a,n11x,n11j,n11k,w11⟩ := S.extractaxjk_ g (hr.2 i g.hi.1 g.hi.2.1) (S.noLoop hr i)
  have e11 := doti w11
  obtain ⟨n12a,w12,p12a,_⟩ := S.longPower th hr g.hj g.ha wrj
  have e12 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n12a) (X:=0) (I:=0) (K:=0) (p:=r) (by simpa [word5] using w12)
  obtain ⟨n13a,n13x,n13i,n13j,w13⟩ := S.extractaxij_ g (hr.2 k g.hk.1 g.hk.2.1) (S.noLoop hr k)
  have e13 := dotk w13
  obtain ⟨n14x,n14i,n14k,w14⟩ := S.extractxik_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a) (S.opposite pair (S.atSingle hr g.hj wrj))
  have e14 := dota w14
  obtain ⟨n15a,n15i,n15j,n15k,w15⟩ := S.extractaijk_ g (hs.2 x g.hx.1 g.hx.2.1) (S.noLoop hs x)
  have e15 := dotx w15
  exact S.cuts2sepi g u.mid pair hf hr hs
    p0x p1i p3a p4j p5a p6k p7a p8i p9j p12a
    e0 e1 e3 e4 e5 e6 e7 e8 e9 e11 e12 e13 e14 e15
    (S.forbid u.fa g.hi (Ne.symm dxi)) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.notThere tk g.hx (by simp [(Ne.symm dax),dxi])) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)])) (S.forbid wrj g.hx (Ne.symm dax))

theorem deny2sepj
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+j) a k)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrk : S.Single (r+k) a) (wra : S.Single (r+a) k)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i⟩ := S.extractij_i g ((tx i g.hi).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e1 := dotx w1
  obtain ⟨n2i,n2j,w2,p2j⟩ := S.extractij_j g ((tx j g.hj).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e2 := dotx w2
  obtain ⟨n3a,n3j,w3,p3a⟩ := S.extractaj_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e3 := doti w3
  obtain ⟨n4a,n4j,w4,p4j⟩ := S.extractaj_j g ((ti j g.hj).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e4 := doti w4
  obtain ⟨n5a,w5,p5a⟩ := (S.longSplit th g.ha g.hk dak tj sep).1
  have e5 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n5a) (X:=0) (I:=0) (K:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6k,w6,p6k⟩ := (S.longSplit th g.ha g.hk dak tj sep).2
  have e6 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=0) (K:=n6k) (p:=f) (by simpa [word5] using w6)
  obtain ⟨n8a,n8i,w8,p8i⟩ := S.extractai_i g ((tk i g.hi).mpr (by simp)) (S.notThere tk g.hx (by simp [(Ne.symm dax),dxi])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dij)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n9k,w9,p9k,_⟩ := S.longPower th hr g.ha g.hk wra
  have e9 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=0) (K:=n9k) (p:=r) (by simpa [word5] using w9)
  obtain ⟨n11a,n11x,n11j,n11k,w11⟩ := S.extractaxjk_ g (hr.2 i g.hi.1 g.hi.2.1) (S.noLoop hr i)
  have e11 := doti w11
  obtain ⟨n13a,w13,p13a,_⟩ := S.longPower th hr g.hk g.ha wrk
  have e13 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n13a) (X:=0) (I:=0) (J:=0) (p:=r) (by simpa [word5] using w13)
  exact S.cuts2sepj g u.mid pair hf hr hs
    p0x p1i p2j p3a p4j p5a p6k p8i p9k p13a
    e0 e1 e2 e3 e4 e5 e6 e8 e9 e11 e13
    (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.forbid wrk g.hj (Ne.symm daj)) (S.forbid wrk g.hx (Ne.symm dax))

theorem deny2sepk
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+k) a i)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wri : S.Single (r+i) a) (wra : S.Single (r+a) i)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i⟩ := S.extractij_i g ((tx i g.hi).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e1 := dotx w1
  obtain ⟨n2i,n2j,w2,p2j⟩ := S.extractij_j g ((tx j g.hj).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e2 := dotx w2
  obtain ⟨n3a,n3j,w3,p3a⟩ := S.extractaj_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e3 := doti w3
  obtain ⟨n4a,n4j,w4,p4j⟩ := S.extractaj_j g ((ti j g.hj).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e4 := doti w4
  obtain ⟨n5a,n5k,w5,p5a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e5 := dotj w5
  obtain ⟨n6a,n6k,w6,p6k⟩ := S.extractak_k g ((tj k g.hk).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n7a,w7,p7a⟩ := (S.longSplit th g.ha g.hi dai tk sep).1
  have e7 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n7a) (X:=0) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w7)
  obtain ⟨n8i,w8,p8i⟩ := (S.longSplit th g.ha g.hi dai tk sep).2
  have e8 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n8i) (J:=0) (p:=f) (by simpa [word5] using w8)
  obtain ⟨n9i,w9,p9i,_⟩ := S.longPower th hr g.ha g.hi wra
  have e9 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=n9i) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w9)
  obtain ⟨n10a,n10i,n10j,n10k,w10⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e10 := dotx w10
  obtain ⟨n11a,w11,p11a,_⟩ := S.longPower th hr g.hi g.ha wri
  have e11 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n11a) (X:=0) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w11)
  obtain ⟨n12a,n12x,n12i,n12k,w12⟩ := S.extractaxik_ g (hr.2 j g.hj.1 g.hj.2.1) (S.noLoop hr j)
  have e12 := dotj w12
  obtain ⟨n14x,n14j,n14k,w14⟩ := S.extractxjk_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a) (S.opposite pair (S.atSingle hr g.hi wri))
  have e14 := dota w14
  obtain ⟨n15a,n15i,n15j,n15k,w15⟩ := S.extractaijk_ g (hs.2 x g.hx.1 g.hx.2.1) (S.noLoop hs x)
  have e15 := dotx w15
  obtain ⟨n16x,n16j,n16k,w16⟩ := S.extractxjk_ g (hs.2 i g.hi.1 g.hi.2.1) (S.opposite pair (S.atSingle hr g.ha wra)) (S.noLoop hs i)
  have e16 := doti w16
  obtain ⟨n17a,n17x,n17i,n17k,w17⟩ := S.extractaxik_ g (hs.2 j g.hj.1 g.hj.2.1) (S.noLoop hs j)
  have e17 := dotj w17
  exact S.cuts2sepk g u.mid pair hf hr hs
    p0x p1i p2j p3a p4j p5a p6k p7a p8i p9i p11a
    e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e14 e15 e16 e17
    (S.forbid u.fa g.hi (Ne.symm dxi)) (S.forbid u.fa g.hk (Ne.symm dxk)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tk g.hx (by simp [(Ne.symm dax),dxi])) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)])) (S.forbid wra g.hj (Ne.symm dij)) (S.forbid wra g.hx dxi) (S.forbid wri g.hk (Ne.symm dak))

theorem deny3sepx
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (sep : ¬S.Together (f+x) i j)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrj : S.Single (r+j) i) (wri : S.Single (r+i) j)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,w1,p1i⟩ := (S.longSplit th g.hi g.hj dij tx sep).1
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2j,w2,p2j⟩ := (S.longSplit th g.hi g.hj dij tx sep).2
  have e2 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3j,w3,p3a⟩ := S.extractaj_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e3 := doti w3
  obtain ⟨n4a,n4j,w4,p4j⟩ := S.extractaj_j g ((ti j g.hj).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e4 := doti w4
  obtain ⟨n5a,n5k,w5,p5a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e5 := dotj w5
  obtain ⟨n6a,n6k,w6,p6k⟩ := S.extractak_k g ((tj k g.hk).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n8a,n8x,n8i,w8,p8x⟩ := S.extractaxi_x g ((tk x g.hx).mpr (by simp)) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj),(Ne.symm dij)])) (S.noLoop hf k)
  have e8 := dotk w8
  exact S.cuts3sepx g u.mid pair hf hr hs
    p0x p1i p2j p3a p4j p5a p6k p8x
    e0 e1 e2 e3 e4 e5 e6 e8
    (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))

theorem deny3sepi
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (sep : ¬S.Together (f+i) a j)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrj : S.Single (r+j) a) (wra : S.Single (r+a) j)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i⟩ := S.extractij_i g ((tx i g.hi).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e1 := dotx w1
  obtain ⟨n2i,n2j,w2,p2j⟩ := S.extractij_j g ((tx j g.hj).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e2 := dotx w2
  obtain ⟨n3a,w3,p3a⟩ := (S.longSplit th g.ha g.hj daj ti sep).1
  have e3 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4j,w4,p4j⟩ := (S.longSplit th g.ha g.hj daj ti sep).2
  have e4 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n4j) (K:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n6a,n6k,w6,p6k⟩ := S.extractak_k g ((tj k g.hk).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n8a,n8x,n8i,w8,p8x⟩ := S.extractaxi_x g ((tk x g.hx).mpr (by simp)) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj),(Ne.symm dij)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n10j,w10,p10j,_⟩ := S.longPower th hr g.ha g.hj wra
  have e10 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=n10j) (K:=0) (p:=r) (by simpa [word5] using w10)
  obtain ⟨n11a,n11i,n11j,n11k,w11⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e11 := dotx w11
  exact S.cuts3sepi g u.mid pair hf hr hs
    p0x p1i p2j p3a p4j p6k p8x p10j
    e0 e1 e2 e3 e4 e6 e8 e10 e11
    (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.forbid wra g.hx dxj)

theorem deny3sepj
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (sep : ¬S.Together (f+j) a k)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrk : S.Single (r+k) a) (wra : S.Single (r+a) k)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i⟩ := S.extractij_i g ((tx i g.hi).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e1 := dotx w1
  obtain ⟨n2i,n2j,w2,p2j⟩ := S.extractij_j g ((tx j g.hj).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e2 := dotx w2
  obtain ⟨n3a,n3j,w3,p3a⟩ := S.extractaj_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e3 := doti w3
  obtain ⟨n4a,n4j,w4,p4j⟩ := S.extractaj_j g ((ti j g.hj).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e4 := doti w4
  obtain ⟨n5a,w5,p5a⟩ := (S.longSplit th g.ha g.hk dak tj sep).1
  have e5 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n5a) (X:=0) (I:=0) (K:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6k,w6,p6k⟩ := (S.longSplit th g.ha g.hk dak tj sep).2
  have e6 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=0) (K:=n6k) (p:=f) (by simpa [word5] using w6)
  obtain ⟨n9a,n9x,n9i,w9,p9i⟩ := S.extractaxi_i g ((tk i g.hi).mpr (by simp)) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj),(Ne.symm dij)])) (S.noLoop hf k)
  have e9 := dotk w9
  obtain ⟨n10k,w10,p10k,_⟩ := S.longPower th hr g.ha g.hk wra
  have e10 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=0) (K:=n10k) (p:=r) (by simpa [word5] using w10)
  obtain ⟨n12a,n12x,n12j,n12k,w12⟩ := S.extractaxjk_ g (hr.2 i g.hi.1 g.hi.2.1) (S.noLoop hr i)
  have e12 := doti w12
  obtain ⟨n14a,w14,p14a,_⟩ := S.longPower th hr g.hk g.ha wrk
  have e14 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n14a) (X:=0) (I:=0) (J:=0) (p:=r) (by simpa [word5] using w14)
  exact S.cuts3sepj g u.mid pair hf hr hs
    p0x p1i p2j p3a p4j p5a p6k p9i p10k p14a
    e0 e1 e2 e3 e4 e5 e6 e9 e10 e12 e14
    (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.forbid wrk g.hj (Ne.symm daj)) (S.forbid wrk g.hx (Ne.symm dax))

theorem deny5sepx
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j,k] [a,k] [a,x])
    (sep : ¬S.Together (f+x) i j)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrj : S.Single (r+j) i) (wri : S.Single (r+i) j)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,w1,p1i⟩ := (S.longSplit th g.hi g.hj dij tx sep).1
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2j,w2,p2j⟩ := (S.longSplit th g.hi g.hj dij tx sep).2
  have e2 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3j,n3k,w3,p3a⟩ := S.extractajk_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj,dxk])) (S.noLoop hf i)
  have e3 := doti w3
  obtain ⟨n5a,n5j,n5k,w5,p5k⟩ := S.extractajk_k g ((ti k g.hk).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj,dxk])) (S.noLoop hf i)
  have e5 := doti w5
  obtain ⟨n8a,n8x,w8,p8a⟩ := S.extractax_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n9a,n9x,w9,p9x⟩ := S.extractax_x g ((tk x g.hx).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e9 := dotk w9
  obtain ⟨n12j,w12,p12j,_⟩ := S.longPower th hr g.hi g.hj wri
  have e12 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n12j) (K:=0) (p:=r) (by simpa [word5] using w12)
  obtain ⟨n14a,n14x,n14i,n14j,w14⟩ := S.extractaxij_ g (hr.2 k g.hk.1 g.hk.2.1) (S.noLoop hr k)
  have e14 := dotk w14
  exact S.cuts5sepx g u.mid pair hf hr hs
    p0x p1i p2j p3a p5k p8a p9x p12j
    e0 e1 e2 e3 e5 e8 e9 e12 e14
    (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.forbid wri g.hx dxj)

theorem deny5sepj
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j,k] [a,k] [a,x])
    (sep : ¬S.Together (f+j) a k)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrk : S.Single (r+k) a) (wra : S.Single (r+a) k)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n2i,n2j,w2,p2j⟩ := S.extractij_j g ((tx j g.hj).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e2 := dotx w2
  obtain ⟨n6a,w6,p6a⟩ := (S.longSplit th g.ha g.hk dak tj sep).1
  have e6 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n6a) (X:=0) (I:=0) (K:=0) (p:=f) (by simpa [word5] using w6)
  obtain ⟨n7k,w7,p7k⟩ := (S.longSplit th g.ha g.hk dak tj sep).2
  have e7 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=0) (K:=n7k) (p:=f) (by simpa [word5] using w7)
  obtain ⟨n8a,n8x,w8,p8a⟩ := S.extractax_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n10k,w10,p10k,_⟩ := S.longPower th hr g.ha g.hk wra
  have e10 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=0) (K:=n10k) (p:=r) (by simpa [word5] using w10)
  exact S.cuts5sepj g u.mid pair hf hr hs
    p0x p2j p6a p7k p8a p10k
    e0 e2 e6 e7 e8 e10

theorem deny6sepia
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+i) a j)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wra : S.Single (r+a) i)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n4a,w4,p4a⟩ := (S.longSplit th g.ha g.hj daj ti sep).1
  have e4 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n4a) (X:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5j,w5,p5j⟩ := (S.longSplit th g.ha g.hj daj ti sep).2
  have e5 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n5j) (K:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n7a,n7k,w7,p7k⟩ := S.extractak_k g ((tj k g.hk).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e7 := dotj w7
  obtain ⟨n8a,n8i,w8,p8a⟩ := S.extractai_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hx (by simp [(Ne.symm dax),dxi])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dij)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n10i,w10,p10i,_⟩ := S.longPower th hr g.ha g.hi wra
  have e10 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=n10i) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w10)
  obtain ⟨n11a,n11i,n11j,n11k,w11⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e11 := dotx w11
  exact S.cuts6sepia g u.mid pair hf hr hs
    p0x p4a p5j p7k p8a p10i
    e0 e4 e5 e7 e8 e10 e11
    (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.forbid wra g.hx dxi)

theorem deny6sepix
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+i) a j)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrx : S.Single (r+x) i)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n3i,n3j,n3k,w3,p3k⟩ := S.extractijk_k g ((tx k g.hk).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj,dak])) (S.noLoop hf x)
  have e3 := dotx w3
  obtain ⟨n4a,w4,p4a⟩ := (S.longSplit th g.ha g.hj daj ti sep).1
  have e4 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n4a) (X:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5j,w5,p5j⟩ := (S.longSplit th g.ha g.hj daj ti sep).2
  have e5 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n5j) (K:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n7a,n7k,w7,p7k⟩ := S.extractak_k g ((tj k g.hk).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e7 := dotj w7
  obtain ⟨n8a,n8i,w8,p8a⟩ := S.extractai_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hx (by simp [(Ne.symm dax),dxi])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dij)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n10x,n10i,n10j,n10k,w10⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e10 := dota w10
  obtain ⟨n11i,w11,p11i,_⟩ := S.longPower th hr g.hx g.hi wrx
  have e11 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n11i) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w11)
  exact S.cuts6sepix g u.mid pair hf hr hs
    p3k p4a p5j p7k p8a p11i
    e3 e4 e5 e7 e8 e10 e11
    (S.forbid wrx g.ha dai)

theorem deny6sepij
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+i) a j)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrj : S.Single (r+j) i)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,n1k,w1,p1i⟩ := S.extractijk_i g ((tx i g.hi).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj,dak])) (S.noLoop hf x)
  have e1 := dotx w1
  obtain ⟨n4a,w4,p4a⟩ := (S.longSplit th g.ha g.hj daj ti sep).1
  have e4 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n4a) (X:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5j,w5,p5j⟩ := (S.longSplit th g.ha g.hj daj ti sep).2
  have e5 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n5j) (K:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6a,n6k,w6,p6a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n7a,n7k,w7,p7k⟩ := S.extractak_k g ((tj k g.hk).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e7 := dotj w7
  obtain ⟨n8a,n8i,w8,p8a⟩ := S.extractai_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hx (by simp [(Ne.symm dax),dxi])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dij)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n10x,n10i,n10j,n10k,w10⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e10 := dota w10
  obtain ⟨n13i,w13,p13i,_⟩ := S.longPower th hr g.hj g.hi wrj
  have e13 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n13i) (K:=0) (p:=r) (by simpa [word5] using w13)
  exact S.cuts6sepij g u.mid pair hf hr hs
    p0x p1i p4a p5j p6a p7k p8a p13i
    e0 e1 e4 e5 e6 e7 e8 e10 e13
    (S.forbid wrj g.ha dai)

theorem deny6sepik
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+i) a j)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrk : S.Single (r+k) i)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n3i,n3j,n3k,w3,p3k⟩ := S.extractijk_k g ((tx k g.hk).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj,dak])) (S.noLoop hf x)
  have e3 := dotx w3
  obtain ⟨n4a,w4,p4a⟩ := (S.longSplit th g.ha g.hj daj ti sep).1
  have e4 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n4a) (X:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n8a,n8i,w8,p8a⟩ := S.extractai_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hx (by simp [(Ne.symm dax),dxi])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dij)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n10x,n10i,n10j,n10k,w10⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e10 := dota w10
  obtain ⟨n14i,w14,p14i,_⟩ := S.longPower th hr g.hk g.hi wrk
  have e14 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n14i) (J:=0) (p:=r) (by simpa [word5] using w14)
  exact S.cuts6sepik g u.mid pair hf hr hs
    p0x p3k p4a p8a p14i
    e0 e3 e4 e8 e10 e14

theorem deny6sepja
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+j) a k)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wra : S.Single (r+a) j)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n2i,n2j,n2k,w2,p2j⟩ := S.extractijk_j g ((tx j g.hj).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj,dak])) (S.noLoop hf x)
  have e2 := dotx w2
  obtain ⟨n4a,n4j,w4,p4a⟩ := S.extractaj_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e4 := doti w4
  obtain ⟨n6a,w6,p6a⟩ := (S.longSplit th g.ha g.hk dak tj sep).1
  have e6 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n6a) (X:=0) (I:=0) (K:=0) (p:=f) (by simpa [word5] using w6)
  obtain ⟨n7k,w7,p7k⟩ := (S.longSplit th g.ha g.hk dak tj sep).2
  have e7 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=0) (K:=n7k) (p:=f) (by simpa [word5] using w7)
  obtain ⟨n8a,n8i,w8,p8a⟩ := S.extractai_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hx (by simp [(Ne.symm dax),dxi])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dij)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n10j,w10,p10j,_⟩ := S.longPower th hr g.ha g.hj wra
  have e10 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=n10j) (K:=0) (p:=r) (by simpa [word5] using w10)
  obtain ⟨n11a,n11i,n11j,n11k,w11⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e11 := dotx w11
  exact S.cuts6sepja g u.mid pair hf hr hs
    p0x p2j p4a p6a p7k p8a p10j
    e0 e2 e4 e6 e7 e8 e10 e11
    (S.forbid u.fa g.hj (Ne.symm dxj)) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))

theorem deny6sepjx
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+j) a k)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrx : S.Single (r+x) j)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n1i,n1j,n1k,w1,p1i⟩ := S.extractijk_i g ((tx i g.hi).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj,dak])) (S.noLoop hf x)
  have e1 := dotx w1
  obtain ⟨n4a,n4j,w4,p4a⟩ := S.extractaj_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e4 := doti w4
  obtain ⟨n6a,w6,p6a⟩ := (S.longSplit th g.ha g.hk dak tj sep).1
  have e6 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n6a) (X:=0) (I:=0) (K:=0) (p:=f) (by simpa [word5] using w6)
  obtain ⟨n7k,w7,p7k⟩ := (S.longSplit th g.ha g.hk dak tj sep).2
  have e7 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=0) (K:=n7k) (p:=f) (by simpa [word5] using w7)
  obtain ⟨n10x,n10i,n10j,n10k,w10⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e10 := dota w10
  obtain ⟨n11j,w11,p11j,_⟩ := S.longPower th hr g.hx g.hj wrx
  have e11 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=0) (J:=n11j) (K:=0) (p:=r) (by simpa [word5] using w11)
  exact S.cuts6sepjx g u.mid pair hf hr hs
    p1i p4a p6a p7k p11j
    e1 e4 e6 e7 e10 e11
    (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.forbid wrx g.ha daj)

theorem deny6sepji
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+j) a k)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wri : S.Single (r+i) j)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,n1k,w1,p1i⟩ := S.extractijk_i g ((tx i g.hi).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj,dak])) (S.noLoop hf x)
  have e1 := dotx w1
  obtain ⟨n4a,n4j,w4,p4a⟩ := S.extractaj_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e4 := doti w4
  obtain ⟨n6a,w6,p6a⟩ := (S.longSplit th g.ha g.hk dak tj sep).1
  have e6 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n6a) (X:=0) (I:=0) (K:=0) (p:=f) (by simpa [word5] using w6)
  obtain ⟨n10x,n10i,n10j,n10k,w10⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e10 := dota w10
  obtain ⟨n12j,w12,p12j,_⟩ := S.longPower th hr g.hi g.hj wri
  have e12 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n12j) (K:=0) (p:=r) (by simpa [word5] using w12)
  exact S.cuts6sepji g u.mid pair hf hr hs
    p0x p1i p4a p6a p12j
    e0 e1 e4 e6 e10 e12

theorem deny6sepjk
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+j) a k)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrk : S.Single (r+k) j)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n4a,n4j,w4,p4a⟩ := S.extractaj_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e4 := doti w4
  obtain ⟨n6a,w6,p6a⟩ := (S.longSplit th g.ha g.hk dak tj sep).1
  have e6 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n6a) (X:=0) (I:=0) (K:=0) (p:=f) (by simpa [word5] using w6)
  obtain ⟨n7k,w7,p7k⟩ := (S.longSplit th g.ha g.hk dak tj sep).2
  have e7 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=0) (K:=n7k) (p:=f) (by simpa [word5] using w7)
  obtain ⟨n10x,n10i,n10j,n10k,w10⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e10 := dota w10
  obtain ⟨n14j,w14,p14j,_⟩ := S.longPower th hr g.hk g.hj wrk
  have e14 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=0) (J:=n14j) (p:=r) (by simpa [word5] using w14)
  exact S.cuts6sepjk g u.mid pair hf hr hs
    p4a p6a p7k p14j
    e4 e6 e7 e10 e14
    (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.forbid wrk g.ha daj)

theorem deny6sepka
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+k) a i)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wra : S.Single (r+a) k)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n5a,n5j,w5,p5j⟩ := S.extractaj_j g ((ti j g.hj).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e5 := doti w5
  obtain ⟨n6a,n6k,w6,p6a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n8a,w8,p8a⟩ := (S.longSplit th g.ha g.hi dai tk sep).1
  have e8 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n8a) (X:=0) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w8)
  obtain ⟨n9i,w9,p9i⟩ := (S.longSplit th g.ha g.hi dai tk sep).2
  have e9 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n9i) (J:=0) (p:=f) (by simpa [word5] using w9)
  obtain ⟨n10k,w10,p10k,_⟩ := S.longPower th hr g.ha g.hk wra
  have e10 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=0) (K:=n10k) (p:=r) (by simpa [word5] using w10)
  obtain ⟨n11a,n11i,n11j,n11k,w11⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e11 := dotx w11
  exact S.cuts6sepka g u.mid pair hf hr hs
    p0x p5j p6a p8a p9i p10k
    e0 e5 e6 e8 e9 e10 e11
    (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.notThere tk g.hx (by simp [(Ne.symm dax),dxi])) (S.forbid wra g.hx dxk)

theorem deny6sepkx
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+k) a i)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrx : S.Single (r+x) k)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n2i,n2j,n2k,w2,p2j⟩ := S.extractijk_j g ((tx j g.hj).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj,dak])) (S.noLoop hf x)
  have e2 := dotx w2
  obtain ⟨n5a,n5j,w5,p5j⟩ := S.extractaj_j g ((ti j g.hj).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e5 := doti w5
  obtain ⟨n6a,n6k,w6,p6a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n8a,w8,p8a⟩ := (S.longSplit th g.ha g.hi dai tk sep).1
  have e8 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n8a) (X:=0) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w8)
  obtain ⟨n10x,n10i,n10j,n10k,w10⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e10 := dota w10
  obtain ⟨n11k,w11,p11k,_⟩ := S.longPower th hr g.hx g.hk wrx
  have e11 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=0) (J:=0) (K:=n11k) (p:=r) (by simpa [word5] using w11)
  exact S.cuts6sepkx g u.mid pair hf hr hs
    p2j p5j p6a p8a p11k
    e2 e5 e6 e8 e10 e11
    (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.forbid wrx g.ha dak)

theorem deny6sepki
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+k) a i)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wri : S.Single (r+i) k)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n5a,n5j,w5,p5j⟩ := S.extractaj_j g ((ti j g.hj).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.noLoop hf i) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))
  have e5 := doti w5
  obtain ⟨n6a,n6k,w6,p6a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n8a,w8,p8a⟩ := (S.longSplit th g.ha g.hi dai tk sep).1
  have e8 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n8a) (X:=0) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w8)
  obtain ⟨n10x,n10i,n10j,n10k,w10⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e10 := dota w10
  obtain ⟨n12k,w12,p12k,_⟩ := S.longPower th hr g.hi g.hk wri
  have e12 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=0) (K:=n12k) (p:=r) (by simpa [word5] using w12)
  exact S.cuts6sepki g u.mid pair hf hr hs
    p5j p6a p8a p12k
    e5 e6 e8 e10 e12
    (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.forbid wri g.ha dak)

theorem deny6sepkj
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    (sep : ¬S.Together (f+k) a i)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrj : S.Single (r+j) k)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n2i,n2j,n2k,w2,p2j⟩ := S.extractijk_j g ((tx j g.hj).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj,dak])) (S.noLoop hf x)
  have e2 := dotx w2
  obtain ⟨n6a,n6k,w6,p6a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n8a,w8,p8a⟩ := (S.longSplit th g.ha g.hi dai tk sep).1
  have e8 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n8a) (X:=0) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w8)
  obtain ⟨n10x,n10i,n10j,n10k,w10⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e10 := dota w10
  obtain ⟨n13k,w13,p13k,_⟩ := S.longPower th hr g.hj g.hk wrj
  have e13 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=0) (K:=n13k) (p:=r) (by simpa [word5] using w13)
  exact S.cuts6sepkj g u.mid pair hf hr hs
    p0x p2j p6a p8a p13k
    e0 e2 e6 e8 e10 e13

theorem mix2x
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,i])
    : S.Together (f+x) i j := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  have table2 := table
  obtain ⟨tx,ti,tj,tk⟩ := table2
  obtain ⟨_,_,r,h1,h2⟩ := S.splitPair u g.hi g.hj dij tx sep
  exact S.deny2sepx u th g table sep h1.1.1 (S.reflect u.asy h1.1).1 (by omega) h1.2.2 h2.2.2

theorem mix2i
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,i])
    : S.Together (f+i) a j := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  have table2 := table
  obtain ⟨tx,ti,tj,tk⟩ := table2
  obtain ⟨_,_,r,h1,h2⟩ := S.splitPair u g.ha g.hj daj ti sep
  exact S.deny2sepi u th g table sep h1.1.1 (S.reflect u.asy h1.1).1 (by omega) h1.2.2 h2.2.2

theorem mix2j
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,i])
    : S.Together (f+j) a k := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  have table2 := table
  obtain ⟨tx,ti,tj,tk⟩ := table2
  obtain ⟨_,_,r,h1,h2⟩ := S.splitPair u g.ha g.hk dak tj sep
  exact S.deny2sepj u th g table sep h1.1.1 (S.reflect u.asy h1.1).1 (by omega) h1.2.2 h2.2.2

theorem mix2k
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,i])
    : S.Together (f+k) a i := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  have table2 := table
  obtain ⟨tx,ti,tj,tk⟩ := table2
  obtain ⟨_,_,r,h1,h2⟩ := S.splitPair u g.ha g.hi dai tk sep
  exact S.deny2sepk u th g table sep h1.1.1 (S.reflect u.asy h1.1).1 (by omega) h1.2.2 h2.2.2

theorem mix3x
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    : S.Together (f+x) i j := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  have table2 := table
  obtain ⟨tx,ti,tj,tk⟩ := table2
  obtain ⟨_,_,r,h1,h2⟩ := S.splitPair u g.hi g.hj dij tx sep
  exact S.deny3sepx u th g table sep h1.1.1 (S.reflect u.asy h1.1).1 (by omega) h1.2.2 h2.2.2

theorem mix3i
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    : S.Together (f+i) a j := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  have table2 := table
  obtain ⟨tx,ti,tj,tk⟩ := table2
  obtain ⟨_,_,r,h1,h2⟩ := S.splitPair u g.ha g.hj daj ti sep
  exact S.deny3sepi u th g table sep h1.1.1 (S.reflect u.asy h1.1).1 (by omega) h1.2.2 h2.2.2

theorem mix3j
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    : S.Together (f+j) a k := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  have table2 := table
  obtain ⟨tx,ti,tj,tk⟩ := table2
  obtain ⟨_,_,r,h1,h2⟩ := S.splitPair u g.ha g.hk dak tj sep
  exact S.deny3sepj u th g table sep h1.1.1 (S.reflect u.asy h1.1).1 (by omega) h1.2.2 h2.2.2

theorem mix5x
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j,k] [a,k] [a,x])
    : S.Together (f+x) i j := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  have table2 := table
  obtain ⟨tx,ti,tj,tk⟩ := table2
  obtain ⟨_,_,r,h1,h2⟩ := S.splitPair u g.hi g.hj dij tx sep
  exact S.deny5sepx u th g table sep h1.1.1 (S.reflect u.asy h1.1).1 (by omega) h1.2.2 h2.2.2

theorem mix5j
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j,k] [a,k] [a,x])
    : S.Together (f+j) a k := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  have table2 := table
  obtain ⟨tx,ti,tj,tk⟩ := table2
  obtain ⟨_,_,r,h1,h2⟩ := S.splitPair u g.ha g.hk dak tj sep
  exact S.deny5sepj u th g table sep h1.1.1 (S.reflect u.asy h1.1).1 (by omega) h1.2.2 h2.2.2

theorem mix6i
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    : S.Together (f+i) a j := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨r,s,b,hr,hs,pair,_,hb,ne,w⟩ := S.outerPair u g.hi (Ne.symm dxi)
  rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
  · exact ne rfl
  · exact S.deny6sepia u th g table sep hr.1 hs.1 pair w
  · exact S.deny6sepix u th g table sep hr.1 hs.1 pair w
  · exact S.deny6sepij u th g table sep hr.1 hs.1 pair w
  · exact S.deny6sepik u th g table sep hr.1 hs.1 pair w

theorem mix6j
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    : S.Together (f+j) a k := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨r,s,b,hr,hs,pair,_,hb,ne,w⟩ := S.outerPair u g.hj (Ne.symm dxj)
  rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
  · exact S.deny6sepji u th g table sep hr.1 hs.1 pair w
  · exact S.deny6sepja u th g table sep hr.1 hs.1 pair w
  · exact S.deny6sepjx u th g table sep hr.1 hs.1 pair w
  · exact ne rfl
  · exact S.deny6sepjk u th g table sep hr.1 hs.1 pair w

theorem mix6k
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i])
    : S.Together (f+k) a i := by
  apply Classical.byContradiction
  intro sep
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨r,s,b,hr,hs,pair,_,hb,ne,w⟩ := S.outerPair u g.hk (Ne.symm dxk)
  rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
  · exact S.deny6sepki u th g table sep hr.1 hs.1 pair w
  · exact S.deny6sepka u th g table sep hr.1 hs.1 pair w
  · exact S.deny6sepkx u th g table sep hr.1 hs.1 pair w
  · exact S.deny6sepkj u th g table sep hr.1 hs.1 pair w
  · exact ne rfl

end P20.NS
