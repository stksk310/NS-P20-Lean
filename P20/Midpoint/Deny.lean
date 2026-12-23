module

public import P20.Midpoint.Cuts
public import P20.Midpoint.Extract

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (S : NS)
variable {a x i j k f r s : Int}
-- Each branch is stated with the common table hypotheses.
set_option linter.unusedVariables false

theorem deny3Cx
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrx : S.Single (r+x) k)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4x,n4i,w4,p4x,p4i⟩ := (S.fork u g tk notAX).2
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=n4x) (I:=n4i) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5a,n5i,w5,p5a⟩ := (S.fork u g tk notAX).1
  have e5 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n5a) (X:=0) (I:=n5i) (J:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6x,n6i,n6j,n6k,w6⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e6 := dota w6
  obtain ⟨n7k,w7,p7k,_⟩ := S.longPower th hr g.hx g.hk wrx
  have e7 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=0) (J:=0) (K:=n7k) (p:=r) (by simpa [word5] using w7)
  exact S.cuts3Cx g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4x p4i p5a p7k
    e0 e1 e2 e3 e4 e5 e6 e7
    (S.forbid wrx g.ha dak)

theorem deny3Ci
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wri : S.Single (r+i) k)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4x,n4i,w4,p4x,p4i⟩ := (S.fork u g tk notAX).2
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=n4x) (I:=n4i) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5a,n5i,w5,p5a⟩ := (S.fork u g tk notAX).1
  have e5 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n5a) (X:=0) (I:=n5i) (J:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6x,n6i,n6j,n6k,w6⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e6 := dota w6
  obtain ⟨n8k,w8,p8k,_⟩ := S.longPower th hr g.hi g.hk wri
  have e8 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=0) (K:=n8k) (p:=r) (by simpa [word5] using w8)
  exact S.cuts3Ci g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4x p4i p5a p8k
    e0 e1 e2 e3 e4 e5 e6 e8
    (S.forbid wri g.ha dak)

theorem deny3Cj
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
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
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4x,n4i,w4,p4x,p4i⟩ := (S.fork u g tk notAX).2
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=n4x) (I:=n4i) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5a,n5i,w5,p5a⟩ := (S.fork u g tk notAX).1
  have e5 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n5a) (X:=0) (I:=n5i) (J:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6x,n6i,n6j,n6k,w6⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e6 := dota w6
  obtain ⟨n9k,w9,p9k,_⟩ := S.longPower th hr g.hj g.hk wrj
  have e9 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=0) (K:=n9k) (p:=r) (by simpa [word5] using w9)
  exact S.cuts3Cj g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4x p4i p5a p9k
    e0 e1 e2 e3 e4 e5 e6 e9

theorem deny3C2kx
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wra : S.Single (r+a) k)
    (seen : S.Uses (s+k) x)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4x,n4i,w4,p4x,p4i⟩ := (S.fork u g tk notAX).2
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=n4x) (I:=n4i) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5a,n5i,w5,p5a⟩ := (S.fork u g tk notAX).1
  have e5 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n5a) (X:=0) (I:=n5i) (J:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6k,w6,p6k,_⟩ := S.longPower th hr g.ha g.hk wra
  have e6 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=0) (K:=n6k) (p:=r) (by simpa [word5] using w6)
  obtain ⟨n7a,n7i,n7j,n7k,w7⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e7 := dotx w7
  obtain ⟨n8a,n8x,n8j,n8k,w8⟩ := S.extractaxjk_ g (hr.2 i g.hi.1 g.hi.2.1) (S.noLoop hr i)
  have e8 := doti w8
  obtain ⟨n11x,n11i,n11j,n11k,w11⟩ := S.extractxijk_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a)
  have e11 := dota w11
  obtain ⟨n12a,n12i,n12j,n12k,w12⟩ := S.extractaijk_ g (hs.2 x g.hx.1 g.hx.2.1) (S.noLoop hs x)
  have e12 := dotx w12
  obtain ⟨n15x,n15i,n15j,w15,p15x⟩ := S.extractxij_x g seen (S.opposite pair (S.atSingle hr g.ha wra)) (S.noLoop hs k)
  have e15 := dotk w15
  exact S.cuts3C2kx g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4x p4i p5a p6k p15x
    e0 e1 e2 e3 e4 e5 e6 e7 e8 e11 e12 e15
    (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj])) (S.forbid wra g.hx dxk)

theorem deny3C2kj
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wra : S.Single (r+a) k)
    (seen : S.Uses (s+k) j)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4x,n4i,w4,p4x,p4i⟩ := (S.fork u g tk notAX).2
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=n4x) (I:=n4i) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5a,n5i,w5,p5a⟩ := (S.fork u g tk notAX).1
  have e5 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n5a) (X:=0) (I:=n5i) (J:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6k,w6,p6k,_⟩ := S.longPower th hr g.ha g.hk wra
  have e6 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=0) (K:=n6k) (p:=r) (by simpa [word5] using w6)
  obtain ⟨n7a,n7i,n7j,n7k,w7⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e7 := dotx w7
  obtain ⟨n9a,n9x,n9i,n9k,w9⟩ := S.extractaxik_ g (hr.2 j g.hj.1 g.hj.2.1) (S.noLoop hr j)
  have e9 := dotj w9
  obtain ⟨n10a,n10x,n10i,n10j,w10⟩ := S.extractaxij_ g (hr.2 k g.hk.1 g.hk.2.1) (S.noLoop hr k)
  have e10 := dotk w10
  obtain ⟨n11x,n11i,n11j,n11k,w11⟩ := S.extractxijk_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a)
  have e11 := dota w11
  obtain ⟨n15x,n15i,n15j,w15,p15j⟩ := S.extractxij_j g seen (S.opposite pair (S.atSingle hr g.ha wra)) (S.noLoop hs k)
  have e15 := dotk w15
  exact S.cuts3C2kj g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4x p4i p5a p6k p15j
    e0 e1 e2 e3 e4 e5 e6 e7 e9 e10 e11 e15
    (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj),(Ne.symm dij)])) (S.forbid wra g.hx dxk)

theorem deny3C1ia
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wra : S.Single (r+a) k) (wsk : S.Single (s+k) i)
    (seen : S.Uses (r+i) a)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4x,n4i,w4,p4x,p4i⟩ := (S.fork u g tk notAX).2
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=n4x) (I:=n4i) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n8a,n8x,n8j,w8,p8a⟩ := S.extractaxj_a g seen (S.noLoop hr i) (S.opposite swap (S.atSingle hs g.hk wsk))
  have e8 := doti w8
  obtain ⟨n12a,n12i,n12j,n12k,w12⟩ := S.extractaijk_ g (hs.2 x g.hx.1 g.hx.2.1) (S.noLoop hs x)
  have e12 := dotx w12
  obtain ⟨n15i,w15,p15i,_⟩ := S.longPower th hs g.hk g.hi wsk
  have e15 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n15i) (J:=0) (p:=s) (by simpa [word5] using w15)
  exact S.cuts3C1ia g u.mid pair hf hr hs
    p0x p1i p1j p3a p3k p4x p4i p8a p15i
    e0 e1 e3 e4 e8 e12 e15

theorem deny3C1ix
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wra : S.Single (r+a) k) (wsk : S.Single (s+k) i)
    (seen : S.Uses (r+i) x)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4x,n4i,w4,p4x,p4i⟩ := (S.fork u g tk notAX).2
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=n4x) (I:=n4i) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n6k,w6,p6k,_⟩ := S.longPower th hr g.ha g.hk wra
  have e6 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=0) (K:=n6k) (p:=r) (by simpa [word5] using w6)
  obtain ⟨n8a,n8x,n8j,w8,p8x⟩ := S.extractaxj_x g seen (S.noLoop hr i) (S.opposite swap (S.atSingle hs g.hk wsk))
  have e8 := doti w8
  obtain ⟨n11x,n11i,n11j,n11k,w11⟩ := S.extractxijk_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a)
  have e11 := dota w11
  obtain ⟨n15i,w15,p15i,_⟩ := S.longPower th hs g.hk g.hi wsk
  have e15 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n15i) (J:=0) (p:=s) (by simpa [word5] using w15)
  exact S.cuts3C1ix g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4x p4i p6k p8x p15i
    e0 e1 e2 e3 e4 e6 e8 e11 e15
    (S.forbid u.fa g.hj (Ne.symm dxj)) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)])) (S.opposite swap (S.atSingle hs g.hk wsk))

theorem deny3C2ix
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wra : S.Single (r+a) k) (wsk : S.Single (s+k) i) (wri : S.Single (r+i) j)
    (seen : S.Uses (s+i) x)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4x,n4i,w4,p4x,p4i⟩ := (S.fork u g tk notAX).2
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=n4x) (I:=n4i) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n6k,w6,p6k,_⟩ := S.longPower th hr g.ha g.hk wra
  have e6 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=0) (K:=n6k) (p:=r) (by simpa [word5] using w6)
  obtain ⟨n7a,n7i,n7j,n7k,w7⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e7 := dotx w7
  obtain ⟨n11x,n11i,n11j,n11k,w11⟩ := S.extractxijk_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a)
  have e11 := dota w11
  obtain ⟨n13a,n13x,n13j,n13k,w13,p13x⟩ := S.extractaxjk_x g seen (S.noLoop hs i)
  have e13 := doti w13
  obtain ⟨n15i,w15,p15i,_⟩ := S.longPower th hs g.hk g.hi wsk
  have e15 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n15i) (J:=0) (p:=s) (by simpa [word5] using w15)
  exact S.cuts3C2ix g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4x p4i p6k p13x p15i
    e0 e1 e2 e3 e4 e6 e7 e11 e13 e15
    (S.forbid u.fa g.hj (Ne.symm dxj)) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)])) (S.forbid wra g.hx dxk) (S.opposite swap (S.atSingle hs g.hk wsk))

theorem deny3C2ij
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wra : S.Single (r+a) k) (wsk : S.Single (s+k) i) (wri : S.Single (r+i) j)
    (seen : S.Uses (s+i) j)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4x,n4i,w4,p4x,p4i⟩ := (S.fork u g tk notAX).2
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=n4x) (I:=n4i) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5a,n5i,w5,p5a⟩ := (S.fork u g tk notAX).1
  have e5 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n5a) (X:=0) (I:=n5i) (J:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6k,w6,p6k,_⟩ := S.longPower th hr g.ha g.hk wra
  have e6 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=0) (K:=n6k) (p:=r) (by simpa [word5] using w6)
  obtain ⟨n8j,w8,p8j,_⟩ := S.longPower th hr g.hi g.hj wri
  have e8 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n8j) (K:=0) (p:=r) (by simpa [word5] using w8)
  obtain ⟨n9a,n9x,n9i,n9k,w9⟩ := S.extractaxik_ g (hr.2 j g.hj.1 g.hj.2.1) (S.noLoop hr j)
  have e9 := dotj w9
  obtain ⟨n11x,n11i,n11j,n11k,w11⟩ := S.extractxijk_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a)
  have e11 := dota w11
  obtain ⟨n13a,n13x,n13j,n13k,w13,p13j⟩ := S.extractaxjk_j g seen (S.noLoop hs i)
  have e13 := doti w13
  obtain ⟨n15i,w15,p15i,_⟩ := S.longPower th hs g.hk g.hi wsk
  have e15 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n15i) (J:=0) (p:=s) (by simpa [word5] using w15)
  exact S.cuts3C2ij g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4x p4i p5a p6k p8j p13j p15i
    e0 e1 e2 e3 e4 e5 e6 e8 e9 e11 e13 e15
    (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)])) (S.forbid wri g.ha daj) (S.opposite swap (S.atSingle hs g.hk wsk))

theorem deny3C2ik
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wra : S.Single (r+a) k) (wsk : S.Single (s+k) i) (wri : S.Single (r+i) j)
    (seen : S.Uses (s+i) k)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4x,n4i,w4,p4x,p4i⟩ := (S.fork u g tk notAX).2
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=n4x) (I:=n4i) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5a,n5i,w5,p5a⟩ := (S.fork u g tk notAX).1
  have e5 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n5a) (X:=0) (I:=n5i) (J:=0) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6k,w6,p6k,_⟩ := S.longPower th hr g.ha g.hk wra
  have e6 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=0) (J:=0) (K:=n6k) (p:=r) (by simpa [word5] using w6)
  obtain ⟨n7a,n7i,n7j,n7k,w7⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e7 := dotx w7
  obtain ⟨n8j,w8,p8j,_⟩ := S.longPower th hr g.hi g.hj wri
  have e8 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (J:=n8j) (K:=0) (p:=r) (by simpa [word5] using w8)
  obtain ⟨n9a,n9x,n9i,n9k,w9⟩ := S.extractaxik_ g (hr.2 j g.hj.1 g.hj.2.1) (S.noLoop hr j)
  have e9 := dotj w9
  obtain ⟨n11x,n11i,n11j,n11k,w11⟩ := S.extractxijk_ g (hs.2 a g.ha.1 g.ha.2.1) (S.noLoop hs a)
  have e11 := dota w11
  obtain ⟨n13a,n13x,n13j,n13k,w13,p13k⟩ := S.extractaxjk_k g seen (S.noLoop hs i)
  have e13 := doti w13
  obtain ⟨n15i,w15,p15i,_⟩ := S.longPower th hs g.hk g.hi wsk
  have e15 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n15i) (J:=0) (p:=s) (by simpa [word5] using w15)
  exact S.cuts3C2ik g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4x p4i p5a p6k p8j p13k p15i
    e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e13 e15
    (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)])) (S.forbid wra g.hi dik) (S.forbid wri g.ha daj) (S.opposite swap (S.atSingle hs g.hk wsk))

theorem deny3Bia
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (ax : ∃ A X, f+k=mult a A+mult x X ∧ 0<A ∧ 0<X)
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
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4a,n4x,w4,p4a,p4x⟩ := ax
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n4a) (X:=n4x) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5i,w5,p5i,_⟩ := S.longPower th hr g.ha g.hi wra
  have e5 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=n5i) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w5)
  obtain ⟨n6a,n6i,n6j,n6k,w6⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e6 := dotx w6
  exact S.cuts3Bia g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4a p4x p5i
    e0 e1 e2 e3 e4 e5 e6
    (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))

theorem deny3Bix
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (ax : ∃ A X, f+k=mult a A+mult x X ∧ 0<A ∧ 0<X)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrx : S.Single (r+x) i)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4a,n4x,w4,p4a,p4x⟩ := ax
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n4a) (X:=n4x) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5x,n5i,n5j,n5k,w5⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e5 := dota w5
  obtain ⟨n6i,w6,p6i,_⟩ := S.longPower th hr g.hx g.hi wrx
  have e6 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n6i) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w6)
  exact S.cuts3Bix g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4a p4x p6i
    e0 e1 e2 e3 e4 e5 e6
    (S.forbid u.fa g.hj (Ne.symm dxj)) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)]))

theorem deny3Bij
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (ax : ∃ A X, f+k=mult a A+mult x X ∧ 0<A ∧ 0<X)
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
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4a,n4x,w4,p4a,p4x⟩ := ax
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n4a) (X:=n4x) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5x,n5i,n5j,n5k,w5⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e5 := dota w5
  obtain ⟨n6a,n6i,n6j,n6k,w6⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e6 := dotx w6
  obtain ⟨n8i,w8,p8i,_⟩ := S.longPower th hr g.hj g.hi wrj
  have e8 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n8i) (K:=0) (p:=r) (by simpa [word5] using w8)
  obtain ⟨n9a,n9x,n9i,n9j,w9⟩ := S.extractaxij_ g (hr.2 k g.hk.1 g.hk.2.1) (S.noLoop hr k)
  have e9 := dotk w9
  exact S.cuts3Bij g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4a p4x p8i
    e0 e1 e2 e3 e4 e5 e6 e8 e9
    (S.forbid u.fa g.hi (Ne.symm dxi)) (S.forbid u.fa g.hj (Ne.symm dxj)) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj),(Ne.symm dij)])) (S.forbid wrj g.ha dai)

theorem deny3Bik
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (ax : ∃ A X, f+k=mult a A+mult x X ∧ 0<A ∧ 0<X)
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
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n2a,n2j,w2,p2a,p2j⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  have e2 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n2a) (X:=0) (J:=n2j) (K:=0) (p:=f) (by simpa [word5] using w2)
  obtain ⟨n3a,n3k,w3,p3a,p3k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e3 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n3a) (X:=0) (I:=0) (K:=n3k) (p:=f) (by simpa [word5] using w3)
  obtain ⟨n4a,n4x,w4,p4a,p4x⟩ := ax
  have e4 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n4a) (X:=n4x) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w4)
  obtain ⟨n5x,n5i,n5j,n5k,w5⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e5 := dota w5
  obtain ⟨n9i,w9,p9i,_⟩ := S.longPower th hr g.hk g.hi wrk
  have e9 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n9i) (J:=0) (p:=r) (by simpa [word5] using w9)
  exact S.cuts3Bik g u.mid pair hf hr hs
    p0x p1i p1j p2a p2j p3a p3k p4a p4x p9i
    e0 e1 e2 e3 e4 e5 e9
    (S.forbid wrk g.ha dai)

theorem deny1ax
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x])
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrx : S.Single (r+x) a)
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
  obtain ⟨n5a,n5k,w5,p5a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e5 := dotj w5
  obtain ⟨n6a,n6k,w6,p6k⟩ := S.extractak_k g ((tj k g.hk).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n7a,n7x,w7,p7a⟩ := S.extractax_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e7 := dotk w7
  obtain ⟨n8a,n8x,w8,p8x⟩ := S.extractax_x g ((tk x g.hx).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n9x,n9i,n9j,n9k,w9⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e9 := dota w9
  obtain ⟨n10a,w10,p10a,_⟩ := S.longPower th hr g.hx g.ha wrx
  have e10 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n10a) (I:=0) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w10)
  obtain ⟨n12a,n12x,n12i,n12k,w12⟩ := S.extractaxik_ g (hr.2 j g.hj.1 g.hj.2.1) (S.noLoop hr j)
  have e12 := dotj w12
  exact S.cuts1ax g u.mid pair hf hr hs
    p0x p1i p2j p3a p5a p6k p7a p8x p10a
    e0 e1 e2 e3 e5 e6 e7 e8 e9 e10 e12
    (S.forbid u.fa g.hk (Ne.symm dxk)) (S.notThere ti g.hk (by simp [(Ne.symm dak),(Ne.symm djk)])) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tx g.ha (by simp [dai,daj])) (S.forbid wrx g.hi (Ne.symm dai)) (S.forbid wrx g.hk (Ne.symm dak))

theorem deny1ai
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x])
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wri : S.Single (r+i) a)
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
  obtain ⟨n7a,n7x,w7,p7a⟩ := S.extractax_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e7 := dotk w7
  obtain ⟨n8a,n8x,w8,p8x⟩ := S.extractax_x g ((tk x g.hx).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n10a,n10i,n10j,n10k,w10⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e10 := dotx w10
  obtain ⟨n11a,w11,p11a,_⟩ := S.longPower th hr g.hi g.ha wri
  have e11 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n11a) (X:=0) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w11)
  exact S.cuts1ai g u.mid pair hf hr hs
    p0x p1i p7a p8x p11a
    e0 e1 e7 e8 e10 e11
    (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.forbid wri g.hk (Ne.symm dak))

theorem deny1aj
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x])
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrj : S.Single (r+j) a)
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
  obtain ⟨n6a,n6k,w6,p6k⟩ := S.extractak_k g ((tj k g.hk).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e6 := dotj w6
  obtain ⟨n7a,n7x,w7,p7a⟩ := S.extractax_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e7 := dotk w7
  obtain ⟨n8a,n8x,w8,p8x⟩ := S.extractax_x g ((tk x g.hx).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n10a,n10i,n10j,n10k,w10⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e10 := dotx w10
  obtain ⟨n12a,w12,p12a,_⟩ := S.longPower th hr g.hj g.ha wrj
  have e12 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n12a) (X:=0) (I:=0) (K:=0) (p:=r) (by simpa [word5] using w12)
  exact S.cuts1aj g u.mid pair hf hr hs
    p0x p1i p6k p7a p8x p12a
    e0 e1 e6 e7 e8 e10 e12
    (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.forbid wrj g.hk (Ne.symm dak))

theorem deny1ak
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x])
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrk : S.Single (r+k) a)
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
  obtain ⟨n7a,n7x,w7,p7a⟩ := S.extractax_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e7 := dotk w7
  obtain ⟨n8a,n8x,w8,p8x⟩ := S.extractax_x g ((tk x g.hx).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n10a,n10i,n10j,n10k,w10⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e10 := dotx w10
  obtain ⟨n13a,w13,p13a,_⟩ := S.longPower th hr g.hk g.ha wrk
  have e13 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n13a) (X:=0) (I:=0) (J:=0) (p:=r) (by simpa [word5] using w13)
  exact S.cuts1ak g u.mid pair hf hr hs
    p0x p1i p7a p8x p13a
    e0 e1 e7 e8 e10 e13
    (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)]))

theorem deny4ia
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,k] [a,k] [a,x])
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
  obtain ⟨n1i,n1j,w1,p1i⟩ := S.extractij_i g ((tx i g.hi).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e1 := dotx w1
  obtain ⟨n2i,n2j,w2,p2j⟩ := S.extractij_j g ((tx j g.hj).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e2 := dotx w2
  obtain ⟨n3a,n3k,w3,p3a⟩ := S.extractak_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxk])) (S.noLoop hf i) (S.notThere ti g.hj (by simp [(Ne.symm daj),djk]))
  have e3 := doti w3
  obtain ⟨n5a,n5k,w5,p5a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e5 := dotj w5
  obtain ⟨n7a,n7x,w7,p7a⟩ := S.extractax_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e7 := dotk w7
  obtain ⟨n8a,n8x,w8,p8x⟩ := S.extractax_x g ((tk x g.hx).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n9i,w9,p9i,_⟩ := S.longPower th hr g.ha g.hi wra
  have e9 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=0) (I:=n9i) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w9)
  obtain ⟨n10a,n10i,n10j,n10k,w10⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e10 := dotx w10
  have l7x := S.proper g.hk g.ha (Ne.symm dak) g.hx.1 w0 (S.rowMinus g w7).2.1
  have l8x := S.proper g.hk g.ha (Ne.symm dak) g.hx.1 w0 (S.rowMinus g w8).2.1
  have l10i := S.proper g.hx g.ha (Ne.symm dax) g.hi.1 w9 (S.rowMinus g w10).2.2.1
  exact S.cuts4ia g u.mid pair hf hr hs
    p0x p1i p2j p3a p5a p7a p8x p9i l7x l8x l10i
    e0 e1 e2 e3 e5 e7 e8 e9 e10
    (S.forbid wra g.hj (Ne.symm dij))

theorem deny4ix
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,k] [a,k] [a,x])
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrx : S.Single (r+x) i)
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
  obtain ⟨n3a,n3k,w3,p3a⟩ := S.extractak_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxk])) (S.noLoop hf i) (S.notThere ti g.hj (by simp [(Ne.symm daj),djk]))
  have e3 := doti w3
  obtain ⟨n5a,n5k,w5,p5a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e5 := dotj w5
  obtain ⟨n7a,n7x,w7,p7a⟩ := S.extractax_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e7 := dotk w7
  obtain ⟨n8a,n8x,w8,p8x⟩ := S.extractax_x g ((tk x g.hx).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n9x,n9i,n9j,n9k,w9⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e9 := dota w9
  obtain ⟨n10i,w10,p10i,_⟩ := S.longPower th hr g.hx g.hi wrx
  have e10 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n10i) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w10)
  have l7x := S.proper g.hk g.ha (Ne.symm dak) g.hx.1 w0 (S.rowMinus g w7).2.1
  have l8x := S.proper g.hk g.ha (Ne.symm dak) g.hx.1 w0 (S.rowMinus g w8).2.1
  have l9i := S.proper g.ha g.hx dax g.hi.1 w10 (S.rowMinus g w9).2.2.1
  exact S.cuts4ix g u.mid pair hf hr hs
    p0x p1i p2j p3a p5a p7a p8x p10i l7x l8x l9i
    e0 e1 e2 e3 e5 e7 e8 e9 e10
    (S.forbid u.fa g.hi (Ne.symm dxi)) (S.forbid wrx g.hj (Ne.symm dij))

theorem deny4ij
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,k] [a,k] [a,x])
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
  obtain ⟨n1i,n1j,w1,p1i⟩ := S.extractij_i g ((tx i g.hi).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e1 := dotx w1
  obtain ⟨n2i,n2j,w2,p2j⟩ := S.extractij_j g ((tx j g.hj).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e2 := dotx w2
  obtain ⟨n3a,n3k,w3,p3a⟩ := S.extractak_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxk])) (S.noLoop hf i) (S.notThere ti g.hj (by simp [(Ne.symm daj),djk]))
  have e3 := doti w3
  obtain ⟨n5a,n5k,w5,p5a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e5 := dotj w5
  obtain ⟨n7a,n7x,w7,p7a⟩ := S.extractax_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e7 := dotk w7
  obtain ⟨n8a,n8x,w8,p8x⟩ := S.extractax_x g ((tk x g.hx).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n12i,w12,p12i,_⟩ := S.longPower th hr g.hj g.hi wrj
  have e12 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n12i) (K:=0) (p:=r) (by simpa [word5] using w12)
  have l7x := S.proper g.hk g.ha (Ne.symm dak) g.hx.1 w0 (S.rowMinus g w7).2.1
  have l8x := S.proper g.hk g.ha (Ne.symm dak) g.hx.1 w0 (S.rowMinus g w8).2.1
  exact S.cuts4ij g u.mid pair hf hr hs
    p0x p1i p2j p3a p5a p7a p8x p12i l7x l8x
    e0 e1 e2 e3 e5 e7 e8 e12

theorem deny4ik
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,k] [a,k] [a,x])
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
  obtain ⟨n1i,n1j,w1,p1i⟩ := S.extractij_i g ((tx i g.hi).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e1 := dotx w1
  obtain ⟨n2i,n2j,w2,p2j⟩ := S.extractij_j g ((tx j g.hj).mpr (by simp)) (S.notThere tx g.ha (by simp [dai,daj])) (S.noLoop hf x) (S.notThere tx g.hk (by simp [(Ne.symm dik),(Ne.symm djk)]))
  have e2 := dotx w2
  obtain ⟨n3a,n3k,w3,p3a⟩ := S.extractak_a g ((ti a g.ha).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxk])) (S.noLoop hf i) (S.notThere ti g.hj (by simp [(Ne.symm daj),djk]))
  have e3 := doti w3
  obtain ⟨n5a,n5k,w5,p5a⟩ := S.extractak_a g ((tj a g.ha).mpr (by simp)) (S.notThere tj g.hx (by simp [(Ne.symm dax),dxk])) (S.notThere tj g.hi (by simp [(Ne.symm dai),dik])) (S.noLoop hf j)
  have e5 := dotj w5
  obtain ⟨n7a,n7x,w7,p7a⟩ := S.extractax_a g ((tk a g.ha).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e7 := dotk w7
  obtain ⟨n8a,n8x,w8,p8x⟩ := S.extractax_x g ((tk x g.hx).mpr (by simp)) (S.notThere tk g.hi (by simp [(Ne.symm dai),(Ne.symm dxi)])) (S.notThere tk g.hj (by simp [(Ne.symm daj),(Ne.symm dxj)])) (S.noLoop hf k)
  have e8 := dotk w8
  obtain ⟨n9x,n9i,n9j,n9k,w9⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e9 := dota w9
  obtain ⟨n13i,w13,p13i,_⟩ := S.longPower th hr g.hk g.hi wrk
  have e13 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (X:=0) (I:=n13i) (J:=0) (p:=r) (by simpa [word5] using w13)
  have l7x := S.proper g.hk g.ha (Ne.symm dak) g.hx.1 w0 (S.rowMinus g w7).2.1
  have l8x := S.proper g.hk g.ha (Ne.symm dak) g.hx.1 w0 (S.rowMinus g w8).2.1
  have l9i := S.proper g.ha g.hk dak g.hi.1 w13 (S.rowMinus g w9).2.2.1
  exact S.cuts4ik g u.mid pair hf hr hs
    p0x p1i p2j p3a p5a p7a p8x p13i l7x l8x l9i
    e0 e1 e2 e3 e5 e7 e8 e9 e13
    (S.forbid u.fa g.hi (Ne.symm dxi)) (S.forbid wrk g.hj (Ne.symm dij))

theorem deny5ax
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j,k] [a,k] [a,x])
    (mixx : S.Together (f+x) i j) (mixj : S.Together (f+j) a k) (mixk : S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrx : S.Single (r+x) a)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n3a,n3j,n3k,w3,p3j⟩ := S.extractajk_j g ((ti j g.hj).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj,dxk])) (S.noLoop hf i)
  have e3 := doti w3
  obtain ⟨n4a,n4j,n4k,w4,p4k⟩ := S.extractajk_k g ((ti k g.hk).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj,dxk])) (S.noLoop hf i)
  have e4 := doti w4
  obtain ⟨n5a,n5k,w5,p5a,p5k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e5 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n5a) (X:=0) (I:=0) (K:=n5k) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6a,n6x,w6,p6a,p6x⟩ := (S.mixedWord g.ha g.hx tk).mp mixk
  have e6 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n6a) (X:=n6x) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w6)
  obtain ⟨n7x,n7i,n7j,n7k,w7⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e7 := dota w7
  obtain ⟨n8a,w8,p8a,_⟩ := S.longPower th hr g.hx g.ha wrx
  have e8 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n8a) (I:=0) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w8)
  obtain ⟨n9a,n9x,n9j,n9k,w9⟩ := S.extractaxjk_ g (hr.2 i g.hi.1 g.hi.2.1) (S.noLoop hr i)
  have e9 := doti w9
  obtain ⟨n10a,n10x,n10i,n10k,w10⟩ := S.extractaxik_ g (hr.2 j g.hj.1 g.hj.2.1) (S.noLoop hr j)
  have e10 := dotj w10
  exact S.cuts5ax g u.mid pair hf hr hs
    p0x p1i p1j p3j p4k p5a p5k p6a p6x p8a
    e0 e1 e3 e4 e5 e6 e7 e8 e9 e10
    (S.forbid wrx g.hi (Ne.symm dai)) (S.forbid wrx g.hj (Ne.symm daj)) (S.forbid wrx g.hk (Ne.symm dak))

theorem deny5ai
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j,k] [a,k] [a,x])
    (mixx : S.Together (f+x) i j) (mixj : S.Together (f+j) a k) (mixk : S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wri : S.Single (r+i) a)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n4a,n4j,n4k,w4,p4k⟩ := S.extractajk_k g ((ti k g.hk).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj,dxk])) (S.noLoop hf i)
  have e4 := doti w4
  obtain ⟨n6a,n6x,w6,p6a,p6x⟩ := (S.mixedWord g.ha g.hx tk).mp mixk
  have e6 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n6a) (X:=n6x) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w6)
  obtain ⟨n8a,n8i,n8j,n8k,w8⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e8 := dotx w8
  obtain ⟨n9a,w9,p9a,_⟩ := S.longPower th hr g.hi g.ha wri
  have e9 := doti (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n9a) (X:=0) (J:=0) (K:=0) (p:=r) (by simpa [word5] using w9)
  exact S.cuts5ai g u.mid pair hf hr hs
    p0x p1i p1j p4k p6a p6x p9a
    e0 e1 e4 e6 e8 e9
    (S.forbid wri g.hk (Ne.symm dak))

theorem deny5aj
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j,k] [a,k] [a,x])
    (mixx : S.Together (f+x) i j) (mixj : S.Together (f+j) a k) (mixk : S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrj : S.Single (r+j) a)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n4a,n4j,n4k,w4,p4k⟩ := S.extractajk_k g ((ti k g.hk).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj,dxk])) (S.noLoop hf i)
  have e4 := doti w4
  obtain ⟨n5a,n5k,w5,p5a,p5k⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  have e5 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n5a) (X:=0) (I:=0) (K:=n5k) (p:=f) (by simpa [word5] using w5)
  obtain ⟨n6a,n6x,w6,p6a,p6x⟩ := (S.mixedWord g.ha g.hx tk).mp mixk
  have e6 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n6a) (X:=n6x) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w6)
  obtain ⟨n7x,n7i,n7j,n7k,w7⟩ := S.extractxijk_ g (hr.2 a g.ha.1 g.ha.2.1) (S.noLoop hr a)
  have e7 := dota w7
  obtain ⟨n10a,w10,p10a,_⟩ := S.longPower th hr g.hj g.ha wrj
  have e10 := dotj (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n10a) (X:=0) (I:=0) (K:=0) (p:=r) (by simpa [word5] using w10)
  exact S.cuts5aj g u.mid pair hf hr hs
    p0x p1i p1j p4k p5a p5k p6a p6x p10a
    e0 e1 e4 e5 e6 e7 e10
    (S.forbid wrj g.hk (Ne.symm dak))

theorem deny5ak
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j,k] [a,k] [a,x])
    (mixx : S.Together (f+x) i j) (mixj : S.Together (f+j) a k) (mixk : S.Together (f+k) a x)
    (hr : S.PF r) (hs : S.PF s) (pair : r+s=S.F)
    (wrk : S.Single (r+k) a)
    : False := by
  obtain ⟨tx,ti,tj,tk⟩ := table
  have hf := u.hf.1
  have swap : s+r=S.F := by omega
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨n0x,w0,p0x,_⟩ := S.longPower th hf g.ha g.hx u.fa
  have e0 := dota (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (X:=n0x) (I:=0) (J:=0) (K:=0) (p:=f) (by simpa [word5] using w0)
  obtain ⟨n1i,n1j,w1,p1i,p1j⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  have e1 := dotx (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=0) (I:=n1i) (J:=n1j) (K:=0) (p:=f) (by simpa [word5] using w1)
  obtain ⟨n4a,n4j,n4k,w4,p4k⟩ := S.extractajk_k g ((ti k g.hk).mpr (by simp)) (S.notThere ti g.hx (by simp [(Ne.symm dax),dxj,dxk])) (S.noLoop hf i)
  have e4 := doti w4
  obtain ⟨n6a,n6x,w6,p6a,p6x⟩ := (S.mixedWord g.ha g.hx tk).mp mixk
  have e6 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n6a) (X:=n6x) (I:=0) (J:=0) (p:=f) (by simpa [word5] using w6)
  obtain ⟨n8a,n8i,n8j,n8k,w8⟩ := S.extractaijk_ g (hr.2 x g.hx.1 g.hx.2.1) (S.noLoop hr x)
  have e8 := dotx w8
  obtain ⟨n11a,w11,p11a,_⟩ := S.longPower th hr g.hk g.ha wrk
  have e11 := dotk (a:=a) (x:=x) (i:=i) (j:=j) (k:=k) (A:=n11a) (X:=0) (I:=0) (J:=0) (p:=r) (by simpa [word5] using w11)
  exact S.cuts5ak g u.mid pair hf hr hs
    p0x p1i p1j p4k p6a p6x p11a
    e0 e1 e4 e6 e8 e11

end P20.NS
