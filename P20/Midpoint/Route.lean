module

public import P20.Midpoint.Deny

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (S : NS)
variable {a x i j k f r s : Int}

theorem impossible1
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x])
    : False := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨r,s,b,hr,hs,pair,_,hb,ne,w⟩ := S.outerPair u g.ha dax
  rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
  · exact S.deny1ai u th g table  hr.1 hs.1 pair w
  · exact ne rfl
  · exact S.deny1ax u th g table  hr.1 hs.1 pair w
  · exact S.deny1aj u th g table  hr.1 hs.1 pair w
  · exact S.deny1ak u th g table  hr.1 hs.1 pair w

theorem impossible4
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,k] [a,k] [a,x])
    : False := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨r,s,b,hr,hs,pair,_,hb,ne,w⟩ := S.outerPair u g.hi (Ne.symm dxi)
  rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
  · exact ne rfl
  · exact S.deny4ia u th g table  hr.1 hs.1 pair w
  · exact S.deny4ix u th g table  hr.1 hs.1 pair w
  · exact S.deny4ij u th g table  hr.1 hs.1 pair w
  · exact S.deny4ik u th g table  hr.1 hs.1 pair w

theorem impossible5
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j,k] [a,k] [a,x])
    (mixx : S.Together (f+x) i j) (mixj : S.Together (f+j) a k) (mixk : S.Together (f+k) a x)
    : False := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨r,s,b,hr,hs,pair,_,hb,ne,w⟩ := S.outerPair u g.ha dax
  rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
  · exact S.deny5ai u th g table mixx mixj mixk hr.1 hs.1 pair w
  · exact ne rfl
  · exact S.deny5ax u th g table mixx mixj mixk hr.1 hs.1 pair w
  · exact S.deny5aj u th g table mixx mixj mixk hr.1 hs.1 pair w
  · exact S.deny5ak u th g table mixx mixj mixk hr.1 hs.1 pair w

theorem impossible3B
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (ax : ∃ A X, f+k=mult a A+mult x X ∧ 0<A ∧ 0<X)
    : False := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨r,s,b,hr,hs,pair,_,hb,ne,w⟩ := S.outerPair u g.hi (Ne.symm dxi)
  rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
  · exact ne rfl
  · exact S.deny3Bia u th g table mixx mixi mixj ax hr.1 hs.1 pair w
  · exact S.deny3Bix u th g table mixx mixi mixj ax hr.1 hs.1 pair w
  · exact S.deny3Bij u th g table mixx mixi mixj ax hr.1 hs.1 pair w
  · exact S.deny3Bik u th g table mixx mixi mixj ax hr.1 hs.1 pair w

theorem returns3C
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
    : ∃ r s, S.P r ∧ S.P s ∧ r+s=S.F ∧ r≠f ∧
      S.Single (r+a) k ∧ S.Single (s+k) i ∧ S.Single (r+i) j ∧ S.Single (s+i) a := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  obtain ⟨r,s,b,hr,hs,pair,df,hb,ne,w⟩ := S.outerPair u g.hk (Ne.symm dxk)
  have eq : b=a := by
    rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
    · exact (S.deny3Ci u th g table mixx mixi mixj notAX hr.1 hs.1 pair w).elim
    · rfl
    · exact (S.deny3Cx u th g table mixx mixi mixj notAX hr.1 hs.1 pair w).elim
    · exact (S.deny3Cj u th g table mixx mixi mixj notAX hr.1 hs.1 pair w).elim
    · exact (ne rfl).elim
  subst b
  have swap : s+r=S.F := by omega
  have sk : S.Single (s+k) i := by
    intro z hz seen
    rcases g.gen z hz with rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact (S.opposite pair (S.atSingle hr.1 g.ha w) seen).elim
    · exact (S.deny3C2kx u th g table mixx mixi mixj notAX hr.1 hs.1 pair w seen).elim
    · exact (S.deny3C2kj u th g table mixx mixi mixj notAX hr.1 hs.1 pair w seen).elim
    · exact (S.noLoop hs.1 _ seen).elim
  have ri : S.Single (r+i) j := by
    intro z hz seen
    rcases g.gen z hz with rfl|rfl|rfl|rfl|rfl
    · exact (S.noLoop hr.1 _ seen).elim
    · exact (S.deny3C1ia u th g table mixx mixi mixj notAX hr.1 hs.1 pair w sk seen).elim
    · exact (S.deny3C1ix u th g table mixx mixi mixj notAX hr.1 hs.1 pair w sk seen).elim
    · rfl
    · exact (S.opposite swap (S.atSingle hs.1 g.hk sk) seen).elim
  have si : S.Single (s+i) a := by
    intro z hz seen
    rcases g.gen z hz with rfl|rfl|rfl|rfl|rfl
    · exact (S.noLoop hs.1 _ seen).elim
    · rfl
    · exact (S.deny3C2ix u th g table mixx mixi mixj notAX hr.1 hs.1 pair w sk ri seen).elim
    · exact (S.deny3C2ij u th g table mixx mixi mixj notAX hr.1 hs.1 pair w sk ri seen).elim
    · exact (S.deny3C2ik u th g table mixx mixi mixj notAX hr.1 hs.1 pair w sk ri seen).elim
  exact ⟨r,s,hr,hs,pair,df,w,sk,ri,si⟩

theorem type3C
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (table : S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i])
    (mixx : S.Together (f+x) i j) (mixi : S.Together (f+i) a j) (mixj : S.Together (f+j) a k) (notAX : ¬S.Together (f+k) a x)
    : ∃ r s, S.ExactPF4 r f s := by
  obtain ⟨r,s,hr,hs,pair,df,rk,si,rj,sa⟩ := S.returns3C u th g table mixx mixi mixj notAX
  obtain ⟨tx,ti,tj,tk⟩ := table
  obtain ⟨m,cx,ea⟩ := (S.singleReturn u.hf.1 g.ha g.hx).mp u.fa
  obtain ⟨L,M,ex,pl,pm⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  obtain ⟨B,J,ei,pb,pj⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  obtain ⟨H,Q,ej,_,_⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  obtain ⟨⟨A,N,eka,pa⟩,X,I,ekx,px,_⟩ := S.fork u g tk notAX
  have no := S.opposite u.mid ((tk x g.hx).mpr (by simp))
  exact ⟨r,s,S.center g hr u.hf hs u.mid pair df rk si rj sa cx ea ex ei ej eka ekx no pb pj pl pm pa px⟩

end P20.NS
