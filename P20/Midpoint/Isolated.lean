module

public import P20.Midpoint.Route
public import P20.Midpoint.Last

@[expose] public section

namespace P20.NS
variable (S : NS)
variable {f a x i j k : Int}

theorem onlyCase (u : S.Isolated f a x) (th : S.Thick) :
    ∃ i j k, S.Frame a x i j k ∧ S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i] ∧
      S.Together (f+x) i j ∧ S.Together (f+i) a j ∧ S.Together (f+j) a k ∧
      ¬ S.Together (f+k) a x := by
  obtain ⟨i,j,k,g,t⟩ := S.sixTables u
  rcases t with h|h|h|h|h|h
  · exact (S.impossible1 u th g h).elim
  · exact (S.impossible2 u th g h).elim
  · have x1 := S.mix3x u th g h
    have i1 := S.mix3i u th g h
    have j1 := S.mix3j u th g h
    refine ⟨i,j,k,g,h,x1,i1,j1,?_⟩
    intro ax
    by_cases tri : S.mem (f+k-a-x-i)
    · have sub : S.mem (f+k-(f+k-a-x-i)) :=
        S.via (S.add (S.add g.ha.1 g.hx.1) g.hi.1) (by omega)
      have nx := S.noLoop u.hf.1 k
      have nj := S.notThere h.2.2.2 g.hj (by simp [Ne.symm (Frame.daj S g),
        Ne.symm (Frame.dxj S g),Ne.symm (Frame.dij S g)])
      obtain ⟨U,V,W,eq⟩ := S.extractaxi_ g tri
        (fun t => nj (S.usesMore t sub)) (fun t => nx (S.usesMore t sub))
      have ek : f+k=mult a (U+1)+mult x (V+1)+mult i (W+1) := by
        retain eq; simp only [word5,zeroMult,nextMult] at eq ⊢; omega
      obtain ⟨m,ea,pm,_⟩ := S.longPower th u.hf.1 g.ha g.hx u.fa
      obtain ⟨I,J,ex,pi,pj⟩ := (S.mixedWord g.hi g.hj h.1).mp x1
      obtain ⟨A,H,ei,pa,ph⟩ := (S.mixedWord g.ha g.hj h.2.1).mp i1
      obtain ⟨B,D,ej,pb,pd⟩ := (S.mixedWord g.ha g.hk h.2.2.1).mp j1
      exact S.noTriple u th g h ea pm ex pi pj ei pa ph ej pb pd ek
        (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    · exact S.impossible3B u th g h x1 i1 j1 (S.onlyAX g.ha g.hx h.2.2.2 ax tri)
  · exact (S.impossible4 u th g h).elim
  · exact (S.impossible5 u th g h (S.mix5x u th g h) (S.mix5j u th g h)
      (S.splitNoX u g.hk g.ha (Frame.dax S g) h.2.2.2)).elim
  · exact (S.impossible6 u th g h).elim

/-- E101-M. All four entries share one real complementary pair. -/
theorem fourReturns (u : S.Isolated f a x) (th : S.Thick) :
    ∃ i j k r s, S.Frame a x i j k ∧ S.P r ∧ S.P s ∧ r+s=S.F ∧ r≠f ∧
      S.Entry r a k ∧ S.Entry s k i ∧ S.Entry r i j ∧ S.Entry s i a := by
  obtain ⟨i,j,k,g,t,mx,mi,mj,n⟩ := S.onlyCase u th
  obtain ⟨r,s,hr,hs,p,df,w,v,l,b⟩ := S.returns3C u th g t mx mi mj n
  exact ⟨i,j,k,r,s,g,hr,hs,p,df,⟨hr,g.ha,w⟩,⟨hs,g.hk,v⟩,⟨hr,g.hi,l⟩,hs,g.hi,b⟩

/-- E101-A. No shape, mark, global type or fibre-count hypothesis. -/
theorem isolatedThick (u : S.Isolated f a x) (th : S.Thick) :
    ∃ r s, S.ExactPF4 r f s := by
  obtain ⟨i,j,k,g,t,mx,mi,mj,n⟩ := S.onlyCase u th
  exact S.type3C u th g t mx mi mj n

end P20.NS
