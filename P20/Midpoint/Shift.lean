module

public import P20.Midpoint.Extract
public import P20.Midpoint.SepDeny

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (S : NS)
variable {a x i j k f r s : Int}

theorem shiftCuts (g : S.Frame a x i j k) (mid : f+f=S.F)
    (p : ¬ S.mem (f+x-k)) (q : ¬ S.mem (f+k-x))
    (na : ¬ S.Uses (f+x) a) (nx : ¬ S.Uses (f+i) x)
    (nj : ¬ S.Uses (f+k) j) (np : ¬ S.Uses (f+x-k+x) a)
    {m I J A H B D C K α lam η σ τ υ b c d e z h : Nat}
    (hm : 2≤m) (hI : 0<I) (hJ : 0<J) (hA : 0<A) (hH : 0<H) (hB : 0<B) (hD : 0<D) (hC : 0<C) (hK : 0<K)
    (eA : dot a x i j k ⟨-1,m,0,0,0⟩=f)
    (eX : dot a x i j k ⟨0,-1,I,J,0⟩=f)
    (eI : dot a x i j k ⟨A,0,-1,H,0⟩=f)
    (eJ : dot a x i j k ⟨B,0,0,-1,D⟩=f)
    (eK : dot a x i j k ⟨C,0,K,0,-1⟩=f)
    (eR : dot a x i j k ⟨α,-1,-1,lam,η+1⟩=f)
    (eT : dot a x i j k ⟨0,-2,σ,τ,υ+1⟩=f)
    (eU : dot a x i j k ⟨b,c+1,-1,d,-1⟩=f)
    (eV : dot a x i j k ⟨e,z+1,h,-1,-1⟩=f)
    : False := by
  have cases : K<I ∨ K=I ∨ I<K := by omega
  rcases cases with l|l|l
  · have c0 := S.negative3 g eK eA eX eR (by omega) S.gap
    have c1 := S.negative3 g eK eX eI (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) p
    have c2 := S.negative3 g eK eX eJ (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) p
    have c3 := S.negative3 g eI eK eR (z:=⟨-1,1,0,0,0⟩) (t:=x-a) (by simp [dot] <;> omega) (by omega) na
    have c4 := S.negative3 g eJ eK eR (z:=⟨-1,1,0,0,0⟩) (t:=x-a) (by simp [dot] <;> omega) (by omega) na
    have c5 := S.negative3 g eR eX eI eJ (by omega) S.gap
    have c6 := S.negative3 g eJ eR eA (z:=⟨0,-1,1,0,0⟩) (t:=i-x) (by simp [dot] <;> omega) (by omega) nx
    have c7 := S.negative3 g eR eI eJ eK (by omega) S.gap
    clear eA eX eI eJ eK eR eT eU eV
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
    have v0 := (c0.resolve_right (by omega))
    clear c0
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
    have v1 := (c1.resolve_right (by omega))
    clear c1
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
    have v2 := (c2.resolve_right (by omega))
    clear c2
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
    have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
    clear c3
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
    have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
    clear c4
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
    have v5 := (c5.resolve_right (by omega))
    clear c5
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
    have v6 := ((((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
    clear c6
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
    omega
  · have c0 := S.negative3 g eX eK eT (z:=⟨-1,1,0,0,0⟩) (t:=x-a) (by simp [dot] <;> omega) (by omega) na
    have c1 := S.negative3 g eK eX eJ (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) p
    have c2 := S.negative3 g eJ eK eT eA (by omega) S.gap
    have c3 := S.negative3 g eT eX eX eJ (by omega) S.gap
    have c4 := S.negative3 g eX eT eJ eU (by omega) S.gap
    have c5 := S.negative3 g eX eI eT eA (by omega) S.gap
    have c6 := S.negative3 g eI eX eJ eU (by omega) S.gap
    have c7 := S.negative3 g eA eA eT eU (by omega) S.gap
    have c8 := S.negative3 g eU eA eI eX (by omega) S.gap
    clear eA eX eI eJ eK eR eT eU eV
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
    have v0 := ((((c0.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
    clear c0
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
    have v1 := (c1.resolve_right (by omega))
    clear c1
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
    have v2 := ((((c2.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
    clear c2
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
    have v3 := (((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
    clear c3
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
    have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
    clear c4
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
    have v5 := ((((c5.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
    clear c5
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
    have v6 := (c6.resolve_right (by omega))
    clear c6
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
    have v7 := ((c7.resolve_left (by omega)).resolve_right (by omega))
    clear c7
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
    omega
  · have c0 := S.negative3 g eX eI eK (z:=⟨0,-1,0,0,1⟩) (t:=k-x) (by simp [dot] <;> omega) (by omega) q
    have c1 := S.negative3 g eI eX eJ (z:=⟨0,1,0,0,-1⟩) (t:=x-k) (by simp [dot] <;> omega) (by omega) p
    have c2 := S.negative3 g eA eX eV (z:=⟨0,0,0,-1,1⟩) (t:=k-j) (by simp [dot] <;> omega) (by omega) nj
    have c3 := S.negative3 g eX eK eR (z:=⟨-1,1,0,0,0⟩) (t:=x-a) (by simp [dot] <;> omega) (by omega) na
    have c4 := S.negative3 g eX eK eT (z:=⟨-1,1,0,0,0⟩) (t:=x-a) (by simp [dot] <;> omega) (by omega) na
    have c5 := S.negative3 g eI eX eR (z:=⟨-1,2,0,0,-1⟩) (t:=x+x-k-a) (by simp [dot] <;> omega) (by omega) np
    have c6 := S.negative3 g eR eX eI eJ (by omega) S.gap
    have c7 := S.negative3 g eJ eI eR eV (by omega) S.gap
    have c8 := S.negative3 g eV eA eJ eK (by omega) S.gap
    have c9 := S.negative3 g eJ eT eA eV (by omega) S.gap
    have c10 := S.negative3 g eT eX eK eR (by omega) S.gap
    have c11 := S.negative3 g eJ eA eK eR (by omega) S.gap
    have c12 := S.negative3 g eK eA eI eT (by omega) S.gap
    clear eA eX eI eJ eK eR eT eU eV
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c0
    have v0 := ((((c0.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
    clear c0
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c1
    have v1 := (c1.resolve_right (by omega))
    clear c1
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c2
    have v2 := ((c2.resolve_left (by omega)).resolve_right (by omega))
    clear c2
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c3
    have v3 := ((((c3.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
    clear c3
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c4
    have v4 := ((((c4.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
    clear c4
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c5
    have v5 := (c5.resolve_right (by omega))
    clear c5
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c6
    have v6 := ((((c6.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
    clear c6
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c7
    have v7 := (((c7.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
    clear c7
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c8
    have v8 := (c8.resolve_right (by omega))
    clear c8
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c9
    have v9 := ((((c9.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
    clear c9
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c10
    have v10 := (((c10.resolve_left (by omega)).resolve_left (by omega)).resolve_right (by omega))
    clear c10
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c11
    have v11 := (c11.resolve_right (by omega))
    clear c11
    simp only [Vec.Neg,Vec.plus,Vec.minus] at c12
    omega

theorem shiftPair {h z} (u : S.Isolated f a x)
    (l : ¬S.Uses (f+h) z) (m : ¬S.Uses (f+z) h) : S.P (f+h-z) ∧ S.P (f+z-h) := by
  have e : S.F-(f+h-z)=f+z-h := by have := u.mid; omega
  have a : S.P (f+h-z) := by
    rcases S.partition u.asy (f+h-z) with t|t|t
    · exact (l t.1).elim
    · exact (m (e ▸ t.2.1 : S.mem (f+z-h))).elim
    · exact t.2.2
  exact ⟨a,e ▸ S.reflect u.asy a⟩

theorem impossible2
    (u : S.Isolated f a x) (th : S.Thick) (g : S.Frame a x i j k)
    (t : S.Rows f x i j k [i,j] [a,j] [a,k] [a,i]) : False := by
  have mixx := S.mix2x u th g t
  have mixi := S.mix2i u th g t
  have mixj := S.mix2j u th g t
  have mixk := S.mix2k u th g t
  obtain ⟨tx,ti,tj,tk⟩ := t
  obtain ⟨m,ea,hm,_⟩ := S.longPower th u.hf.1 g.ha g.hx u.fa
  obtain ⟨I,J,ex,hI,hJ⟩ := (S.mixedWord g.hi g.hj tx).mp mixx
  obtain ⟨A,H,ei,hA,hH⟩ := (S.mixedWord g.ha g.hj ti).mp mixi
  obtain ⟨B,D,ej,hB,hD⟩ := (S.mixedWord g.ha g.hk tj).mp mixj
  obtain ⟨C,K,ek,hC,hK⟩ := (S.mixedWord g.ha g.hi tk).mp mixk
  have n := g.nd
  simp at n
  rcases n with ⟨⟨dax,dai,daj,dak⟩,⟨dxi,dxj,dxk⟩,⟨dij,dik⟩,djk⟩
  have xk := S.notThere tx g.hk (by simp [Ne.symm dik,Ne.symm djk])
  have kx := S.notThere tk g.hx (by simp [Ne.symm dax,dxi])
  obtain ⟨p,q⟩ := S.shiftPair u xk kx
  have mid := u.mid
  have noix := S.notThere ti g.hx (by simp [Ne.symm dax,dxj])
  have nojx := S.notThere tj g.hx (by simp [Ne.symm dax,dxk])
  have noik := S.notThere ti g.hk (by simp [Ne.symm dak,Ne.symm djk])
  have noxa := S.opposite u.mid (S.atSingle u.hf.1 g.ha u.fa)
  have nokj := S.notThere tk g.hj (by simp [Ne.symm daj,Ne.symm dij])
  have qa : S.Uses (f+k-x+a) x := by
    have w := S.diffMult g.hx.1 hm
    rw [show mult x 2=0+x+x from rfl] at w
    exact S.via (S.add w g.hk.1) (by omega : _=f+k-x+a-x)
  have npa := S.opposite (q:=f+x-k) (by omega) qa
  have npi : ¬S.Uses (f+x-k+i) x := fun w => noik (S.via w (by omega : _=f+i-k))
  have nqi : ¬S.Uses (f+k-x+i) k := fun w => noix (S.via w (by omega : _=f+i-x))
  have nqj : ¬S.Uses (f+k-x+j) k := fun w => nojx (S.via w (by omega : _=f+j-x))
  obtain ⟨α,lam,η,er⟩ := S.extractajk_ g (p.1.2 i g.hi.1 g.hi.2.1) npi (S.noLoop p.1 i)
  obtain ⟨σ,τ,υ,et⟩ := S.extractijk_ g (p.1.2 x g.hx.1 g.hx.2.1) npa (S.noLoop p.1 x)
  obtain ⟨b,c,d,eu⟩ := S.extractaxj_ g (q.1.2 i g.hi.1 g.hi.2.1) (S.noLoop q.1 i) nqi
  obtain ⟨e,z,h,ev⟩ := S.extractaxi_ g (q.1.2 j g.hj.1 g.hj.2.1) (S.noLoop q.1 j) nqj
  clear dax dai daj dak dxi dxj dxk dij dik djk
  apply S.shiftCuts (α:=α) (lam:=lam) (η:=η) (σ:=σ) (τ:=τ) (υ:=υ) (b:=b) (c:=c)
    (d:=d) (e:=e) (z:=z) (h:=h) g mid xk kx noxa noix nokj npa hm hI hJ hA hH hB hD hC hK
  all_goals
    simp only [dot,word5,zeroMult,multValue,Int.zero_mul,Int.add_mul,Int.neg_mul,Int.one_mul,
      show (-2:Int)= -(1+1) from rfl] at ea ex ei ej ek er et eu ev ⊢
    omega

end P20.NS
