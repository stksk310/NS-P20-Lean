module

public import P20.Rectangle.Replacement.Limit109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem singleCorner109 (f : S.Mix109 a b x y c k l u v) :
    ∃ R H, mult x k+y=mult b (R+1)+mult c H ∧ S.Single (mult c H) c := by
  have t := (S.shortOfUse108 f.toRect108 (S.mixPair109 f).1).2.2.1
  have d0 := predMult x (show 0<k by have := f.kl;omega)
  have d1 := predMult y (show 0<l by have := f.ll;omega)
  have e0 := f.eq
  have narrow : S.Narrow109 b b c (mult x k+y-b) := by
    intro z hz m
    unfold Uses at m
    rcases f.gen z hz with rfl|rfl|rfl|rfl|rfl
    · exact (t.2 (k-1) (by have := f.kl;omega) (S.via m (by omega))).elim
    · exact (S.gap (S.via (S.add m (S.mult_mem f.hj.1 (l-1))) (by omega))).elim
    · exact .inl rfl
    · exact (f.xb.1.1 (S.via m (by omega))).elim
    exact .inr (.inr rfl)
  obtain ⟨i,j,H,w,s⟩ := S.narrowSingle109 f.hx f.hx f.hk t.1 narrow
  unfold xyz109 at w
  exact ⟨i+j,H,by rw [nextMult,mult_split];omega,s⟩

theorem edgeSmall109 (f : S.Mix109 a b x y c k l u v) (hp : S.P p)
    (sum : p+p=S.F) (s : S.Edge109 x y a b c p k l u v) : k=2 ∧ l=2 := by
  obtain ⟨l0,py,_,pb,n,pa,_⟩ := s
  subst l
  have h0 := f.kl
  by_cases k0 : k=2
  · exact ⟨k0,rfl⟩
  obtain ⟨R,H,e0,s0⟩ := S.singleCorner109 f
  have d0 := predMult x (show 0<k by omega)
  have eq := f.eq
  rw [show (2:Nat)=1+1 by decide,nextMult y,nextMult y,zeroMult] at eq
  have nd := f.nd
  simp at nd
  have lt : R<n := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [nextMult] at e0
    exact hp.1.1 (S.via (S.add (S.add (S.diffMult f.hx.1 ge)
      (S.mult_mem f.hk.1 H)) f.hj.1) (by omega))
  have lt' : R+1<n := by
    by_cases lt0 : R+1<n
    · exact lt0
    rw [show R+1=n by omega] at e0
    by_cases le : v+2≤H
    · have use : S.Uses (mult x (k-1)) y := S.via (S.diffMult f.hk.1 le) (by omega)
      have := S.shortSingle f.xcrit (show k-1<k+1 by omega) _ f.hj use
      omega
    have m := S.usesDiff f.hi (show 0<k-1 by omega)
    simp only [Uses,zeroMult] at m
    have use : S.Uses y x := S.via
      (S.add m (S.diffMult f.hk.1 (show H≤v+2 by omega))) (by omega)
    have := S.atomOnly f.hj _ f.hi use
    omega
  have less := S.diffMult f.hx.1 (show R+1+1≤n by omega)
  rw [nextMult b (R+1)] at less
  have mx := S.diffMult f.hi.1 (show 1+1≤k-1 by omega)
  simp only [nextMult,zeroMult] at mx
  have mc := S.mult_mem f.hk.1 (v+2)
  have use : S.Uses (mult c H) x := S.via (S.add (S.add less mx) (S.add mc mc)) (by omega)
  have := s0 _ f.hi use
  omega
end P20.NS
