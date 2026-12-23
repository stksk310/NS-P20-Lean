module

public import P20.Rectangle.Replacement.Shape109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem axisFrame109 (f : S.Frame z b x y w) : S.Frame z b y x w := by
  refine ⟨f.ha,f.hx,f.hj,f.hi,f.hk,?_,?_⟩
  · intro t ht
    have := f.gen t ht
    omega
  have nd := f.nd
  simp at nd ⊢
  omega

theorem midBound109 {m} (f : S.Frame z b x y w) (cx : S.Critical x (k+1))
    (cy : S.Critical y (l+1)) (swap : x+y=mult z (u+1)+mult w (v+1))
    (hp : S.P p) (mid : p+p=S.F)
    (s : S.Link109 x y z w b p p k l u v d m) : min k l ≤ m+1 := by
  obtain ⟨i,j,I,J,_,h1,h2,r,t,g⟩ := s
  by_cases small : min k l ≤ m+1
  · exact small
  have pair : S.Uses (x+y) z ∧ S.Uses (x+y) w := by
    rw [nextMult z,nextMult w] at swap
    have h0 := S.add (S.mult_mem f.ha.1 u) (S.mult_mem f.hk.1 v)
    exact ⟨S.via (S.add h0 f.hk.1) (by omega),S.via (S.add h0 f.ha.1) (by omega)⟩
  obtain ⟨H,eq,_⟩ := S.thirdPure109 f.hi f.hj f.hx f.ha f.hk pair.1 pair.2 mid
    g r t (by omega) (by omega)
  have := r.sep
  rcases t.sep with s0|s0
  · subst I
    have := S.midOne109 f cy swap hp mid eq t
    omega
  subst J
  have t' : S.Strip109 y x w (p+z) l k 0 I (m*(v+1)-d) :=
    ⟨by unfold xyz109;rw [Int.add_comm (mult y 0)];exact t.eq,
      .inl rfl,t.ny,t.nx,t.pos,t.pure⟩
  have := S.midOne109 (S.axisFrame109 f) cx (by rw [Int.add_comm];exact swap :
    y+x=mult z (u+1)+mult w (v+1)) hp mid eq t'
  omega

theorem innerBound109 {m M} (f : S.Frame z b x y w)
    (swap : x+y=mult z (u+1)+mult w (v+1))
    (hp : S.P p) (hq : S.P q) (sum : p+q=S.F) (neq : p≠q)
    (s : S.Link109 x y z w b p q k l u v d m)
    (t : S.Link109 x y z w b q p k l u v d M)
    (a0 : m < min k l) (b0 : M < min k l) :
    u=0 ∧ (m+1=min k l ∨ M+1=min k l) := by
  obtain ⟨i,j,I,J,_,h1,h2,r,g,l1⟩ := s
  obtain ⟨i',j',I',J',_,h3,h4,R,G,l2⟩ := t
  have pair : S.Uses (x+y) z ∧ S.Uses (x+y) w := by
    rw [nextMult z,nextMult w] at swap
    have h0 := S.add (S.mult_mem f.ha.1 u) (S.mult_mem f.hk.1 v)
    exact ⟨S.via (S.add h0 f.hk.1) (by omega),S.via (S.add h0 f.ha.1) (by omega)⟩
  have sr := r.sep
  have sg := g.sep
  have sR := R.sep
  have sG := G.sep
  by_cases cross : 0<I'+I ∧ 0<J'+J
  · obtain ⟨u0,one⟩ := S.opp109 f.hi f.hj f.ha f.hk swap sum G g cross.1 cross.2
    exact ⟨u0,by omega⟩
  obtain ⟨B,eq,_⟩ := S.thirdPure109 f.hi f.hj f.hx f.ha f.hk pair.1 pair.2 sum
    l1 R g (by omega) (by omega)
  obtain ⟨C,eq',_⟩ := S.thirdPure109 f.hi f.hj f.hx f.ha f.hk pair.1 pair.2
    (by omega : q+p=S.F) l2 r G (by omega) (by omega)
  exact (neq (S.equalP109 hp hq f.hx eq eq')).elim
end P20.NS
