module

public import P20.Reduction.MissingFive

@[expose] public section

namespace P20.NS
variable (S : NS) {a b d c k g p q : Int}

def RigidNG (a b : Int) :=
  ∀ u v, S.mem u → S.mem v → 0<u → 0<v → a+b=u+v → u=a ∨ u=b

theorem rigidAlign (h : S.RigidNG a b) (ha : S.Atom a) (hb : S.Atom b)
    (hp : S.PF p) (hq : S.PF q) (r : S.Admissible (a+p)) (s : S.Admissible (b+q)) :
    p=q ∨ a+p=b+q := by
  have u := r q hq
  have v := s p hp
  have := S.pos u
  have := S.pos v
  have x : a+p-q≠0 := fun e => hq.1 (S.via (hp.2 _ ha.1 ha.2.1) (by omega))
  have y : b+q-p≠0 := fun e => hp.1 (S.via (hq.2 _ hb.1 hb.2.1) (by omega))
  have z := h _ _ u v (by omega) (by omega) (by omega)
  omega

theorem uniformTriangle (t : S.PacketNG c k g) (ng : S.NG)
    (frame : S.Frame c k a b d)
    (ab : S.RigidNG a b) (ad : S.RigidNG a d) (bd : S.RigidNG b d) :
    S.Bound 4 ∨ ∃ η θ n m, S.AlignedNG c k g η θ n m := by
  obtain ⟨p,hp,r⟩ := ng a frame.hi
  obtain ⟨q,hq,s⟩ := ng b frame.hj
  obtain ⟨z,hz,v⟩ := ng d frame.hk
  have u := S.rigidAlign ab frame.hi frame.hj hp hq r s
  have w := S.rigidAlign ad frame.hi frame.hk hp hz r v
  have l := S.rigidAlign bd frame.hj frame.hk hq hz s v
  have nd := frame.nd
  simp at nd
  by_cases e : p=q
  · have f : p=z := by omega
    subst q
    subst z
    have h : S.UniformNG c k p := by
      intro i hi ic ik
      rcases frame.gen i hi with j|j|j|j|j
      · exact j.symm ▸ r
      · exact (ic j).elim
      · exact (ik j).elim
      · exact j.symm ▸ s
      · exact j.symm ▸ v
    obtain ⟨θ,n,m,a⟩ := S.alignChoice t hp h
    exact .inr ⟨p,θ,n,m,a⟩
  · have x : a+p=b+q := by omega
    have y : a+p=d+z := by omega
    exact .inl (S.threeBound (K:=a+p) (a:=a) (b:=b) (c:=d)
      ⟨r,by rw [show a+p-a=p by omega]; exact hp,
        by rw [show a+p-b=q by omega]; exact hq,by rw [show a+p-d=z by omega]; exact hz,
        S.via (hp.2 _ frame.hi.1 frame.hi.2.1) (by omega),
        fun i hi => by have := frame.gen i hi; grind⟩ frame.ha frame.hx)

theorem nonrigidWord (ha : S.Atom a) (hb : S.Atom b) (h : ¬ S.RigidNG a b) :
    ∃ r, S.Atom r ∧ r≠a ∧ r≠b ∧ S.Uses (a+b) r := by
  apply Classical.byContradiction
  intro no
  apply h
  intro u v hu hv up vp eq
  obtain ⟨r,hr,w⟩ := S.pickDivisor hu up
  have z := S.usesMore (v:=a+b) w (by rw [eq,show u+v-u=v by omega]; exact hv)
  have n : r=a ∨ r=b := by
    by_cases d : r=a
    · exact .inl d
    · exact .inr (Classical.byContradiction (fun f => no ⟨r,hr,d,f,z⟩))
  rcases n with d|d
  · have := hb.2.2 _ _ w hv (by omega)
    omega
  · have := ha.2.2 _ _ w hv (by omega)
    omega

theorem packetSplit (t : S.PacketNG c k g) (ng : S.NG) (five : S.Five)
    (big : ¬ S.Bound 4) :
    (∃ η θ n m, S.AlignedNG c k g η θ n m) ∨
    ∃ a b r, S.Atom a ∧ S.Atom b ∧ S.Atom r ∧ a≠b ∧ a≠c ∧ a≠k ∧ b≠c ∧ b≠k ∧
      r≠a ∧ r≠b ∧ S.Uses (a+b) r := by
  obtain ⟨a,b,d,f⟩ := S.frameExists five t.left t.right (Int.ne_of_lt t.lt)
  have nd := f.nd
  simp at nd
  apply Classical.byContradiction
  intro no
  have rigid : ∀ x y, S.Atom x → S.Atom y → x≠y → x≠c → x≠k → y≠c → y≠k →
      S.RigidNG x y := by
    intro x y hx hy xy xc xk yc yk
    apply Classical.byContradiction
    intro non
    obtain ⟨r,hr,rx,ry,u⟩ := S.nonrigidWord hx hy non
    exact no (.inr ⟨x,y,r,hx,hy,hr,xy,xc,xk,yc,yk,rx,ry,u⟩)
  exact no (.inl ((S.uniformTriangle t ng f
    (rigid _ _ f.hi f.hj (by omega) (by omega) (by omega) (by omega) (by omega))
    (rigid _ _ f.hi f.hk (by omega) (by omega) (by omega) (by omega) (by omega))
    (rigid _ _ f.hj f.hk (by omega) (by omega) (by omega) (by omega) (by omega))).resolve_left big))
end P20.NS
