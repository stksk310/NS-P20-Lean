module

public import P20.Rectangle.Replacement.Strip109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q z g : Int} {k l u v i j n : Nat}

theorem block109 (h : S.P (mult x k-g)) (cx : S.Critical x (k+1))
    (hz : S.Atom z) (d : z≠x) (e : S.Uses p z) (no : ¬ S.Uses p g) :
    ¬ S.mem (p-mult x k) := by
  intro w
  have := S.pos w
  by_cases r : p=mult x k
  · subst p
    exact d (S.shortSingle cx (show k<k+1 by omega) _ hz e)
  exact no (S.via (h.1.2 _ w (by omega)) (by omega))

def Lane109 (x y z p : Int) (k l : Nat) :=
  ∃ i j n, S.Strip109 x y z p k l i j n

theorem lane109 (f : S.Mix109 a b x y c k l u v)
    (m : S.mem p) (hz : S.Atom z) (nx : z≠x) (ny : z≠y)
    (narrow : S.Narrow109 x y z p) (e : S.Uses p z)
    (sep : ¬S.Uses p a ∨ ¬S.Uses p c) (no : ¬ S.Uses p a ∨ ¬ S.Uses p b) :
    S.Lane109 x y z p k l := by
  apply S.strip109 f.hi f.hj hz m narrow e nx ny f.xcrit f.ycrit
  · intro w
    unfold Together at w
    have r : S.mem (p-(x+y)) := S.via w (by omega)
    have h := S.mixPair109 f
    exact sep.elim (fun s => s (S.usesMore h.1 r)) (fun s => s (S.usesMore h.2 r))
  · exact no.elim (S.block109 f.xa f.xcrit hz nx e) (S.block109 f.xb f.xcrit hz nx e)
  exact no.elim (S.block109 f.ya f.ycrit hz ny e) (S.block109 f.yb f.ycrit hz ny e)

theorem lanesA109 (f : S.Mix109 a b x y c k l u v)
    (hp : S.P p) (ab : S.Uses (p+a) b) (ac : ¬S.Uses (p+a) c) :
    S.Lane109 x y b (p+a) k l := by
  have nd := f.nd
  simp at nd
  have aa := S.noLoop hp.1 a
  apply S.lane109 f (hp.1.2 _ f.ha.1 f.ha.2.1) f.hx (by omega) (by omega) _ ab (.inl aa) (.inl aa)
  intro z hz w
  rcases f.gen _ hz with rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact (aa w).elim
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)
  exact (ac w).elim

theorem mixLane109 (f : S.Mix109 a b x y c k l u v)
    (hp : S.P p) (bb : S.Loop109 p a b c ∨ S.Loop109 p b a c) :
    (S.Lane109 x y b (p+a) k l ∧ S.Lane109 x y c (p+b) k l ∧ S.Lane109 x y a (p+c) k l) ∨
    (S.Lane109 x y c (p+a) k l ∧ S.Lane109 x y a (p+b) k l ∧ S.Lane109 x y b (p+c) k l) := by
  have nd := f.nd
  simp at nd
  have aa := S.noLoop hp.1 a
  have bb0 := S.noLoop hp.1 b
  have cc := S.noLoop hp.1 c
  have ma := hp.1.2 _ f.ha.1 f.ha.2.1
  have mb := hp.1.2 _ f.hx.1 f.hx.2.1
  have mc := hp.1.2 _ f.hk.1 f.hk.2.1
  have sub (v) := f.gen v
  have Lc {w} (m : S.mem w) (u : S.Uses w c) (a0 : ¬S.Uses w a) (b0 : ¬S.Uses w b) :
      S.Lane109 x y c w k l := by
    apply S.lane109 f m f.hk (by omega) (by omega) _ u (.inl a0) (.inl a0)
    intro z hz h
    have l := sub _ hz
    have za : z≠a := fun d => a0 (d ▸ h)
    have zb : z≠b := fun d => b0 (d ▸ h)
    omega
  have La {w} (m : S.mem w) (u : S.Uses w a) (b0 : ¬S.Uses w b) (c0 : ¬S.Uses w c) :
      S.Lane109 x y a w k l := by
    apply S.lane109 f m f.ha (by omega) (by omega) _ u (.inr c0) (.inr b0)
    intro z hz h
    have l := sub _ hz
    have zc : z≠c := fun d => c0 (d ▸ h)
    have zb : z≠b := fun d => b0 (d ▸ h)
    omega
  rcases bb with ⟨ab,ac,bc,ba,ca,cb⟩|⟨ba,bc,ac,ab,cb,ca⟩
  · exact .inl ⟨S.lanesA109 f hp ab ac,Lc mb bc ba bb0,La mc ca cb cc⟩
  refine .inr ⟨Lc ma ac aa ab,La mb ba bb0 bc,?_⟩
  apply S.lane109 f mc f.hx (by omega) (by omega) _ cb (.inl ca) (.inl ca)
  intro z hz h
  have l := sub _ hz
  have zc : z≠c := fun d => cc (d ▸ h)
  have za : z≠a := fun d => ca (d ▸ h)
  omega
end P20.NS
