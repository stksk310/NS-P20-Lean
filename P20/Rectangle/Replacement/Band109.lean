module

public import P20.Rectangle.Replacement.Inner109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

def Band109 (x y z w b p q : Int) (k l u v d : Nat) :=
  ∃ m M, S.Link109 x y z w b p q k l u v d m ∧ S.Link109 x y z w b q p k l u v d M ∧
    0<m ∧ m≤min k l ∧ 0<M ∧ M≤min k l ∧
    ((p=q ∧ m=M ∧ (m=min k l ∨ m+1=min k l)) ∨
     (p≠q ∧ ((m=min k l ∧ M<min k l) ∨ (M=min k l ∧ m<min k l) ∨
       (u=0 ∧ m<min k l ∧ M<min k l ∧ (m+1=min k l ∨ M+1=min k l)))))

theorem linkRange109 {m} (t : S.Link109 x y z w b p q k l u v d m) :
    0<m ∧ m≤min k l := by
  obtain ⟨_,_,_,_,h0,h1,h2,_⟩ := t
  omega

theorem band109 {m M} (f : S.Frame z b x y w) (cx : S.Critical x (k+1))
    (cy : S.Critical y (l+1)) (swap : x+y=mult z (u+1)+mult w (v+1))
    (hp : S.P p) (hq : S.P q) (sum : p+q=S.F)
    (s : S.Link109 x y z w b p q k l u v d m)
    (t : S.Link109 x y z w b q p k l u v d M) :
    S.Band109 x y z w b p q k l u v d := by
  obtain ⟨h0,h1⟩ := S.linkRange109 s
  obtain ⟨h2,h3⟩ := S.linkRange109 t
  by_cases eq : p=q
  · subst q
    have := S.midBound109 f cx cy swap hp sum s
    exact ⟨m,m,s,s,h0,h1,h0,h1,.inl ⟨rfl,rfl,by omega⟩⟩
  refine ⟨m,M,s,t,h0,h1,h2,h3,.inr ⟨eq,?_⟩⟩
  have no := fun a0 b0 => eq (S.linkTop109 hp hq f.hi f.hj s t a0 b0)
  by_cases a0 : m=min k l
  · exact .inl ⟨a0, Nat.lt_of_not_ge (no (by omega))⟩
  by_cases b0 : M=min k l
  · exact .inr (.inl ⟨b0,by omega⟩)
  have h4 := S.innerBound109 f swap hp hq sum eq s t (by omega) (by omega)
  exact .inr (.inr ⟨h4.1,by omega,by omega,h4.2⟩)

theorem mixBand109 (f : S.Mix109 a b x y c k l u v)
    (hp : S.Outer108 a b x y k l p) (hq : S.Outer108 a b x y k l q)
    (sum : p+q=S.F) :
    S.Band109 x y a c b p q k l u v 0 ∨ S.Band109 x y c a b p q k l v u 1 := by
  rcases S.joined109 f hp hq sum with ⟨r,t⟩|⟨r,t⟩
  · obtain ⟨i,j,I,J,m,h0,h1,h2,g,h3,h4⟩ := r
    obtain ⟨i',j',I',J',M,H0,H1,H2,G,H3,H4⟩ := t
    exact .inl (S.band109 (m:=m) (M:=M) (d:=0) f.toFrame f.xcrit f.ycrit f.swap hp.1 hq.1 sum
      ⟨i,j,I,J,h0,h1,h2,g,h3,h4⟩ ⟨i',j',I',J',H0,H1,H2,G,H3,H4⟩)
  have frame : S.Frame c b x y a := by
    refine ⟨f.hk,f.hx,f.hi,f.hj,f.ha,?_,?_⟩
    · intro z0 hz
      have := f.gen z0 hz
      omega
    have nd := f.nd
    simp at nd ⊢
    omega
  obtain ⟨i,j,I,J,m,h0,h1,h2,g,h3,h4⟩ := r
  obtain ⟨i',j',I',J',M,H0,H1,H2,G,H3,H4⟩ := t
  exact .inr (S.band109 (m:=m) (M:=M) (d:=1) frame f.xcrit f.ycrit
    (f.swap.trans (Int.add_comm _ _)) hp.1 hq.1 sum
    ⟨I,J,i,j,h0,by omega,by omega,h3,g,h4⟩ ⟨I',J',i',j',H0,by omega,by omega,H3,G,H4⟩)
end P20.NS
