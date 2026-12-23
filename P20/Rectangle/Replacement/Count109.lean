module

public import P20.Rectangle.Replacement.Base109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q z : Int} {K L r i j h w : Nat}

theorem outerOne109 (f : S.Row109 a b x y c K L r)
    (hp : S.Outer108 a b x y (K+1) (L+1) p) (hq : S.P q) (e : p+q=S.F) :
    Tri109 x y a (p+b-c) := by
  obtain ⟨w,m⟩ := S.triSplit109 f (hp.1.1.2 _ f.hx.1 f.hx.2.1) (S.noLoop hp.1.1 _)
  cases w with
  | zero => exact (S.outerAvoid109 f hp hq e (by simpa using m)).elim
  | succ w =>
    rw [nextMult] at m
    have u : S.Uses (p+b) c := S.via (S.add (S.triMem109 f m) (S.mult_mem f.hk.1 w))
      (by omega)
    obtain ⟨v,n⟩ := S.triSplit109 f (hq.1.2 _ f.hk.1 f.hk.2.1) (S.opposite e u)
    have d : v=0 := by
      cases v with
      | zero => rfl
      | succ v =>
        rw [nextMult] at n
        exact (hq.1.1 (S.via (S.add (S.triMem109 f n) (S.mult_mem f.hk.1 v)) (by omega))).elim
    rw [d,zeroMult,Int.sub_zero] at n
    rw [show p+b-c=S.F+b-(q+c) by omega]
    exact S.triCompl109 f n (by unfold Uses at u;exact S.via u (by omega))

def FirstC109 (x y a c : Int) (w : Nat) := First
  (fun t => 0<t ∧ Tri109 x y a (mult c t)) w

theorem inside109 (f : S.Row109 a b x y c K L r) (t : Tri109 x y a z)
    (m : S.mem (S.F+b-z-c)) :
    ∃ n, FirstC109 x y a c n ∧ S.mem (S.F+b-z-mult c n) := by
  have no : ¬ S.Uses (S.F+b-z-c) b := by
    intro u
    unfold Uses at u
    exact S.gap (S.via (S.add u (S.add (S.triMem109 f t) f.hk.1)) (by omega))
  obtain ⟨v,p⟩ := S.triSplit109 f m no
  have eq : S.F+b-(z+(S.F+b-z-c-mult c v))=mult c (v+1) := by
    rw [nextMult];omega
  have w0 := S.triCompl109 f (triAdd109 t p) (by rw [eq];exact S.mult_mem f.hk.1 _)
  rw [eq] at w0
  obtain ⟨n,h⟩ := least (fun t => 0<t ∧ Tri109 x y a (mult c t)) (v+1) ⟨by omega,w0⟩
  have le : n≤v+1 := Nat.le_of_not_lt (fun d => h.2 _ d ⟨by omega,w0⟩)
  have b0 := S.diffMult f.hk.1 le
  rw [nextMult] at b0
  exact ⟨n,h,S.via (S.add (S.triMem109 f p) b0) (by omega)⟩

theorem cLong109 (f : S.Row109 a b x y c K L r)
    (h : FirstC109 x y a c w) : 2≤w := by
  obtain ⟨⟨p,i,j,u,v⟩,_⟩ := h
  by_cases g : w=1
  · rw [g,nextMult,zeroMult,Int.zero_add] at v
    have z : c=word5 a b x y c u 0 i j 0 := by
      unfold xyz109 at v
      simp only [word5,zeroMult];omega
    obtain ⟨A,_,X,Y,_⟩ := S.wordUses f.toFrame z
    have nd := f.nd
    simp at nd
    have d (b) (hb : S.Atom b) (m : Nat) (ne : b≠c)
        (e : 0<m → S.Uses c b) : m=0 :=
      Nat.eq_zero_of_not_pos (fun w => ne (S.atomOnly f.hk _ hb (e w)))
    rw [d _ f.hi _ (by omega) X,d _ f.hj _ (by omega) Y,d _ f.ha _ (by omega) A] at v
    simp only [xyz109,zeroMult] at v
    have := f.hk.2.1
    omega
  omega

structure Shift109 (a b x y c : Int) (K L r w i j h : Nat) : Prop
    extends S.Row109 a b x y c K L r where
  lead : FirstC109 x y a c w
  size : 2≤w
  eqC : mult c w=xyz109 x y a i j h
  x0 : i≤K
  y0 : j≤L
  a0 : h≤r

theorem shift109 (f : S.Row109 a b x y c K L r) (m : S.Uses (S.F+b) c) :
    ∃ w i j h, S.Shift109 a b x y c K L r w i j h := by
  have zero : Tri109 x y a 0 := ⟨0,0,0,by simp [xyz109]⟩
  obtain ⟨w,t,s⟩ := S.inside109 f zero (by simpa [Uses] using m)
  obtain ⟨i,j,h,a0,eq⟩ := triNorm109 f.swap t.1.2
  rw [Int.sub_zero,eq] at s
  have u := S.triCap109 f s
  exact ⟨w,i,j,h,f,t,S.cLong109 f t,eq,u.1,u.2,a0⟩

theorem pull109 (f : S.Shift109 a b x y c K L r w i j h)
    (t : Tri109 x y a z) (m : S.mem (S.F+b-z-c)) :
    S.mem (S.F+b-z-mult c w) := by
  obtain ⟨n,u,v⟩ := S.inside109 f.toRow109 t m
  have le : w≤n := Nat.le_of_not_lt (fun l => f.lead.2 n l u.1)
  exact S.via (S.add v (S.diffMult f.hk.1 le)) (by omega)
end P20.NS
