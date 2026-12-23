module

public import P20.Reduction.GapMass

@[expose] public section

namespace P20.NS
variable (S : NS) {p q : Int} {x y : Ix5 → Int} {l r u v : Ix5 → Nat}

theorem separateFiveGap (t : S.RingFive x p) (d : StepTwo x y)
    (a : ChosenFive x p l r) (b : ChosenFive y q u v)
    (f : Forward5 l r) (e : ¬ S.mem (p+q)) : v 2+l 2<r 0 := by
  apply Nat.lt_of_not_ge
  intro h
  have e0 : p+x 0=mult (x 4) (l 0)+mult (x 1) (r 0) := a.row 0
  have e2 : p+x 2=mult (x 1) (l 2)+mult (x 3) (r 2) := a.row 2
  have e3 : p+x 3=mult (x 2) (l 3)+mult (x 4) (r 3) := a.row 3
  have z : q+y 2=mult (y 1) (u 2)+mult (y 3) (v 2) := b.row 2
  rw [show y 2=x 4 from d 2,show y 1=x 2 from d 1,show y 3=x 1 from d 3] at z
  have k : l 0<r 3 := f 3
  have m := S.diffMult (t.atom 1).1 h
  rw [mult_split] at m
  have s := S.add (S.usesDiff (t.atom 4) k) (S.usesPow (t.atom 3) (a.rp 2))
  have w := S.add (S.usesPow (t.atom 2) (b.lp 2)) (S.mult_mem (t.atom 2).1 (l 3))
  exact e (S.via (S.add (S.add m s) (S.add w (t.atom 0).1)) (by omega))

theorem dualForwardGap (t : S.RingFive x p) (d : StepTwo x y)
    (a : ChosenFive x p l r) (b : ChosenFive y q u v)
    (f : Forward5 l r) (g : Forward5 u v) (e : ¬ S.mem (p+q)) : False := by
  have h := S.separateFiveGap t d a b f e
  have e0 : p+x 0=mult (x 4) (l 0)+mult (x 1) (r 0) := a.row 0
  have z : q+y 2=mult (y 1) (u 2)+mult (y 3) (v 2) := b.row 2
  have w : q+y 0=mult (y 4) (u 0)+mult (y 1) (v 0) := b.row 0
  have j : q+y 4=mult (y 3) (u 4)+mult (y 0) (v 4) := b.row 4
  rw [show y 2=x 4 from d 2,show y 1=x 2 from d 1,show y 3=x 1 from d 3] at z
  rw [show y 0=x 0 from d 0,show y 4=x 3 from d 4,show y 1=x 2 from d 1] at w
  rw [show y 4=x 3 from d 4,show y 3=x 1 from d 3,show y 0=x 0 from d 0] at j
  have gg : u 1<v 4 := g 4
  have two : 2≤v 4 := by have := b.lp 1; omega
  have m := S.diffMult (t.atom 0).1 two
  change S.mem (mult (x 0) (v 4)-(0+x 0+x 0)) at m
  have n := S.diffMult (t.atom 1).1 (show v 2≤r 0 by omega)
  have o := S.diffMult (t.atom 2).1 (Nat.le_of_lt (show u 2<v 0 from g 0))
  have s := S.usesPow (t.atom 3) (b.lp 0)
  have k := S.add (S.mult_mem (t.atom 4).1 (l 0)) (t.atom 4).1
  have i := S.mult_mem (t.atom 1).1 (u 4)
  exact e (S.via (S.add (S.add m n) (S.add (S.add o s) (S.add k i))) (by omega))

theorem dualFiveGap (t : S.RingFive x p) (s : S.RingFive y q)
    (d : StepTwo x y) (e : ¬ S.mem (p+q)) : False := by
  obtain ⟨l,r,a⟩ := S.mixedFive t
  obtain ⟨u,v,b⟩ := S.mixedFive s
  rcases S.signRight t a.row a.rp with f|f <;>
    rcases S.signRight s b.row b.rp with g|g
  · exact S.dualForwardGap t d a b f g e
  · exact S.dualForwardGap (S.flipRing s) (stepRev (stepRev (stepRev d)))
      (flipChoice b) (flipChoice (flipChoice a)) (flipSign g)
      (by
        intro i
        unfold revFiveNat
        rw [(by decide : ∀ i : Ix5, 4*(4*(i+2))=i+2) i,
            (by decide : ∀ i : Ix5, 4*(4*i)=i) i]
        exact f i) (by rw [Int.add_comm]; exact e)
  · exact S.dualForwardGap s (stepRev d) b (flipChoice a) g (flipSign f) (by rw [Int.add_comm]; exact e)
  · exact S.dualForwardGap (S.flipRing t) (stepRev (stepRev d))
      (flipChoice a) (flipChoice b) (flipSign f) (flipSign g) e
theorem secondRingGap {g : List Int} (t : S.MutualFive g p) (reg : S.GapRegular g p q)
    (r : S.RingFive x p) : S.RingFive (fun i => x (2*i)) (q) := by
  have col (i j : Ix5) (neq : j≠i) (l : j≠i+4) (h : j≠i+1) :
      S.Uses (q+x i) (x j) := by
    have m := fun z => (t.atoms _).mpr (r.atom z)
    have d : x j≠x i := fun e => neq (r.distinct _ _ e)
    apply Classical.byContradiction
    intro no
    have v := (reg.2 _ (m j) _ (m i) d).mpr no
    exact S.ringForbid r i j l h (t.symm _ (m j) _ (m i) v)
  refine ⟨fun i => r.atom _,?_,?_⟩
  · intro i j e
    exact (by decide : ∀ i j : Ix5, 2*i=2*j → i=j) i j (r.distinct _ _ e)
  intro i
  let a := 2*(i+4)
  let b := 2*(i+1)
  have ab : x a≠x b := fun e => (by decide : ∀ i : Ix5, 2*(i+4)≠2*(i+1)) i (r.distinct _ _ e)
  have ha := col (2*i) a ((by decide : ∀ i : Ix5, 2*(i+4)≠2*i) i)
    ((by decide : ∀ i : Ix5, 2*(i+4)≠2*i+4) i) ((by decide : ∀ i : Ix5, 2*(i+4)≠2*i+1) i)
  have hb := col (2*i) b ((by decide : ∀ i : Ix5, 2*(i+1)≠2*i) i)
    ((by decide : ∀ i : Ix5, 2*(i+1)≠2*i+4) i) ((by decide : ∀ i : Ix5, 2*(i+1)≠2*i+1) i)
  obtain ⟨l,n,h,e⟩ := selectNum t.nd (S.Uses (q+x (2*i)))
  have sz := (reg.1 _ ((t.atoms _).mpr (r.atom (2*i)))).2
  unfold occ at sz
  have ma := (h _).mpr ⟨(t.atoms _).mpr (r.atom a),ha⟩
  have mb := (h _).mpr ⟨(t.atoms _).mpr (r.atom b),hb⟩
  intro z hz
  change S.Uses (q+x (2*i)) z ↔ z∈[x a,x b]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro u
    have mz := (h _).mpr ⟨(t.atoms _).mpr hz,u⟩
    apply Classical.byContradiction
    intro no
    have nd : [z,x a,x b].Nodup := by simp [ab]; grind
    have too := subLength _ l nd (by simp [ma,mb,mz])
    simp only [List.length_cons,List.length_nil] at too
    omega
  · rintro (d|d)
    · exact d.symm ▸ ha
    · exact d.symm ▸ hb

theorem sharedGapArrow {g : List Int} (gap : ¬ S.mem (p+q))
    (atoms : ∀ a, a∈g ↔ S.Atom a) (nd : g.Nodup) (len : g.length=5)
    (reg : S.GapRegular g p q) (hp : S.PF p) :
    ∃ a∈g, ∃ b∈g, a≠b ∧ S.Uses (p+a) b ∧ S.Uses (q+a) b ∧
      ¬ S.Uses (p+b) a ∧ ¬ S.Uses (q+b) a ∧ S.mem (p+q+2*a-2*b) := by
  apply Classical.byContradiction
  intro no
  have symm : ∀ a∈g, ∀ b∈g, S.Uses (p+a) b → S.Uses (p+b) a := by
    intro a ha b hb u
    apply Classical.byContradiction
    intro v
    have ne : a≠b := by intro e; subst b; exact v u
    have w : S.Uses (q+a) b := Classical.byContradiction
      (fun d => v ((reg.2 _ hb _ ha (Ne.symm ne)).mpr d))
    exact no ⟨a,ha,b,hb,ne,u,w,v,(reg.2 _ ha _ hb ne).mp u,S.via (S.add u w) (by omega)⟩
  have t : S.MutualFive g p := ⟨nd,len,atoms,fun a h => (reg.1 a h).1,hp.1,symm⟩
  obtain ⟨z,r⟩ := S.asRing t
  exact S.dualFiveGap r (S.secondRingGap t reg r) (fun _ => rfl) gap

theorem alignedArrow {g : List Int} {c k b η θ n m : Int} (t : S.AlignedNG c k b η θ n m)
    (atoms : ∀ a, a∈g ↔ S.Atom a) (nd : g.Nodup) (len : g.length=5)
    (hp : S.ExternalNG b p) (u : S.Missing p) (v : S.Missing (η-p)) :
    ∃ a∈g, ∃ z∈g, a≠z ∧ S.Uses (p+a) z ∧ S.Uses (η-p+a) z ∧
      ¬ S.Uses (p+z) a ∧ ¬ S.Uses (η-p+z) a ∧ S.mem (η+2*a-2*z) := by
  have hq := S.uniformReflect t.toPacketNG hp t.he t.shared
  have gap : ¬ S.mem (p+(η-p)) := by rw [show p+(η-p)=η by omega]; exact t.he.1
  have reg := (S.gapRegularIff gap atoms nd len hp.1 hq.1).mp ⟨u,v⟩
  have w := S.sharedGapArrow gap atoms nd len reg hp.1.1
  rw [show p+(η-p)=η by omega] at w
  exact w
end P20.NS
