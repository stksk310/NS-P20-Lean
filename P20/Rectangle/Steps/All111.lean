module

public import P20.Rectangle.Steps.Shared111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem twoSum111 (w : List Int) (h : ∀ z ∈ w, z=x ∨ z=y) :
    ∃ i j, w.sum=mult x i+mult y j := by
  induction w with
  | nil => exact ⟨0,0,rfl⟩
  | cons z w ih =>
    obtain ⟨i,j,eq⟩ := ih (fun t ht => h t (by simp [ht]))
    rw [List.sum_cons,eq]
    rcases h z (by simp) with rfl|rfl
    · exact ⟨i+1,j,by rw [nextMult];omega⟩
    exact ⟨i,j+1,by rw [nextMult];omega⟩

theorem allC111 (asym : S.AS) (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (flat : S.Flat108 a x y d e) (hp : S.Outer108 a b x y k l p)
    (no : ¬ S.Uses (p+a) b) {r : Int → Nat} (hr : S.Fiber (p+a) r) :
    0<r c := by
  obtain ⟨w,hw,ct⟩ := hr
  rw [ct,List.count_pos_iff]
  apply Classical.byContradiction
  intro nc
  have only : ∀ z ∈ w, z=x ∨ z=y := by
    intro z hz
    have use := (S.fullSupport (hw.1 z hz)).mpr ⟨w,hw,hz⟩
    rcases f.gen z (hw.1 z hz) with h|h|h|h|h
    · exact .inl h
    · subst z;exact (S.noLoop hp.1.1 _ use).elim
    · subst z;exact (no use).elim
    · exact .inr h
    subst z;exact (nc hz).elim
  obtain ⟨i,j,u0⟩ := twoSum111 w only
  have eq := hw.2.symm.trans u0
  have fr := S.flipRow108 f.toRect108
  by_cases h : i=0
  · simp [h] at eq
    have := S.ax111 (S.flipAxis108 fr) hp.1.1 eq
    subst j
    exact hp.2.2.2.1 eq
  by_cases h0 : j=0
  · simp [h0] at eq
    have := S.ax111 fr hp.1.1 eq
    subst i
    exact hp.2.1 eq
  have na : ¬ S.Touch108 a x y i j := fun u => hp.1.1.1 (S.via u (by omega))
  rw [S.flatIff108 f flat (by omega) (by omega)] at na
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have nt : ¬ S.Touch108 b x y (k-i) (l-j) := by
    intro v0
    have := f.eq
    have dx := mult_split x (k-i) i
    have dy := mult_split y (l-j) j
    rw [Nat.sub_add_cancel (by omega)] at dx
    rw [Nat.sub_add_cancel (by omega)] at dy
    exact (S.reflect asym hp.1).1.1 (S.via v0 (by omega))
  rw [S.threshold108 asym f flat (by omega) (by omega) (by omega) (by omega)] at nt
  have iw : k-i+d=k+1 := by
    by_cases neg : k-i+d=k+1
    · exact neg
    exact (nt (.inr (.inr ⟨by omega,by omega,.inl neg⟩))).elim
  have jw : l-j+e=l+1 := by
    by_cases neg : l-j+e=l+1
    · exact neg
    exact (nt (.inr (.inr ⟨by omega,by omega,.inr (.inl neg)⟩))).elim
  rw [show i=d-1 by omega,show j=e-1 by omega] at eq
  have := (S.eta108 asym f g (by rw [←eq,Int.add_sub_cancel];exact hp.1)).1
  exact hp.2.2.2.2 (by omega)

end P20.NS
