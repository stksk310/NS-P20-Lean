module

public import P20.Rectangle.Flat.Pay113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem orbit113 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) :
    S.surplus113 g p + (if p=S.F-p then 0 else S.surplus113 g (S.F-p))
      ≤ 2*num g (S.exclusive113 p) := by
  have a := S.deficitBalance113 t nc hp
  have hq := S.reflect t.asym hp
  have b := S.payRow113 t hp
  have c := S.payRow113 t hq
  unfold num
  rw [←totMul]
  by_cases mid : p=S.F-p
  · rw [if_pos mid,Int.add_zero]
    have eq := congrArg (S.surplus113 g) mid
    have eq' := congrArg (S.deficit113 g) mid
    apply Int.le_trans (show S.surplus113 g p≤tot g (S.paid113 g p) by omega)
    apply totLe
    intro z mz
    have := bitBounds (S.exclusive113 p z)
    rcases S.paidOne113 t hp ((t.atoms _).mp mz) with no|⟨_,le,h,_⟩
    · omega
    simp only [hit h];omega
  rw [if_neg mid]
  apply Int.le_trans (show S.surplus113 g p + S.surplus113 g (S.F-p) ≤
    tot g (S.paid113 g p) + tot g (S.paid113 g (S.F-p)) by omega)
  rw [←totAdd]
  apply totLe
  intro z mz
  try dsimp only
  have := bitBounds (S.exclusive113 p z)
  have hz := (t.atoms _).mp mz
  rcases S.paidOne113 t hp hz with no|⟨h0,le,h,i,e,u⟩
  · rcases S.paidOne113 t hq hz with no'|⟨_,le,h,_⟩
    · omega
    rw [hit (S.exFlip113.mp h)]
    omega
  rw [hit h]
  rcases S.paidOne113 t hq hz with no'|⟨h1,le',_,j,f,v⟩
  · omega
  have n : S.paid113 g p z≠2 := fun k => mid (u k _ _ f).symm
  have m : S.paid113 g (S.F-p) z≠2 := fun k => mid (v k _ _ e)
  omega

end
end P20.NS
