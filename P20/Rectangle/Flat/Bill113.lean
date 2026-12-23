module

public import P20.Rectangle.Flat.Sum113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

def cost113 (g : List Int) (v : Int) := min 2 (5-2*S.inp g v)
def bill113 (g : List Int) (v z : Int) := S.cost113 g v * bit (S.Single v z)

theorem billRow113 (t : S.LargeAS l g) (hp : S.P p) (mi : i∈g) :
    4 ≤ tot g (S.weight113 p i) + tot g (S.bill113 g (p+i)) := by
  have hi := (t.atoms _).mp mi
  have row := S.rowBound113 (g:=g) (p:=p) (i:=i)
  obtain ⟨pos,iff0⟩ := S.pureCriterion t.atoms t.nd hp mi
  by_cases h : S.pureReturn p i
  · have lb := S.pureBound113 t hp mi h
    have := iff0.mp h
    obtain ⟨z,hz,s⟩ := h
    have eq : tot g (S.bill113 g (p+i)) = S.cost113 g (p+i) := by
      have use := S.atSingle hp.1 hi s
      have one : num g (S.Single (p+i))=1 := by
        have le := numOne (q:=S.Single (p+i)) t.nd (by
          intro a ma b mb e f
          exact (e z hz use).symm.trans (f z hz use))
        have := (numPos (w:=S.Single (p+i)) t.nd).mpr ⟨z,(t.atoms _).mpr hz,s⟩
        omega
      unfold bill113
      rw [totMul]
      exact (congrArg (fun n => S.cost113 g (p+i)*n) one).trans (Int.mul_one _)
    rw [eq]
    unfold cost113
    omega
  have ne := mt iff0.mpr h
  have zero := numZero (l:=g) (q:=S.Single (p+i)) (fun z mz s =>
    h ⟨z,(t.atoms _).mp mz,s⟩)
  unfold bill113
  rw [totMul]
  unfold num at zero
  rw [zero,Int.mul_zero]
  omega

def account113 (l g : List Int) (z : Int) :=
  volume l g (fun v => S.bill113 g v z)

theorem billColumn113 (t : S.LargeAS l g) (hz : S.Atom z) (e : S.Entry p i z) :
    S.account113 l g z = S.cost113 g (p+i)*S.inp g (p+i) := by
  rw [←S.atDegree t.complete,←volumeMul]
  simp only [account113,volume]
  apply totEq
  intro q mq
  apply totEq
  intro j mj
  dsimp only [bill113]
  by_cases eq : q+j=p+i
  · rw [eq,hit e.2.2,hit rfl]
  have no : ¬ S.Single (q+j) z := fun u => eq (S.sameColumn hz
    ⟨(t.complete.2 _).mp mq,(t.atoms _).mp mj,u⟩ e)
  rw [miss no,miss eq,Int.mul_zero,Int.mul_zero]

theorem allBills113 (t : S.LargeAS l g) (nc : S.NoCross) :
    0≤tot g (S.account113 l g) := by
  have bound := S.globalBound113 t nc
  have row := totLe (l:=l) (w:=fun _ => 20)
    (v:=fun p => S.total113 g p + tot g (fun i => tot g (S.bill113 g (p+i)))) (by
      intro p mp
      dsimp only [total113]
      rw [←totAdd]
      have eq : tot g (fun _ => 4)=20 := by rw [totConst,t.len];decide
      rw [←eq]
      exact totLe (fun i mi => S.billRow113 t ((t.complete.2 _).mp mp) mi))
  rw [totConst,totAdd] at row
  have flip := totEq (l:=l) (w:=fun p => tot g (fun i => tot g (S.bill113 g (p+i))))
    (v:=fun p => tot g (fun z => tot g (fun i => S.bill113 g (p+i) z)))
    (fun p _ => totSwap g g (fun i => S.bill113 g (p+i)))
  rw [flip,totSwap l g (fun p z => tot g (fun i => S.bill113 g (p+i) z))] at row
  change 0≤tot g (fun z => tot l (fun p => tot g (fun i => S.bill113 g (p+i) z)))
  omega

end
end P20.NS
