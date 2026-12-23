module

public import P20.Rectangle.Flat.Odd113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem totStrict113 {a b : Int → Int} (mi : i∈g)
    (h : ∀ x∈g, a x≤b x) (lt : a i<b i) : tot g a<tot g b := by
  rw [totPerm (List.perm_cons_erase mi),totPerm (List.perm_cons_erase mi) b,totCons,totCons]
  have := totLe (l:=g.erase i) (w:=a) (v:=b) (fun x hx => h x (List.mem_of_mem_erase hx))
  omega

theorem billStrict113 (t : S.LargeAS l g) (nc : S.NoCross)
    (hz : S.Atom z) (e : S.Entry p i z) (sz : S.inp g (p+i)=3) :
    0<tot g (S.account113 l g) := by
  obtain ⟨j,mj,hq,solo⟩ := S.lone113 t sz
  let q := p+i-j
  have mq := (t.complete.2 _).mpr hq
  have eq : q+j=p+i := by unfold q;omega
  have single : S.Single (q+j) z := by rw [eq];exact e.2.2
  have solo' : ∀ k∈g, j≠k → q+j-k≠S.F-q := by rw [eq];exact solo
  have ub := S.loneBound113 t hq mj ⟨z,hz,single⟩ solo'
  rw [eq,sz] at ub
  have one : num g (S.Single (p+i))=1 := by
    have use := S.atSingle e.1.1 e.2.1 e.2.2
    have le := numOne (q:=S.Single (p+i)) t.nd (by
      intro a ma b mb x y
      exact (x z hz use).symm.trans (y z hz use))
    have := (numPos (w:=S.Single (p+i)) t.nd).mpr ⟨z,(t.atoms _).mpr hz,e.2.2⟩
    omega
  have strict : 4<tot g (S.weight113 q j)+tot g (S.bill113 g (q+j)) := by
    rw [eq]
    unfold bill113 cost113
    rw [totMul,sz]
    unfold num at one
    rw [one];unfold q;omega
  let f := fun r => S.total113 g r + tot g (fun k => tot g (S.bill113 g (r+k)))
  have sum (r) (mr : r∈l) :
      20≤f r ∧ (r=q → 20<f r) := by
    dsimp only [f,total113]
    rw [←totAdd]
    have a : tot g (fun _ => 4)=20 := by rw [totConst,t.len];decide
    rw [←a]
    have aux (k) (mk : k∈g) := S.billRow113 t ((t.complete.2 _).mp mr) mk
    constructor
    · exact totLe (fun k mk => aux k mk)
    intro r0
    subst r
    exact totStrict113 mj (fun k mk => aux k mk) strict
  have row := totStrict113 (a:=fun _ => 20) (b:=f) mq
    (fun r mr => (sum r mr).1) ((sum q mq).2 rfl)
  unfold f at row
  rw [totConst,totAdd] at row
  have flip := totEq (l:=l) (w:=fun p => tot g (fun i => tot g (S.bill113 g (p+i))))
    (v:=fun p => tot g (fun z => tot g (fun i => S.bill113 g (p+i) z)))
    (fun p _ => totSwap g g (fun i => S.bill113 g (p+i)))
  rw [flip,totSwap l g (fun p z => tot g (fun i => S.bill113 g (p+i) z))] at row
  have bound := S.globalBound113 t nc
  change 0<tot g (fun z => tot l (fun p => tot g (fun i => S.bill113 g (p+i) z)))
  omega

end
end P20.NS
