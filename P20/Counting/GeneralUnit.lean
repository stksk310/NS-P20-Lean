module

public import P20.Counting.Finish

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {x y i j k z : Int} {l d : List Int}

theorem freeGrant (hl : S.Complete l) (hd : d.length=4) (hz : S.Atom z) :
    ∃ w, S.Grant l d z w := by
  by_cases h : S.FullAt z
  · obtain ⟨p,b,e⟩ := h
    refine ⟨S.spike d (p+b) 3,S.spikeNonneg _ _ _,S.topThree hl hd _,?_,?_⟩
    · intro q t u
      rw [S.sameColumn hz u e]
      unfold spike
      rw [hit rfl,Int.mul_one]; omega
    · intro q t u w
      rw [S.sameColumn hz u e] at w
      rw [S.spikeSize hl,w,Int.mul_zero]
  refine ⟨fun _ => 0,fun _ => Int.le_refl _,?_,?_,?_⟩
  · simp [volume,totConst]
  · exact fun p b e => (h ⟨p,b,e⟩).elim
  · exact fun p b e => (h ⟨p,b,e⟩).elim

-- Adapted from E104 Charges.unitEstimate using freeGrant for empty columns.
theorem freeEstimate (g : S.Frame y x i j k) (p0 : S.P (y-x)) (hl : S.Complete l)
    (asym : S.AS) (big : 5≤l.length) :
    let L := S.binaryCount l x y i+S.binaryCount l x y j+S.binaryCount l x y k
    4*(l.length:Int)≤12+2*L ∧ (S.Both x y (y+y) → 4*(l.length:Int)≤10+2*L) := by
  let d := shortList x i j k
  have hd : d.length=4 := rfl
  obtain ⟨wx,cx⟩ := S.freeGrant hl hd g.hx
  obtain ⟨wi,ci⟩ := S.freeGrant hl hd g.hi
  obtain ⟨wj,cj⟩ := S.freeGrant hl hd g.hj
  obtain ⟨wk,ck⟩ := S.freeGrant hl hd g.hk
  let u := fun v => wx v+wi v+wj v+wk v
  let binary := fun v => bit (S.Both x y v)
  have bound : volume l d (S.score d) ≤ volume l d
      (fun v => S.spike d y 5 v+u v+2*binary v) := by
    apply volumeLe
    intro p hp z hz
    have a := cx.1 (p+z)
    have b := ci.1 (p+z)
    have c := cj.1 (p+z)
    have e := ck.1 (p+z)
    apply S.unitScore (u:=u) g p0 rfl ((hl.2 p).mp hp) hz (by unfold u; omega)
    intro t ht en
    unfold u
    simp only [d,shortList,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · have t := cx.2.2.1 _ _ en; unfold d at t; omega
    · have t := ci.2.2.1 _ _ en; unfold d at t; omega
    · have t := cj.2.2.1 _ _ en; unfold d at t; omega
    · have t := ck.2.2.1 _ _ en; unfold d at t; omega
  rw [S.fourMass asym hl hd,volumeAdd,volumeAdd,volumeMul] at bound
  have vt : volume l d u=volume l d wx+volume l d wi+volume l d wj+volume l d wk := by
    simp only [u,volumeAdd]
  rw [vt] at bound
  have v1 := cx.2.1
  have v2 := ci.2.1
  have v3 := cj.2.1
  have v4 := ck.2.1
  obtain ⟨v5,v6⟩ := S.topFive hl hd y
  have r : S.inp d y≤1 := by
    apply Int.le_of_not_gt
    intro no
    have zero : volume l d binary=0 := by
      unfold volume
      have zz : ∀ p, tot d (fun h => binary (p+h))=0 := fun p =>
        numZero (q:=fun h => S.Both x y (p+h)) (fun h _ s => Int.not_le_of_gt no (S.unitSmall g s))
      rw [totEq (v:=fun _ => 0) (fun p _ => zz p),totConst,Int.zero_mul]
    omega
  have yy := v6 r
  have nox : S.binaryCount l x y x=0 := by
    apply numZero
    intro p hp t
    exact S.noLoop ((hl.2 _).mp hp).1 x ((t x g.hx).mpr (by simp))
  have b : volume l d binary =
      S.binaryCount l x y i+S.binaryCount l x y j+S.binaryCount l x y k := by
    unfold volume
    rw [totSwap l d (fun p h => binary (p+h))]
    change S.binaryCount l x y x+(S.binaryCount l x y i+
      (S.binaryCount l x y j+(S.binaryCount l x y k+0)))=_
    omega
  dsimp only
  constructor
  · omega
  intro h
  obtain ⟨e,w⟩ := S.narrowInput g p0 h
  have q := cx.2.2.2 _ _ e w
  omega

theorem generalUnit (g : S.Frame y x i j k) (p0 : S.P (y-x)) (hl : S.Complete l)
    (asym : S.AS) : l.length≤4 := by
  apply Nat.le_of_not_lt
  intro big
  obtain ⟨t,w⟩ := S.freeEstimate g p0 hl asym big
  by_cases h : S.Both x y (y+y)
  · have narrow := w h
    obtain ⟨e,_⟩ := S.narrowInput g p0 h
    obtain ⟨m,em⟩ := S.onlyMult (p0.1.2 y g.ha.1 g.ha.2.1) e.2.2
    have d : Doubled x y := ⟨m+1,by rw [nextMult]; omega⟩
    have vi := S.narrowCount hl g.hx g.ha d i
    have vj := S.narrowCount hl g.hx g.ha d j
    have vk := S.narrowCount hl g.hx g.ha d k
    have sm : l.length≤5 := by omega
    have pos : 0<num l S.Mid := by
      have count := S.orbitCount asym hl
      have nn := (numBounds l S.Mid).1
      omega
    obtain ⟨f,mem,mid⟩ := (numPos hl.1).mp pos
    have hf := (hl.2 f).mp mem
    unfold Mid at mid
    have ni : i∉[x,y] := by simp [Ne.symm (Frame.dxi S g),Ne.symm (Frame.dai S g)]
    have nj : j∉[x,y] := by simp [Ne.symm (Frame.dxj S g),Ne.symm (Frame.daj S g)]
    have nk : k∉[x,y] := by simp [Ne.symm (Frame.dxk S g),Ne.symm (Frame.dak S g)]
    have ij := S.notTwice hl sm g.hx g.ha d asym mid hf p0 g.hi g.hj ni nj (Frame.dij S g)
    have ik := S.notTwice hl sm g.hx g.ha d asym mid hf p0 g.hi g.hk ni nk (Frame.dik S g)
    have jk := S.notTwice hl sm g.hx g.ha d asym mid hf p0 g.hj g.hk nj nk (Frame.djk S g)
    omega
  have vi := S.broadCount hl g.hx g.ha h p0 i
  have vj := S.broadCount hl g.hx g.ha h p0 j
  have vk := S.broadCount hl g.hx g.ha h p0 k
  omega

theorem unitType (five : S.Five) (a : S.AS) (hy : S.Atom y) (hx : S.Atom x)
    (p : S.P (y-x)) : S.Bound 5 := by
  have ne : y≠x := by have := S.pfPositive p.1; omega
  obtain ⟨i,j,k,g⟩ := S.frameExists five hy hx ne
  obtain ⟨l,h⟩ := S.pfList
  exact S.completeBound h (S.generalUnit g p h a)

theorem noUnit (five : S.Five) (a : S.AS) (hl : S.Complete l) (big : 5≤l.length)
    (hy : S.Atom y) (hx : S.Atom x) : ¬S.P (y-x) := by
  intro p
  have ne : y≠x := by have := S.pfPositive p.1; omega
  obtain ⟨i,j,k,g⟩ := S.frameExists five hy hx ne
  have := S.generalUnit g p hl a
  omega

theorem occupiedLong (five : S.Five) (a : S.AS) (hl : S.Complete l) (big : 5≤l.length)
    (hy : S.Atom y) (h : S.FullAt y) {n} (c : S.Critical y (n+1)) : 2≤n := by
  obtain ⟨p,b,t⟩ := h
  obtain ⟨hp,hb,m,w,e⟩ := (S.entryIff hy).mp t
  have l := Nat.succ.inj (S.criticalUnique c w)
  have u := S.pfPositive hp.1
  have v := hb.2.1
  by_cases k : m=0
  · rw [k,zeroMult] at e; omega
  by_cases j : m=1
  · rw [j,show mult y 1=0+y from rfl] at e
    exact (S.noUnit five a hl big hy hb ((show p=y-b by omega) ▸ hp)).elim
  omega
end
end P20.NS
