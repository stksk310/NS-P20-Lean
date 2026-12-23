module

public import P20.Midpoint.Census

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS)
variable {l d : List Int} {v y x i j k h z p q : Int}

theorem atomOnly (a : S.Atom x) : S.Single x x := by
  intro b hb u
  have pos := hb.2.1
  have e := a.2.2 b (x-b) hb.1 u (by omega)
  omega

theorem sameColumn {b : Int} (hz : S.Atom z) (e : S.Entry p h z)
    (e' : S.Entry q b z) : p+h=q+b := by
  obtain ⟨_,_,m,c,w⟩ := (S.entryIff hz).mp e
  obtain ⟨_,_,n,t,r⟩ := (S.entryIff hz).mp e'
  rw [w,r,Nat.succ.inj (S.criticalUnique c t)]

def AllColumns := ∀ z, S.Atom z → ∃ p h, S.Entry p h z
def spike (d : List Int) (v : Int) (top : Int) (t : Int) :=
  max 0 (top-S.inp d v) * bit (t=v)

theorem spikeSize (hl : S.Complete l) (d : List Int) (v top : Int) :
    volume l d (S.spike d v top) = max 0 (top-S.inp d v)*S.inp d v := by
  unfold spike
  rw [volumeMul,S.atDegree hl]

theorem spikeNonneg (d : List Int) (v top t : Int) : 0≤S.spike d v top t := by
  exact Int.mul_nonneg (by omega) (bitBounds _).1

theorem inpBounds (hd : d.length=4) (v : Int) : 0≤S.inp d v ∧ S.inp d v≤4 := by
  have e := numBounds d (fun h => S.P (v-h))
  unfold inp; omega

theorem topFive (hl : S.Complete l) (hd : d.length=4) (y : Int) :
    volume l d (S.spike d y 5) ≤ 6 ∧
    (S.inp d y ≤ 1 → volume l d (S.spike d y 5) ≤ 4) := by
  rw [S.spikeSize hl]
  have t := S.inpBounds hd y
  have a : S.inp d y=0 ∨ S.inp d y=1 ∨ S.inp d y=2 ∨ S.inp d y=3 ∨ S.inp d y=4 := by omega
  rcases a with e|e|e|e|e <;> rw [e] <;> decide

theorem topThree (hl : S.Complete l) (hd : d.length=4) (y : Int) :
    volume l d (S.spike d y 3) ≤ 2 := by
  rw [S.spikeSize hl]
  have t := S.inpBounds hd y
  have a : S.inp d y=0 ∨ S.inp d y=1 ∨ S.inp d y=2 ∨ S.inp d y=3 ∨ S.inp d y=4 := by omega
  rcases a with e|e|e|e|e <;> rw [e] <;> decide

def Grant (l d : List Int) (z : Int) (w : Int → Int) :=
  (∀ v, 0≤w v) ∧ volume l d w≤2 ∧
    (∀ p h, S.Entry p h z → 3-S.inp d (p+h)≤w (p+h)) ∧
    (∀ p h, S.Entry p h z → S.inp d (p+h)=0 → volume l d w=0)

theorem grantExists (all : S.AllColumns) (hl : S.Complete l) (hd : d.length=4)
    (hz : S.Atom z) : ∃ w, S.Grant l d z w := by
  obtain ⟨p,h,e⟩ := all z hz
  refine ⟨S.spike d (p+h) 3,S.spikeNonneg _ _ _,S.topThree hl hd _,?_,?_⟩
  · intro q b t
    rw [S.sameColumn hz t e]
    unfold spike
    rw [hit rfl,Int.mul_one]
    omega
  · intro q b t u
    rw [S.sameColumn hz t e] at u
    rw [S.spikeSize hl,u,Int.mul_zero]

def shortList (x i j k : Int) := [x,i,j,k]
theorem shortFacts (g : S.Frame y x i j k) :
    (shortList x i j k).Nodup ∧
    (∀ b∈shortList x i j k, S.Atom b ∧ b≠y) ∧
    ∀ b, S.Atom b → b=y ∨ b∈shortList x i j k := by
  have n := List.nodup_cons.mp g.nd
  refine ⟨n.2,?_,?_⟩
  · intro b m
    refine ⟨?_,fun e => n.1 (e ▸ m)⟩
    simp [shortList] at m
    rcases m with rfl|rfl|rfl|rfl
    exact g.hx
    exact g.hi
    exact g.hj
    exact g.hk
  · intro b hb
    rcases g.gen b hb with w|w|w|w|w <;> simp [shortList,w]

def Both (x y v : Int) := S.Support v [x,y]
theorem unitForce (h : S.P (y-x)) (u : S.Uses v y) (ne : v≠y) : S.Uses v x := by
  have pos := S.pos (show S.mem (v-y) from u)
  exact S.via (h.1.2 (v-y) u (by omega)) (by omega : _=v-x)

theorem unitEntry (hy : S.Atom y) (hx : S.Atom x) (h : S.P (y-x)) :
    S.Entry (y-x) x y := ⟨h,hx,by rw [Int.sub_add_cancel]; exact S.atomOnly hy⟩

theorem unitScore (g : S.Frame y x i j k) (h0 : S.P (y-x))
    (hd : d=shortList x i j k)
    (hp : S.P p) (hh : h∈d)
    {u : Int → Int} (un : 0≤u (p+h))
    (us : ∀ z∈d, S.Entry p h z → 3-S.inp d (p+h)≤u (p+h)) :
    S.score d (p+h) ≤ S.spike d y 5 (p+h)+u (p+h)+2*bit (S.Both x y (p+h)) := by
  subst d
  let d := shortList x i j k
  obtain ⟨nd,atom,gen⟩ := S.shortFacts g
  have a := (atom h hh).1
  have nn := S.spikeNonneg d y 5 (p+h)
  have pos := (bitBounds (S.Both x y (p+h))).1
  have cnt : 1≤S.inp d (p+h) := by
    have j : S.P (p+h-h) := by simpa using hp
    have e := numMono (l:=d) (q:=fun b => b=h) (r:=fun b => S.P (p+h-b))
      (fun b _ t => t.symm ▸ j)
    rw [pointIndicator nd,hit hh] at e
    exact e
  have nonneg : 0≤S.occ d (p+h) := (numBounds _ _).1
  change 5-2*S.occ d (p+h)-S.inp d (p+h) ≤ S.spike d y 5 (p+h)+u (p+h)+2*bit _
  by_cases w : p+h=y
  · have cv : 5-S.inp d (p+h) ≤ S.spike d y 5 (p+h) := by
      rw [w]
      unfold spike
      rw [hit rfl,Int.mul_one]; omega
    omega
  by_cases m : 1<S.occ d (p+h)
  · omega
  have le : S.occ d (p+h)≤1 := by omega
  obtain ⟨z,hz,tz⟩ := S.anyUse (hp.1.2 h a.1 a.2.1)
    (by have t := S.pfPositive hp.1; have b := a.2.1; omega)
  have one {b} (b0 : b∈d) (b1 : S.Uses (p+h) b) : 1 ≤ S.occ d (p+h) := by
    have q := numMono (l:=d) (q:=fun z => z=b) (r:=S.Uses (p+h)) (fun z _ r => r.symm ▸ b1)
    rw [pointIndicator nd,hit b0] at q
    exact q
  by_cases uy : S.Uses (p+h) y
  · have ux := S.unitForce h0 uy w
    have xm : x∈d := by simp [d,shortList]
    have n := one xm ux
    have b : S.Both x y (p+h) := by
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · intro r
        rcases gen _ ht with e|e
        · exact .inr e
        exact .inl (numUnique nd le e xm r ux)
      · rintro (rfl|rfl)
        exact ux
        exact uy
    rw [hit b]
    omega
  have zm : z∈d := (gen z hz).resolve_left (fun b => uy (b ▸ tz))
  have n := one zm tz
  have col : S.Entry p h z := by
    refine ⟨hp,a,?_⟩
    intro t ht r
    have m := (gen t ht).resolve_left (fun b => uy (b ▸ r))
    exact numUnique nd le m zm r tz
  have ev : 3-S.inp d (p+h)≤u (p+h) := us _ zm col
  omega
theorem narrowInput (g : S.Frame y x i j k) (p0 : S.P (y-x)) (w : S.Both x y (y+y)) :
    S.Entry (y-x) y x ∧ S.inp (shortList x i j k) (y-x+y)=0 := by
  have inc : ∀ b, S.Atom b → S.Uses (y-x+y) b → b=x := by
    intro b hb u
    have e := (w b hb).mp (S.usesMore u (S.via g.hx.1 (by omega)))
    simp at e
    exact e.resolve_right (fun t => S.noLoop p0.1 y (t ▸ u))
  have ent : S.Entry (y-x) y x := ⟨p0,g.ha,inc⟩
  refine ⟨ent,numZero ?_⟩
  intro b hb t
  obtain ⟨ha,ne⟩ := (S.shortFacts g).2.1 b hb
  have e : S.Uses (y+y) b := S.via (t.1.2 x g.hx.1 g.hx.2.1) (by omega : _=y+y-b)
  have b' := (w b ha).mp e
  simp at b'
  have a := b'.resolve_right ne
  subst b
  exact t.1.1 (S.atSingle p0.1 g.ha inc)

theorem unitSmall (g : S.Frame y x i j k) (t : S.Both x y v) :
    S.inp (shortList x i j k) y≤1 := by
  have u := (t y g.ha).mpr (by simp)
  have e : v≠y := by
    intro r
    have z := (t x g.hx).mpr (by simp)
    subst v
    exact Frame.dax S g (S.atomOnly g.ha x g.hx z).symm
  have ub : ∀ b∈shortList x i j k, S.P (y-b) → b=x := by
    intro b hb p
    obtain ⟨ha,ne⟩ := (S.shortFacts g).2.1 b hb
    have h := (t b ha).mp (S.unitForce p u e)
    simp at h
    exact h.resolve_right ne
  exact numOne (S.shortFacts g).1 (fun a ha b hb u v => (ub a ha u).trans (ub b hb v).symm)

def binaryCount (l : List Int) (x y h : Int) := num l (fun p => S.Both x y (p+h))

theorem unitEstimate (g : S.Frame y x i j k) (p0 : S.P (y-x)) (hl : S.Complete l)
    (asym : S.AS) (all : S.AllColumns) (big : 5≤l.length) :
    let L := S.binaryCount l x y i+S.binaryCount l x y j+S.binaryCount l x y k
    4*(l.length:Int)≤12+2*L ∧ (S.Both x y (y+y) → 4*(l.length:Int)≤10+2*L) := by
  let d := shortList x i j k
  have hd : d.length=4 := rfl
  obtain ⟨wx,cx⟩ := S.grantExists all hl hd g.hx
  obtain ⟨wi,ci⟩ := S.grantExists all hl hd g.hi
  obtain ⟨wj,cj⟩ := S.grantExists all hl hd g.hj
  obtain ⟨wk,ck⟩ := S.grantExists all hl hd g.hk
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

end
end P20.NS
