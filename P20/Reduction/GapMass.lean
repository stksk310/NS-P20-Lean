module

public import P20.Reduction.ReflectionNG

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {p q h η : Int} {g : List Int}

def Twin (η x : Int) := ¬ S.mem x ∧ ¬ S.mem (η-x)
def twinInputs (η : Int) (g : List Int) (v : Int) := num g (fun z => S.Twin η (v-z))
def twinScore (η : Int) (g : List Int) (v : Int) := 5-2*S.occ g v-S.twinInputs η g v
def twinTotal (η : Int) (g : List Int) (p : Int) := tot g (fun i => S.twinScore η g (p+i))

theorem gapMass (gap : ¬ S.mem η) (p i j : Int) :
    bit (S.Uses (p+i) j)+bit (S.Uses (η-p+j) i)+bit (S.Twin η (p+i-j))=1 := by
  unfold Uses Twin
  rw [show η-p+j-i=η-(p+i-j) by omega]
  by_cases a : S.mem (p+i-j)
  · have b : ¬ S.mem (η-(p+i-j)) := fun h => gap (S.via (S.add a h) (by omega))
    simp [bit,a,b]
  by_cases b : S.mem (η-(p+i-j)) <;> simp [bit,a,b]

theorem gapSum (gap : ¬ S.mem η) (d : List Int) (p : Int) :
    tot d (fun h => S.occ d (p+h)) + tot d (fun h => S.occ d (η-p+h)) +
    tot d (fun h => S.twinInputs η d (p+h)) = (d.length:Int)*d.length := by
  have e (h : Int) : S.occ d (p+h) + tot d (fun z => bit (S.Uses (η-p+z) h)) +
      S.twinInputs η d (p+h) = d.length := by
    have v := totEq (l:=d) (w:=fun z => bit (S.Uses (p+h) z) +
      bit (S.Uses (η-p+z) h) + bit (S.Twin η (p+h-z))) (v:=fun _ => 1)
      (fun z _ => S.gapMass gap p h z)
    rw [totAdd,totAdd,totConst,Int.one_mul] at v
    exact v
  have t := totEq (l:=d) (fun h _ => e h)
  rw [totAdd,totAdd,totConst,totSwap d d (fun h z => bit (S.Uses (η-p+z) h))] at t
  exact t

theorem twinBalance (gap : ¬ S.mem η) (n : g.length=5) (p : Int) :
    S.twinTotal η g p+S.twinTotal η g (η-p)=0 := by
  have x := S.gapSum gap g p
  have y := S.gapSum gap g (η-p)
  rw [show η-(η-p)=p by omega] at y
  unfold twinTotal twinScore
  simp only [totSub,totMul,totConst,n] at *
  omega

theorem twinSize (nd : g.Nodup) (hp : ¬S.mem p) (hq : ¬S.mem (η-p))
    (hh : h∈g) : 1≤S.twinInputs η g (p+h) := by
  have e := numMono (l:=g) (q:=fun z => z=h) (r:=fun z => S.Twin η (p+h-z))
    (by intro z _ hz; rw [hz,Int.add_sub_cancel]; exact ⟨hp,hq⟩)
  rw [pointIndicator nd,hit hh] at e
  exact e

theorem gapExact (gap : ¬S.mem η) (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup)
    (n : g.length=5) (hp : S.P p) (hq : S.P (η-p)) (u : S.Missing p) (v : S.Missing (η-p))
    (hh : h∈g) : S.occ g (p+h)=2 ∧ S.twinInputs η g (p+h)=1 := by
  have le : ∀ q, S.P q → ¬ S.mem (η-q) → S.Missing q → ∀ z∈g, S.twinScore η g (q+z)≤0 := by
    intro q a b m z hz
    have := S.mixedSize atoms nd a m hz
    have := S.twinSize nd a.1.1 b hz
    unfold twinScore; omega
  have q := totalNonpos (le _ hq (by rw [show η-(η-p)=p by omega]; exact hp.1.1) v)
  have l := totalNonpos (g:=g.erase h) (w:=fun z => S.twinScore η g (p+z))
    (fun z hz => le _ hp hq.1.1 u z (List.mem_of_mem_erase hz))
  have e := S.twinBalance gap n p
  unfold twinTotal at e
  rw [totPerm (List.perm_cons_erase hh),totCons] at e
  have r : 0≤S.twinScore η g (p+h) := by omega
  unfold twinScore at r
  have := S.mixedSize atoms nd hp u hh
  have := S.twinSize nd hp.1.1 hq.1.1 hh
  omega

def GapRegular (g : List Int) (p q : Int) :=
  (∀ h∈g, S.occ g (p+h)=2 ∧ S.occ g (q+h)=2) ∧
  ∀ h∈g, ∀ z∈g, h≠z → (S.Uses (p+h) z ↔ ¬S.Uses (q+z) h)

theorem gapRegularIff (gap : ¬S.mem (p+q)) (atoms : ∀ z, z∈g ↔ S.Atom z)
    (nd : g.Nodup) (n : g.length=5) (hp : S.P p) (hq : S.P q) :
    S.Missing p ∧ S.Missing q ↔ S.GapRegular g p q := by
  constructor
  · rintro ⟨u,v⟩
    have a := fun {h} (hh : h∈g) => S.gapExact gap atoms nd n hp (by rw [show p+q-p=q by omega]; exact hq) u
      (by rw [show p+q-p=q by omega]; exact v) hh
    refine ⟨fun h hh => ⟨(a hh).1,(S.gapExact gap atoms nd n hq
      (by rw [show p+q-q=p by omega]; exact hp) v
      (by rw [show p+q-q=p by omega]; exact u) hh).1⟩,?_⟩
    intro h hh z hz ne
    have w := (a hh).2
    have no : ¬S.Twin (p+q) (p+h-z) := fun t => ne (numUnique
      (q:=fun x => S.Twin (p+q) (p+h-x)) nd (by unfold twinInputs at w; omega)
      hh hz (by unfold Twin; rw [Int.add_sub_cancel,show p+q-p=q by omega]; exact ⟨hp.1.1,hq.1.1⟩) t)
    have e := S.gapMass gap p h z
    rw [miss no,show p+q-p=q by omega] at e
    by_cases b : S.Uses (p+h) z <;> by_cases c : S.Uses (q+z) h <;> simp_all [bit]
  · intro t
    constructor
    · intro z hz i e
      have m := (atoms i).mpr e.2.1
      have l := (S.pureCriterion atoms nd hp m).2.mp ⟨z,hz,e.2.2⟩
      have := (t.1 i m).1
      omega
    · intro z hz i e
      have m := (atoms i).mpr e.2.1
      have l := (S.pureCriterion atoms nd hq m).2.mp ⟨z,hz,e.2.2⟩
      have := (t.1 i m).2
      omega
end
end P20.NS
