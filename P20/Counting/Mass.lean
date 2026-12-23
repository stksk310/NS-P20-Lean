module

public import P20.Midpoint.Unit

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int}

theorem fiveMass (a : S.AS) (h : S.Complete l) (n : g.length=5) :
    volume l g (S.score g)=0 := by
  have t := totEq (l:=l) (fun p _ => S.pointSum a g p)
  rw [totAdd,totAdd,totConst,n,S.reflectedSum h a (fun p => tot g (fun z => S.occ g (p+z)))] at t
  unfold volume score
  simp only [totSub,totMul,totConst,n] at *
  omega

def Low (p : Int) := p+p<S.F
def Mid (p : Int) := p+p=S.F
def Counted (p z : Int) := S.Low p ∧ ((∃ h, S.Entry p h z) ∨ ∃ h, S.Entry (S.F-p) h z)
def CenterAt (z : Int) := ∃ p h, S.Mid p ∧ S.Entry p h z
def FullAt (z : Int) := ∃ p h, S.Entry p h z
def degree (l : List Int) (z : Int) := num l (fun p => S.Counted p z)
def share (l : List Int) (p z : Int) :=
  (1+bit (S.degree l z=1))*bit (S.Counted p z)
def budget (l g : List Int) (p : Int) := tot g (S.share l p)
def mark (l : List Int) (z : Int) := S.CenterAt z ∧ S.degree l z=0
def edge (l : List Int) := ∃ z, S.Atom z ∧ S.CenterAt z ∧ 0<S.degree l z

theorem orbitCount (a : S.AS) (h : S.Complete l) :
    (l.length:Int)=2*num l S.Low+num l S.Mid := by
  have t := totEq (l:=l) (w:=fun p => bit (S.Low p)+bit (S.Low (S.F-p))+bit (S.Mid p))
    (v:=fun _ => 1) (by
      intro p _
      simp only [Low,Mid,bit]
      by_cases h1 : p+p<S.F <;> by_cases h2 : S.F-p+(S.F-p)<S.F <;> by_cases h3 : p+p=S.F <;>
        simp only [h1,h2,h3,if_true,if_false] <;> omega)
  rw [totAdd,totAdd,totConst,S.reflectedSum h a (fun p => bit (S.Low p))] at t
  unfold num
  omega

theorem centerCount (h : S.Complete l) : num l S.Mid≤1 := by
  apply numOne h.1
  intro p _ q _ b c
  unfold Mid at *
  omega

theorem numPos {w : Int → Prop} (nd : l.Nodup) :
    0<num l w ↔ ∃ p∈l, w p := by
  constructor
  · intro pos
    apply Classical.byContradiction
    intro t
    have e := numZero (l:=l) (q:=w) (fun p hp a => t ⟨p,hp,a⟩)
    omega
  · rintro ⟨p,hp,pw⟩
    have u := numMono (l:=l) (q:=fun z => z=p) (r:=w) (fun z _ e => e.symm ▸ pw)
    rw [pointIndicator nd,hit hp] at u
    omega

theorem columnPresent (a : S.AS) (h : S.Complete l) (z : Int) :
    S.FullAt z ↔ S.CenterAt z ∨ 0<S.degree l z := by
  unfold degree
  rw [numPos h.1]
  constructor
  · rintro ⟨p,b,e⟩
    by_cases m : S.Mid p
    · exact .inl ⟨p,b,m,e⟩
    right
    by_cases low : S.Low p
    · exact ⟨p,(h.2 _).mpr e.1,low,.inl ⟨b,e⟩⟩
    refine ⟨S.F-p,(h.2 _).mpr (S.reflect a e.1),?_,.inr ⟨b,?_⟩⟩
    · unfold Mid Low at *; omega
    rw [show S.F-(S.F-p)=p by omega]
    exact e
  · rintro (⟨p,b,_,e⟩|⟨p,_,_,⟨b,e⟩|⟨b,e⟩⟩)
    exact ⟨_,_,e⟩
    exact ⟨_,_,e⟩
    exact ⟨_,_,e⟩

theorem shareSum (a : S.AS) (h : S.Complete l)
    (cap : ∀ z∈g, S.degree l z≤2) :
    tot l (S.budget l g)+2*num g (S.mark l)=2*num g S.FullAt := by
  unfold budget num
  rw [totSwap l g (S.share l),← totMul,← totMul,← totAdd]
  apply totEq
  intro z hz
  unfold share
  rw [totMul]
  change (1+bit (S.degree l z=1))*S.degree l z+2*bit (S.mark l z)=2*bit (S.FullAt z)
  rw [S.columnPresent a h]
  have c := cap z hz
  have n : 0≤S.degree l z := (numBounds _ _).1
  have cases : S.degree l z=0 ∨ S.degree l z=1 ∨ S.degree l z=2 := by omega
  unfold mark
  rcases cases with e|e|e <;> by_cases t : S.CenterAt z <;> simp [e,t,bit] <;> decide

end
end P20.NS
