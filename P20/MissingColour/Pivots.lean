module

public import P20.MissingColour.MidBound

@[expose] public section

namespace P20.NS
abbrev Plane5 := Ix5 → Int
def lin5 (a : Int) (u : Plane5) (b : Int) (v : Plane5) : Plane5 :=
  fun i => a*u i+b*v i

def Linear5 (R : Plane5 → Plane5) := ∀ a u b v i,
  R (lin5 a u b v) i=a*R u i + b*R v i
def Faithful5 (R : Plane5 → Plane5) := ∀ t, (∀ i, R t i=0) → ∀ i, t i=0

def Pivots (R : Plane5 → Plane5) (n : Nat) (l : List Ix5) :=
  l.Nodup ∧ l.length=n ∧ ∀ w : Plane5, ∃ t : Plane5, ∃ m : Int, m≠0 ∧
    (∀ j : Ix5, n≤j.val → t j=0) ∧ ∀ i∈l, R t i=m*w i

theorem getPivots {R} (linear : Linear5 R) (faith : Faithful5 R) (n) (h : n≤5) :
    ∃ l, Pivots R n l := by
  induction n with
  | zero => exact ⟨[],by simp,rfl,fun w => ⟨fun _ => 0,1,by decide,by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨l,nd,len,solve⟩ := ih (by omega)
    let e : Ix5 := ⟨n,by omega⟩
    let unit : Plane5 := fun i => if i=e then 1 else 0
    obtain ⟨t,m,ne,off,ok⟩ := solve (R unit)
    let v := lin5 m unit (-1) t
    have nz : v e≠0 := by
      have z := off e (Nat.le_refl _)
      simpa [v,lin5,unit,z] using ne
    have gone : ∀ i∈l, R v i=0 := by
      intro i hi
      unfold v; rw [linear,ok _ hi]; simp; omega
    have ex : ∃ i, R v i≠0 := by
      apply Classical.byContradiction
      intro no
      exact nz (faith v (fun i => Classical.byContradiction (fun z => no ⟨i,z⟩)) e)
    obtain ⟨i,pivot⟩ := ex
    refine ⟨i::l,List.nodup_cons.mpr ⟨fun hi => pivot (gone _ hi),nd⟩,by simp [len],?_⟩
    intro w
    obtain ⟨u,b,nb,tail,eq⟩ := solve w
    let d := b*w i-R u i
    refine ⟨lin5 (R v i) u d v,R v i*b,Int.mul_ne_zero pivot nb,?_,?_⟩
    · intro j hj
      have diff : j≠e := by intro q; subst j; change n+1≤n at hj; omega
      simp [lin5,v,unit,diff,off j (by omega),tail j (by omega)]
    · intro j hj
      rw [linear]
      rcases List.mem_cons.mp hj with z|z
      · subst j
        rw [Int.mul_assoc,Int.mul_comm d,← Int.mul_add]
        unfold d
        rw [show R u i+(b*w i-R u i)=b*w i by omega]
      · rw [gone _ z,eq _ z,Int.mul_zero,Int.add_zero,Int.mul_assoc]

theorem scaledSolve {R} (linear : Linear5 R) (faith : Faithful5 R) (w : Plane5) :
    ∃ t : Plane5, ∃ m : Int, 0<m ∧ ∀ i, R t i=m*w i := by
  obtain ⟨l,nd,len,solve⟩ := getPivots linear faith 5 (by decide)
  have all : ∀ i : Ix5, i∈l := by
    intro i
    apply Classical.byContradiction
    intro no
    have too := subLength ((i::l).map (fun z => (z.val:Int))) [0,1,2,3,4]
    have n : ((i::l).map (fun z => (z.val:Int))).Nodup := by
      have n0 : (i::l).Nodup := List.nodup_cons.mpr ⟨no,nd⟩
      unfold List.Nodup at *
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp ?_ n0
      intro a b d eq
      exact d (Fin.ext (by omega))
    have k := too n (by
      intro z hz
      obtain ⟨j,_,e⟩ := List.mem_map.mp hz
      simp
      have : j.val<5 := j.isLt
      omega)
    simp [len] at k
  obtain ⟨t,m,ne,_,e⟩ := solve w
  by_cases h : 0<m
  · exact ⟨t,m,h,fun i => e i (all i)⟩
  refine ⟨lin5 (-1) t 0 t,-m,by omega,fun i => ?_⟩
  rw [linear,e i (all i)]
  simp [Int.neg_mul]
end P20.NS
