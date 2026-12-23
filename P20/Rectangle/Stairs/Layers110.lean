module

public import P20.Rectangle.Stairs.Boxes110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def blocks110 (M l : Nat) :=
  (stack110 (fun r => (M-r,0,r+1)) M ++ stack110 (fun r => (0,l-(r+1),r+1)) M) ++
  stack110 (fun r => (0,r,M+1)) (l-M)

theorem blocksMem110 (le : M≤l) : Coord110.mk i j h n ∈ blocks110 M l ↔
    Fit110 (M+1) l i j h n ∧ (i=0 ∨ j=0) := by
  simp only [blocks110,List.mem_append,stackMem110,Fit110]
  constructor
  · rintro ((⟨r,h0,h1,h2,h3,h4⟩|⟨r,h0,h1,h2,h3,h4⟩)|⟨r,h0,h1,h2,h3,h4⟩) <;> omega
  intro g
  by_cases pos : 0<i
  · exact .inl (.inl ⟨M-i,by omega⟩)
  by_cases high : j<l-M
  · exact .inr ⟨j,by omega⟩
  exact .inl (.inr ⟨l-j-1,by omega⟩)

theorem blocksND110 (le : M≤l) : (blocks110 M l).Nodup := by
  simp only [blocks110,List.Nodup,List.pairwise_append]
  refine ⟨⟨stackND110 _ ?_,stackND110 _ ?_,?_⟩,stackND110 _ ?_,?_⟩
  · simp only;intros;omega
  · simp only;intros;omega
  · rintro ⟨i,j,h,n⟩ g z t rfl
    obtain ⟨r,lt,h1,h2,_⟩ := (stackMem110 _).mp g
    obtain ⟨s,ls,h3,h4,_⟩ := (stackMem110 _).mp t
    omega
  · simp only;intros;omega
  rintro ⟨i,j,h,n⟩ g z t rfl
  obtain ⟨r,lt,h1,h2,_⟩ := (stackMem110 _).mp t
  change j=r at h2
  change i=0 at h1
  simp only [List.mem_append,stackMem110] at g
  rcases g with ⟨s,ls,h3,h4,_⟩|⟨s,ls,h3,h4,_⟩ <;> omega

def stairSum110 : Nat → Nat
  | 0 => 0
  | r+1 => stairSum110 r+(r+1)*(r+2)

theorem blocksLen110 :
    (blocks110 M l).length=2*stairSum110 M+(l-M)*((M+1)*(M+2)) := by
  have aux (f : Nat → Nat × Nat × Nat) (eq : ∀ r, (f r).2.2=r+1) (t : Nat) :
      (stack110 f t).length=stairSum110 t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [stack110,List.length_append,boxLen110,eq,ih,stairSum110]
  have tail0 (t : Nat) : (stack110 (fun r => (0,r,M+1)) t).length=t*((M+1)*(M+2)) := by
    induction t with
    | zero => simp [stack110]
    | succ t ih => rw [stack110,List.length_append,boxLen110,ih,Nat.succ_mul t]
  unfold blocks110
  rw [List.length_append,List.length_append,tail0,aux _ (fun _ => rfl),aux _ (fun _ => rfl)]
  omega
end P20.NS
