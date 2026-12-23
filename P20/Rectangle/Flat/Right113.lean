module

public import P20.Rectangle.Flat.Left113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem right113 (B : S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s) (md : m<d) :
    h=v ∧ 0<j ∧ S.Uses (p+a) y ∧ S.Uses (q+b) y := by
  have f := B.f
  have := B.dm
  have := B.ll
  have := B.vh
  have := B.step
  have := B.jl
  have hv : h=v := by omega
  have qb := S.first113 B hv
  have uy := S.usesDiff f.hj (show 0<l-j-1 by omega)
  simp only [Uses,zeroMult] at uy
  have by0 : S.Uses (q+b) y := S.via (S.add (S.add
    (S.mult_mem f.hi.1 (k-i-d)) uy) (S.mult_mem f.ha.1 (r+1))) (by omega)
  have hj : 0<j := by
    by_cases sm : j=0
    · have := S.kind113 B
      have qc := B.word
      have dy := S.usesDiff f.hj (show 0<l-j-J by omega)
      simp only [Uses,zeroMult] at dy
      have cy : S.Uses (q+c) y := S.via (S.add (S.add (S.mult_mem f.hx.1 s)
        (S.mult_mem f.hi.1 (k-i-I))) dy) (by omega)
      have yy := S.diffMult f.hj.1 (show 2≤l-j-1 by omega)
      simp only [nextMult,zeroMult] at yy
      exact ((S.commonY113 B.toLevel113 by0 cy).2.1 (S.via (S.add (S.add
        (S.mult_mem f.hi.1 (k-i-d)) yy) (S.mult_mem f.ha.1 (r+1))) (by omega))).elim
    omega
  have dy := S.usesDiff f.hj hj
  simp only [Uses,zeroMult] at dy
  have := B.pa
  exact ⟨hv,hj,S.via (S.add (S.add (S.mult_mem f.hi.1 i) dy)
    (S.mult_mem f.hk.1 h)) (by omega),by0⟩

theorem rightWord113 (B : S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s) (md : m<d) :
    ∃ u z, p+y=mult x u+mult c z ∧ z<v ∧ i<u := by
  have f := B.f
  have := B.dm
  have := B.ik
  have := B.jl
  have := B.sum
  obtain ⟨hv,hj,ay,by0⟩ := S.right113 B md
  obtain ⟨_,_,_,_,_,_,A⟩ := S.block113 (S.flip113 B.toLevel113)
  obtain ⟨_,_,qa,_⟩ := S.right113 A md
  obtain ⟨u,z,eq⟩ := S.extractik_ f.toFrame (B.hp.1.1.2 _ f.hj.1 f.hj.2.1)
    (S.rev111 A.sum qa) (S.rev111 A.sum by0) (S.noLoop B.hp.1.1 _)
  simp [word5] at eq
  have pa := B.pa
  rw [hv] at pa
  have z0 : z<v := by
    by_cases le : v≤z
    · have use : S.Touch108 a x y i (j+1) := by
        unfold Touch108
        rw [nextMult]
        exact S.via (S.add (S.mult_mem f.hi.1 u) (S.diffMult f.hk.1 le)) (by omega)
      by_cases ix : 0<i
      · have := (S.flatIff108 f B.fl ix (by omega)).mp use
        omega
      simp only [Touch108,show i=0 by omega,zeroMult,Int.zero_add] at use
      have := S.shortSingle f.ycrit (show j+1<l+1 by omega) a f.ha use
      have nd := f.nd
      simp at nd
      omega
    omega
  refine ⟨u,z,eq,z0,?_⟩
  by_cases le : u≤i
  · have := S.atomOnly f.ha y f.hj (S.via (S.add (S.add
      (S.diffMult f.hi.1 le) (S.mult_mem f.hj.1 j))
      (S.diffMult f.hk.1 (Nat.le_of_lt z0))) (by omega))
    have nd := f.nd
    simp at nd
    omega
  omega

end P20.NS
