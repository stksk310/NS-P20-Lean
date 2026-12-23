module

public import P20.Owned.Own120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p r i j : Int}

/-- E120-I, one ordered pair: exactly one of the two reflected uses, or the difference is a
    proper pseudo-Frobenius number. -/
theorem pairBit120 (t : S.LargeAS l g) (hp : S.P p) (ne : j ≠ i) :
    bit (S.Uses (p+i) j) + bit (S.Uses (S.F-p+j) i) + bit (S.P (p+i-j)) = 1 := by
  by_cases u1 : S.Uses (p+i) j
  · have n2 : ¬ S.Uses (S.F-p+j) i := fun u2 => S.gap (S.via (S.add u1 u2) (by omega))
    have n3 : ¬ S.P (p+i-j) := fun h => h.1.1 u1
    rw [hit u1, miss n2, miss n3]; rfl
  by_cases u2 : S.Uses (S.F-p+j) i
  · have n3 : ¬ S.P (p+i-j) := fun h => by
      have := (S.reflect t.asym h).1.1
      exact this (S.via u2 (by omega))
    rw [miss u1, hit u2, miss n3]; rfl
  have h3 : S.P (p+i-j) := by
    refine ⟨t.asym _ u1 (fun m => u2 (S.via m (by omega))), fun e => u2 ?_⟩
    exact S.via S.zero (by omega)
  rw [miss u1, miss u2, hit h3]; rfl

theorem twoLeNum120 {q : Int → Prop} (nd : g.Nodup) {a b : Int} (ma : a∈g) (mb : b∈g)
    (qa : q a) (qb : q b) (ab : a ≠ b) : 2 ≤ num g q := by
  have e := numExact (l:=g) (d:=[a,b]) (q:=fun x => x=a ∨ x=b) nd (by
    intro z; constructor
    · intro m; simp at m; rcases m with rfl|rfl
      · exact ⟨ma,.inl rfl⟩
      · exact ⟨mb,.inr rfl⟩
    · rintro ⟨_,h⟩; simp; exact h) (by simp [ab])
  have := numMono (l:=g) (q:=fun x => x=a ∨ x=b) (r:=q) (fun x _ h => by
    rcases h with rfl|rfl
    · exact qa
    · exact qb)
  simp at e; omega

/-- A row uses one atom exactly when it is a pure return, and at least two otherwise. -/
theorem rowBit120 (t : S.LargeAS l g) (hr : S.P r) (hi : S.Atom i) :
    S.occ g (r+i) + bit (S.pureReturn r i) = 2 + max 0 (S.occ g (r+i) - 2) := by
  have mem := hr.1.2 i hi.1 hi.2.1
  have pos : 0 < r+i := by have := S.pfPositive hr.1; have := hi.2.1; omega
  by_cases pr : S.pureReturn r i
  · obtain ⟨z,hz,sg⟩ := pr
    have uz := S.atSingle hr.1 hi sg
    have le : S.occ g (r+i) ≤ 1 := numOne t.nd (fun a _ b _ ua ub =>
      by rw [sg a ((t.atoms a).mp ‹_›) ua, sg b ((t.atoms b).mp ‹_›) ub])
    have ge : 0 < S.occ g (r+i) := (numPos t.nd).mpr ⟨z,(t.atoms z).mpr hz,uz⟩
    rw [hit ⟨z,hz,sg⟩]; omega
  · obtain ⟨z,hz,uz⟩ := S.anyUse mem pos
    have ns : ¬ S.Single (r+i) z := fun s => pr ⟨z,hz,s⟩
    have ex : ∃ b, S.Atom b ∧ S.Uses (r+i) b ∧ b ≠ z := by
      apply Classical.byContradiction; intro h
      exact ns (fun b hb ub => Classical.byContradiction (fun bz => h ⟨b,hb,ub,bz⟩))
    obtain ⟨b,hb,ub,bz⟩ := ex
    have := twoLeNum120 (q:=S.Uses (r+i)) t.nd ((t.atoms z).mpr hz) ((t.atoms b).mpr hb) uz ub
      (fun h => bz h.symm)
    unfold occ
    rw [miss pr]; omega

/-- **E120-I (counting identity)**: missing reflected pairs plus support excess equals the
    number of pure-return rows. -/
theorem defect120 (t : S.LargeAS l g) (hp : S.P p) :
    tot g (fun i => num g (fun j => j ≠ i ∧ S.P (p+i-j))) +
      tot g (fun i => max 0 (S.occ g (p+i) - 2) + max 0 (S.occ g (S.F-p+i) - 2)) =
    tot g (fun i => bit (S.pureReturn p i) + bit (S.pureReturn (S.F-p) i)) := by
  have hq := S.reflect t.asym hp
  -- per-row pair sums
  have row : ∀ i∈g, tot g (fun j => bit (S.Uses (p+i) j) + bit (S.Uses (S.F-p+j) i) +
      bit (j ≠ i ∧ S.P (p+i-j))) = 4 := by
    intro i mi
    have c := totEq (l:=g) (w:=fun j => bit (S.Uses (p+i) j) + bit (S.Uses (S.F-p+j) i) +
        bit (j ≠ i ∧ S.P (p+i-j))) (v:=fun j => 1 - bit (j=i)) (by
      intro j _
      try dsimp only
      by_cases d : j = i
      · rw [d, miss (S.noLoop hp.1 i), miss (S.noLoop hq.1 i), miss (fun h => h.1 rfl), hit rfl]
        rfl
      · have e := S.pairBit120 t hp d
        rw [miss d]
        by_cases h : S.P (p+i-j)
        · rw [hit (⟨d,h⟩ : j ≠ i ∧ S.P (p+i-j))]; rw [hit h] at e; omega
        · rw [miss (fun k : j ≠ i ∧ S.P (p+i-j) => h k.2)]; rw [miss h] at e; omega)
    rw [c, totSub, totConst, t.len,
      show tot g (fun j => bit (j=i)) = 1 from (pointIndicator t.nd i).trans (hit mi)]
    decide
  have all := totEq (l:=g) row
  rw [totConst, t.len] at all
  have split : tot g (fun i => tot g (fun j => bit (S.Uses (p+i) j) +
      bit (S.Uses (S.F-p+j) i) + bit (j ≠ i ∧ S.P (p+i-j)))) =
      tot g (fun i => S.occ g (p+i)) + tot g (fun j => S.occ g (S.F-p+j)) +
      tot g (fun i => num g (fun j => j ≠ i ∧ S.P (p+i-j))) := by
    have e1 : tot g (fun i => tot g (fun j => bit (S.Uses (p+i) j) +
        bit (S.Uses (S.F-p+j) i) + bit (j ≠ i ∧ S.P (p+i-j)))) =
        tot g (fun i => tot g (fun j => bit (S.Uses (p+i) j))) +
        tot g (fun i => tot g (fun j => bit (S.Uses (S.F-p+j) i))) +
        tot g (fun i => tot g (fun j => bit (j ≠ i ∧ S.P (p+i-j)))) := by
      rw [← totAdd, ← totAdd]; apply totEq; intro i _; rw [totAdd, totAdd]
    have sw := totSwap g g (fun i j => bit (S.Uses (S.F-p+j) i))
    rw [e1, sw]; rfl
  have rows := totEq (l:=g) (w:=fun i => (S.occ g (p+i) + bit (S.pureReturn p i)) +
      (S.occ g (S.F-p+i) + bit (S.pureReturn (S.F-p) i)))
    (v:=fun i => 4 + (max 0 (S.occ g (p+i) - 2) + max 0 (S.occ g (S.F-p+i) - 2))) (by
      intro i mi
      have hi := (t.atoms i).mp mi
      have a := S.rowBit120 t hp hi
      have b := S.rowBit120 t hq hi
      omega)
  rw [totAdd, totAdd, totAdd, totAdd, totConst, t.len] at rows
  rw [split] at all
  rw [totAdd g (fun i => bit (S.pureReturn p i)) (fun i => bit (S.pureReturn (S.F-p) i)),
    totAdd g (fun i => max 0 (S.occ g (p+i) - 2)) (fun i => max 0 (S.occ g (S.F-p+i) - 2))]
  rw [totAdd g (fun i => max 0 (S.occ g (p+i) - 2)) (fun i => max 0 (S.occ g (S.F-p+i) - 2))] at rows
  omega

theorem numBit120 {q : Int → Prop} (nd : g.Nodup) (u : ∀ a∈g, ∀ b∈g, q a → q b → a=b) :
    num g q = bit (∃ z∈g, q z) := by
  by_cases h : ∃ z∈g, q z
  · obtain ⟨z,mz,qz⟩ := h
    have le := numOne nd u
    have ge : 0 < num g q := (numPos nd).mpr ⟨z,mz,qz⟩
    rw [hit ⟨z,mz,qz⟩]; omega
  · rw [miss h]; exact numZero (fun z mz qz => h ⟨z,mz,qz⟩)

/-- Pure-return rows of one label correspond to the columns holding that label. -/
theorem labelCols120 (t : S.LargeAS l g) (hr : S.P r) :
    tot g (fun i => bit (S.pureReturn r i)) = tot g (fun z => bit (∃ h, S.Entry r h z)) := by
  have rows : ∀ i∈g, bit (S.pureReturn r i) = num g (fun z => S.Entry r i z) := by
    intro i mi
    have hi := (t.atoms i).mp mi
    rw [numBit120 t.nd (fun a ma b mb ea eb => by
      have ua := S.atSingle hr.1 hi ea.2.2
      exact (eb.2.2 a ((t.atoms a).mp ma) ua))]
    congr 1
    apply propext; constructor
    · rintro ⟨z,hz,sg⟩; exact ⟨z,(t.atoms z).mpr hz,hr,hi,sg⟩
    · rintro ⟨z,mz,e⟩; exact ⟨z,(t.atoms z).mp mz,e.2.2⟩
  have cols : ∀ z∈g, num g (fun i => S.Entry r i z) = bit (∃ h, S.Entry r h z) := by
    intro z mz
    have hz := (t.atoms z).mp mz
    rw [numBit120 t.nd (fun a _ b _ ea eb => by have := S.sameColumn hz ea eb; omega)]
    congr 1
    apply propext; constructor
    · rintro ⟨h,_,e⟩; exact ⟨h,e⟩
    · rintro ⟨h,e⟩; exact ⟨h,(t.atoms h).mpr e.2.1,e⟩
  rw [totEq rows]
  unfold num
  rw [totSwap g g (fun i z => bit (S.Entry r i z))]
  exact totEq cols

/-- Pure-return rows of a low colour: one per column, plus one more per column holding both
    labels. -/
theorem colourCols120 (t : S.LargeAS l g) (hp : S.P p) (lo : S.Low p) :
    tot g (fun i => bit (S.pureReturn p i) + bit (S.pureReturn (S.F-p) i)) =
    S.seen g p + num g (fun z => (∃ h, S.Entry p h z) ∧ ∃ h, S.Entry (S.F-p) h z) := by
  have hq := S.reflect t.asym hp
  rw [totAdd, S.labelCols120 t hp, S.labelCols120 t hq, ← totAdd]
  unfold seen num
  rw [← totAdd]
  apply totEq; intro z _
  unfold Counted
  by_cases a : ∃ h, S.Entry p h z <;> by_cases b : ∃ h, S.Entry (S.F-p) h z <;>
    simp [bit, a, b, lo]

/-- **E120-I** for a low colour: missing pairs plus excess equal the number of columns of the
    colour plus the number of columns holding both labels. -/
theorem columns120 (t : S.LargeAS l g) (hp : S.P p) (lo : S.Low p) :
    tot g (fun i => num g (fun j => j ≠ i ∧ S.P (p+i-j))) +
      tot g (fun i => max 0 (S.occ g (p+i) - 2) + max 0 (S.occ g (S.F-p+i) - 2)) =
    S.seen g p + num g (fun z => (∃ h, S.Entry p h z) ∧ ∃ h, S.Entry (S.F-p) h z) := by
  rw [S.defect120 t hp, S.colourCols120 t hp lo]

end
end P20.NS
