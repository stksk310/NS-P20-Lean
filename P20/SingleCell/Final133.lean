module

public import P20.SingleCell.Real133
public import P20.SingleCell.Perm123
public import P20.Certificates.SingleCell.C0
public import P20.Certificates.SingleCell.C1
public import P20.Certificates.SingleCell.C2
public import P20.Certificates.SingleCell.C3
public import P20.Certificates.SingleCell.C4
public import P20.Certificates.SingleCell.C5
public import P20.Certificates.SingleCell.C6
public import P20.Certificates.SingleCell.C7
public import P20.Certificates.SingleCell.C8
public import P20.Certificates.SingleCell.C9
public import P20.Certificates.SingleCell.C10
public import P20.Certificates.SingleCell.C11
public import P20.Certificates.SingleCell.C12
public import P20.Certificates.SingleCell.C13
public import P20.Certificates.SingleCell.C14
public import P20.Certificates.SingleCell.C15
public import P20.Certificates.SingleCell.C16
public import P20.Certificates.SingleCell.C17
public import P20.Certificates.SingleCell.C18
public import P20.Certificates.SingleCell.C19
public import P20.Certificates.SingleCell.C20
public import P20.Certificates.SingleCell.C21
public import P20.Certificates.SingleCell.C22
public import P20.Certificates.SingleCell.C23
public import P20.Certificates.SingleCell.C24
public import P20.Certificates.SingleCell.C25
public import P20.Certificates.SingleCell.C26
public import P20.Certificates.SingleCell.C27
public import P20.Certificates.SingleCell.C28
public import P20.Certificates.SingleCell.C29
public import P20.Certificates.SingleCell.C30
public import P20.Certificates.SingleCell.C31
public import P20.Certificates.SingleCell.C32
public import P20.Certificates.SingleCell.C33
public import P20.Certificates.SingleCell.C34
public import P20.Certificates.SingleCell.C35
public import P20.Certificates.SingleCell.C36
public import P20.Certificates.SingleCell.C37
public import P20.Certificates.SingleCell.C38
public import P20.Certificates.SingleCell.C39
public import P20.Certificates.SingleCell.C40
public import P20.Certificates.SingleCell.C41
public import P20.Certificates.SingleCell.C42
public import P20.Certificates.SingleCell.C43
public import P20.Certificates.SingleCell.C44
public import P20.Certificates.SingleCell.C45
public import P20.Certificates.SingleCell.C46
public import P20.Certificates.SingleCell.C47
public import P20.Certificates.SingleCell.C48
public import P20.Certificates.SingleCell.C49
public import P20.Certificates.SingleCell.C50
public import P20.Certificates.SingleCell.C51
public import P20.Certificates.SingleCell.C52
public import P20.Certificates.SingleCell.C53
public import P20.Certificates.SingleCell.C54
public import P20.Certificates.SingleCell.C55
public import P20.Certificates.SingleCell.C56
public import P20.Certificates.SingleCell.C57
public import P20.Certificates.SingleCell.C58
public import P20.Certificates.SingleCell.C59
public import P20.Certificates.SingleCell.C60
public import P20.Certificates.SingleCell.C61
public import P20.Certificates.SingleCell.C62
public import P20.Certificates.SingleCell.C63
public import P20.Certificates.SingleCell.C64
public import P20.Certificates.SingleCell.C65
public import P20.Certificates.SingleCell.C66
public import P20.Certificates.SingleCell.C67
public import P20.Certificates.SingleCell.C68
public import P20.Certificates.SingleCell.C69
public import P20.Certificates.SingleCell.C70
public import P20.Certificates.SingleCell.C71
public import P20.Certificates.SingleCell.C72
public import P20.Certificates.SingleCell.C73
public import P20.Certificates.SingleCell.C74
public import P20.Certificates.SingleCell.C75
public import P20.Certificates.SingleCell.C76
public import P20.Certificates.SingleCell.C77
public import P20.Certificates.SingleCell.C78
public import P20.Certificates.SingleCell.C79
public import P20.Certificates.SingleCell.C80
public import P20.Certificates.SingleCell.C81
public import P20.Certificates.SingleCell.C82
public import P20.Certificates.SingleCell.C83
public import P20.Certificates.SingleCell.C84
public import P20.Certificates.SingleCell.C85
public import P20.Certificates.SingleCell.C86
public import P20.Certificates.SingleCell.C87
public import P20.Certificates.SingleCell.C88
public import P20.Certificates.SingleCell.C89
public import P20.Certificates.SingleCell.C90
public import P20.Certificates.SingleCell.C91
public import P20.Certificates.SingleCell.C92
public import P20.Certificates.SingleCell.C93
public import P20.Certificates.SingleCell.C94
public import P20.Certificates.SingleCell.C95
public import P20.Certificates.SingleCell.C96
public import P20.Certificates.SingleCell.C97
public import P20.Certificates.SingleCell.C98
public import P20.Certificates.SingleCell.C99
public import P20.Certificates.SingleCell.C100
public import P20.Certificates.SingleCell.C101
public import P20.Certificates.SingleCell.C102
public import P20.Certificates.SingleCell.C103

@[expose] public section

/-! E88 global in Lean through the E131P chain certificates (coefficient bounds A′, X1, PW1 and
non-branching reflection chains). Same statements as E123A `Final123` (`residL`, `e88`), so a
downstream module can import `Final133` in place of `Final123`. -/
namespace P20.Chk
open P20 P20.NS

def certL133 : List (List Cert133) := [C0.K, C1.K, C2.K, C3.K, C4.K, C5.K, C6.K, C7.K, C8.K, C9.K, C10.K, C11.K, C12.K, C13.K, C14.K, C15.K, C16.K, C17.K, C18.K, C19.K, C20.K, C21.K, C22.K, C23.K, C24.K, C25.K, C26.K, C27.K, C28.K, C29.K, C30.K, C31.K, C32.K, C33.K, C34.K, C35.K, C36.K, C37.K, C38.K, C39.K, C40.K, C41.K, C42.K, C43.K, C44.K, C45.K, C46.K, C47.K, C48.K, C49.K, C50.K, C51.K, C52.K, C53.K, C54.K, C55.K, C56.K, C57.K, C58.K, C59.K, C60.K, C61.K, C62.K, C63.K, C64.K, C65.K, C66.K, C67.K, C68.K, C69.K, C70.K, C71.K, C72.K, C73.K, C74.K, C75.K, C76.K, C77.K, C78.K, C79.K, C80.K, C81.K, C82.K, C83.K, C84.K, C85.K, C86.K, C87.K, C88.K, C89.K, C90.K, C91.K, C92.K, C93.K, C94.K, C95.K, C96.K, C97.K, C98.K, C99.K, C100.K, C101.K, C102.K, C103.K]
def residL : List (List (List (List (List Nat)))) := [C0.R, C1.R, C2.R, C3.R, C4.R, C5.R, C6.R, C7.R, C8.R, C9.R, C10.R, C11.R, C12.R, C13.R, C14.R, C15.R, C16.R, C17.R, C18.R, C19.R, C20.R, C21.R, C22.R, C23.R, C24.R, C25.R, C26.R, C27.R, C28.R, C29.R, C30.R, C31.R, C32.R, C33.R, C34.R, C35.R, C36.R, C37.R, C38.R, C39.R, C40.R, C41.R, C42.R, C43.R, C44.R, C45.R, C46.R, C47.R, C48.R, C49.R, C50.R, C51.R, C52.R, C53.R, C54.R, C55.R, C56.R, C57.R, C58.R, C59.R, C60.R, C61.R, C62.R, C63.R, C64.R, C65.R, C66.R, C67.R, C68.R, C69.R, C70.R, C71.R, C72.R, C73.R, C74.R, C75.R, C76.R, C77.R, C78.R, C79.R, C80.R, C81.R, C82.R, C83.R, C84.R, C85.R, C86.R, C87.R, C88.R, C89.R, C90.R, C91.R, C92.R, C93.R, C94.R, C95.R, C96.R, C97.R, C98.R, C99.R, C100.R, C101.R, C102.R, C103.R]
theorem allOK133 : ∀ t, t < 104 → tableOK133 (normTabs.getD t []) (certL133.getD t []) (residL.getD t []) = true
  | 0, _ => C0.ok
  | 1, _ => C1.ok
  | 2, _ => C2.ok
  | 3, _ => C3.ok
  | 4, _ => C4.ok
  | 5, _ => C5.ok
  | 6, _ => C6.ok
  | 7, _ => C7.ok
  | 8, _ => C8.ok
  | 9, _ => C9.ok
  | 10, _ => C10.ok
  | 11, _ => C11.ok
  | 12, _ => C12.ok
  | 13, _ => C13.ok
  | 14, _ => C14.ok
  | 15, _ => C15.ok
  | 16, _ => C16.ok
  | 17, _ => C17.ok
  | 18, _ => C18.ok
  | 19, _ => C19.ok
  | 20, _ => C20.ok
  | 21, _ => C21.ok
  | 22, _ => C22.ok
  | 23, _ => C23.ok
  | 24, _ => C24.ok
  | 25, _ => C25.ok
  | 26, _ => C26.ok
  | 27, _ => C27.ok
  | 28, _ => C28.ok
  | 29, _ => C29.ok
  | 30, _ => C30.ok
  | 31, _ => C31.ok
  | 32, _ => C32.ok
  | 33, _ => C33.ok
  | 34, _ => C34.ok
  | 35, _ => C35.ok
  | 36, _ => C36.ok
  | 37, _ => C37.ok
  | 38, _ => C38.ok
  | 39, _ => C39.ok
  | 40, _ => C40.ok
  | 41, _ => C41.ok
  | 42, _ => C42.ok
  | 43, _ => C43.ok
  | 44, _ => C44.ok
  | 45, _ => C45.ok
  | 46, _ => C46.ok
  | 47, _ => C47.ok
  | 48, _ => C48.ok
  | 49, _ => C49.ok
  | 50, _ => C50.ok
  | 51, _ => C51.ok
  | 52, _ => C52.ok
  | 53, _ => C53.ok
  | 54, _ => C54.ok
  | 55, _ => C55.ok
  | 56, _ => C56.ok
  | 57, _ => C57.ok
  | 58, _ => C58.ok
  | 59, _ => C59.ok
  | 60, _ => C60.ok
  | 61, _ => C61.ok
  | 62, _ => C62.ok
  | 63, _ => C63.ok
  | 64, _ => C64.ok
  | 65, _ => C65.ok
  | 66, _ => C66.ok
  | 67, _ => C67.ok
  | 68, _ => C68.ok
  | 69, _ => C69.ok
  | 70, _ => C70.ok
  | 71, _ => C71.ok
  | 72, _ => C72.ok
  | 73, _ => C73.ok
  | 74, _ => C74.ok
  | 75, _ => C75.ok
  | 76, _ => C76.ok
  | 77, _ => C77.ok
  | 78, _ => C78.ok
  | 79, _ => C79.ok
  | 80, _ => C80.ok
  | 81, _ => C81.ok
  | 82, _ => C82.ok
  | 83, _ => C83.ok
  | 84, _ => C84.ok
  | 85, _ => C85.ok
  | 86, _ => C86.ok
  | 87, _ => C87.ok
  | 88, _ => C88.ok
  | 89, _ => C89.ok
  | 90, _ => C90.ok
  | 91, _ => C91.ok
  | 92, _ => C92.ok
  | 93, _ => C93.ok
  | 94, _ => C94.ok
  | 95, _ => C95.ok
  | 96, _ => C96.ok
  | 97, _ => C97.ok
  | 98, _ => C98.ok
  | 99, _ => C99.ok
  | 100, _ => C100.ok
  | 101, _ => C101.ok
  | 102, _ => C102.ok
  | 103, _ => C103.ok
  | n + 104, h => absurd h (by omega)

variable {S : NS} {a x i j k p : Int}

theorem e88 (C : Cell88 S a x i j k p) :
    ∃ i' j' k' t, Cell88 S a x i' j' k' p ∧ t < 104 ∧
      tabOf S a x i' j' k' p (S.F - p) = normTabs.getD t [] ∧
      ∃ sel, sel ∈ residL.getD t [] ∧ sel ∈ selsOf (normTabs.getD t []) ∧ validSel sel = true ∧
        ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i' j' k') p (S.F - p) r sw cs ∧
          (r = 0 → ∀ c ∈ cs, 2 ≤ c) := by
  have g := genAll_good _ (tabIn C)
  unfold goodTab at g
  rw [List.any_eq_true] at g
  obtain ⟨π, hπ, hc⟩ := g
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 6 ∧ perms.getD n [] = π := by
    simp only [perms, List.mem_cons, List.mem_nil_iff, or_false] at hπ
    rcases hπ with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
  obtain ⟨i', j', k', C', ht⟩ := permCell C n hn
  rw [List.contains_iff_mem, List.mem_iff_getElem] at hc
  obtain ⟨t, htl, hteq⟩ := hc
  have tl : t < 104 := by simpa [normTabs] using htl
  have tg : normTabs.getD t [] = tabOf S a x i' j' k' p (S.F - p) := by
    rw [ht, ← hteq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl]; rfl
  have h3 : ∀ r, r < 10 → cntT (U5 S a x i' j' k' (rv p (S.F - p) a x i' j' k' r)) ≤ 3 := by
    intro r hr
    rw [← tabOf_get S p (S.F - p) r hr, ← tg]
    have := normLe3
    rw [List.all_eq_true] at this
    have := this (normTabs.getD t []) (getD_mem [] normTabs t htl)
    rw [List.all_eq_true] at this
    have hl : r < (normTabs.getD t []).length := by
      rw [tg]; simp [tabOf]; omega
    have := this ((normTabs.getD t []).getD r []) (getD_mem [] _ r hl)
    simpa using this
  obtain ⟨sel, hs, hv, hr, spec⟩ := realSel133 C' h3
  refine ⟨i', j', k', t, C', tl, tg.symm, sel, ?_, by rw [tg]; exact hs, hv, hr⟩
  have fr := C'.fr
  exact tableOK133_sound (atomF a x i' j' k') S.mem S.zero (fun _ _ => S.add) p (S.F - p)
    C.hp.1.1 (cell_q C).1.1 (by rw [show p + (S.F - p) = S.F by omega]; exact S.gap)
    (fun c hc => (atomF_atom S fr c hc).1) _ (by rw [tg]; exact tabForb (S := S) (a := a) (x := x) (i := i') (j := j') (k := k') (p := p))
    _ _ (allOK133 t tl) sel (by rw [tg]; exact hs) hv hr (by rw [tg]; exact boundSem133 C' sel spec)

end P20.Chk
