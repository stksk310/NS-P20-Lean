module

public import P20.TwoColour.Disp134
public import P20.Certificates.Index.MidAllE134
public import P20.SingleCell.Twice123

@[expose] public section

/-! E139: the midpoint part of E89, exactly as E134 `midSingle134` / `secondMid134`, restated
    here so that the new route does not import E134's non-midpoint certificates (`Two134`). -/
namespace P20.Chk
open P20 P20.NS

variable {S : NS} {l g : List Int}

theorem midSingle139 {p q a x i j k f a2 x2 i2 j2 k2 : Int} {m tb : Nat} {sel : List (List (List Nat))}
    (C1 : S.SingleCell125 l g p q a x i j k m) (C2 : MidCell S a2 x2 i2 j2 k2 f) (htb : tb < 6)
    (tg : tab5 S a2 x2 i2 j2 k2 f = midTabs.getD tb []) (hm : (tb, sel) ∈ M121)
    (hr : ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a2 x2 i2 j2 k2) f f r sw cs ∧
      (r = 0 → ∀ c ∈ cs, 2 ≤ c)) : False := by
  obtain ⟨i1, j1, k1, u, hu, K1, _, E1⟩ := colour134 C1
  have F2 : S.FullAt (atomF a2 x2 i2 j2 k2 1) := ⟨f, a2, C2.cell⟩
  have hx : x2 ≠ x := by
    intro e
    have ce := C2.cell
    rw [e] at ce
    have pq := C1.pq
    have pqNe := C1.pqNe
    have md := C2.mid
    rcases C1.exX.2.2 f a2 ce with h | h <;> omega
  obtain ⟨hp, hA⟩ := permFrames K1.C.fr C2.fr hx
  generalize permOf _ _ = perm at hp hA
  have hk := keepM_of u perm _ _ S.FullAt hA E1 F2
  obtain ⟨n, hn, hpn⟩ := List.mem_iff_getElem.mp hp
  have hpg : P96.getD n [] = perm := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, hpn]; rfl
  have hn96 : n < 96 := by simpa [P96] using hn
  obtain ⟨gr, w, ok⟩ := midAllE134 u hu n hn96 (by rw [hpg]; exact hk)
  rw [hpg] at ok
  have hm' := hm
  rw [mid89_eq] at hm'
  obtain ⟨mi, hmi, hget⟩ := List.mem_iff_getElem.mp hm'
  obtain ⟨e, _, k0, hok, ht, hag⟩ := groupSound u perm gr w ok mi (by rw [mid89_len] at hmi; exact hmi)
  have hg : mid89.getD mi (0, []) = (tb, sel) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmi, hget]; rfl
  rw [hg] at ht hag
  simp only at ht hag
  have K2 : ColourMid128 S a2 x2 i2 j2 k2 f sel e.keep tb :=
    ⟨C2, htb, tg, by rw [tg]; exact mem_M121 _ _ hm, mid89_h0 _ hm', k0, fun r sw _ h => hr r sw h⟩
  have ok2 : midOK (sel89.getD u []) sel e.keep tb perm e.ch = true := by
    unfold midOK rowsM at hok ⊢
    rw [maskD_agree sel e.pat e.keep hag, ← ht] at hok
    exact hok
  exact midFalse K1 K2 perm hp hA e.ch ok2

/-- Same statement as `secondMid128` / `secondMid134` (E123A's obligation `SecondMid123`). -/
theorem secondMid139 : SecondMid123 := by
  intro S l g p q a x i j k m C f mf md one
  obtain ⟨a2, x2, i2, j2, k2, tb, sel, C2, _, htb, tg, hm, hr⟩ := e88midOf C.t C.nc mf md one
  exact midSingle139 C C2 htb tg hm hr

end P20.Chk
