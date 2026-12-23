module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_19_29_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] none 4 3 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 4] (some (4, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_19_29_0 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 29 default).2.2
    E_19_29_0.1 false (samePerms.contains E_19_29_0.1) E_19_29_0.2.1 E_19_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_29_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] none 4 3 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 4] (some (4, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_19_29_1 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 29 default).2.2
    E_19_29_1.1 false (samePerms.contains E_19_29_1.1) E_19_29_1.2.1 E_19_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_29_2 : PEnt := ([1, 2, 4, 3, 0], none,
  [.cycle 0 1 [19, 17]])
theorem V_19_29_2 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 29 default).2.2
    E_19_29_2.1 false (samePerms.contains E_19_29_2.1) E_19_29_2.2.1 E_19_29_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_29_3 : PEnt := ([1, 4, 0, 3, 2], none,
  [.cycle 1 1 [17, 15]])
theorem V_19_29_3 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 29 default).2.2
    E_19_29_3.1 false (samePerms.contains E_19_29_3.1) E_19_29_3.2.1 E_19_29_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_29_4 : PEnt := ([1, 4, 2, 3, 0], none,
  [.cycle 0 1 [17, 15]])
theorem V_19_29_4 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 29 default).2.2
    E_19_29_4.1 false (samePerms.contains E_19_29_4.1) E_19_29_4.2.1 E_19_29_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_29_5 : PEnt := ([2, 3, 1, 4, 0], none,
  [.cycle 0 1 [19, 17]])
theorem V_19_29_5 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 29 default).2.2
    E_19_29_5.1 false (samePerms.contains E_19_29_5.1) E_19_29_5.2.1 E_19_29_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_29_6 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [15, 13]])
theorem V_19_29_6 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 29 default).2.2
    E_19_29_6.1 false (samePerms.contains E_19_29_6.1) E_19_29_6.2.1 E_19_29_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_29_7 : PEnt := ([4, 3, 1, 2, 0], none,
  [.cycle 0 1 [15, 13]])
theorem V_19_29_7 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 29 default).2.2
    E_19_29_7.1 false (samePerms.contains E_19_29_7.1) E_19_29_7.2.1 E_19_29_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_19_29 : List PEnt := [E_19_29_0, E_19_29_1, E_19_29_2, E_19_29_3, E_19_29_4, E_19_29_5, E_19_29_6, E_19_29_7]

theorem C_19_29_cov : covB (survO.getD 19 default).1 (survO.getD 29 default).1 (survO.getD 19 default).2.2 (survO.getD 29 default).2.2 C_19_29 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_19_29_valid : ValidP (survO.getD 19 default).2.2 (survO.getD 29 default).2.2 C_19_29 := by
  intro c hc
  simp only [C_19_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact V_19_29_0
  · exact V_19_29_1
  · exact V_19_29_2
  · exact V_19_29_3
  · exact V_19_29_4
  · exact V_19_29_5
  · exact V_19_29_6
  · exact V_19_29_7

end P20.E138
