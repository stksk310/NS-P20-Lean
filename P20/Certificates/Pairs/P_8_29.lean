module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_8_29_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (0, 1, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 4 [0, 1] none 3 3 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 13 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem V_8_29_0 : checkPairCase (survO.getD 8 default).2.2 (survO.getD 29 default).2.2
    E_8_29_0.1 false (samePerms.contains E_8_29_0.1) E_8_29_0.2.1 E_8_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_8_29_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 1, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 4 [0, 1] none 3 3 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 13 [0, 3] (some (3, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem V_8_29_1 : checkPairCase (survO.getD 8 default).2.2 (survO.getD 29 default).2.2
    E_8_29_1.1 false (samePerms.contains E_8_29_1.1) E_8_29_1.2.1 E_8_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_8_29_2 : PEnt := ([1, 2, 3, 4, 0], none,
  [.cycle 0 1 [19, 17]])
theorem V_8_29_2 : checkPairCase (survO.getD 8 default).2.2 (survO.getD 29 default).2.2
    E_8_29_2.1 false (samePerms.contains E_8_29_2.1) E_8_29_2.2.1 E_8_29_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_8_29_3 : PEnt := ([1, 3, 0, 4, 2], none,
  [.cycle 1 1 [19, 17]])
theorem V_8_29_3 : checkPairCase (survO.getD 8 default).2.2 (survO.getD 29 default).2.2
    E_8_29_3.1 false (samePerms.contains E_8_29_3.1) E_8_29_3.2.1 E_8_29_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_8_29_4 : PEnt := ([1, 3, 2, 4, 0], none,
  [.cycle 0 1 [20, 18]])
theorem V_8_29_4 : checkPairCase (survO.getD 8 default).2.2 (survO.getD 29 default).2.2
    E_8_29_4.1 false (samePerms.contains E_8_29_4.1) E_8_29_4.2.1 E_8_29_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_8_29_5 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [19, 17]])
theorem V_8_29_5 : checkPairCase (survO.getD 8 default).2.2 (survO.getD 29 default).2.2
    E_8_29_5.1 false (samePerms.contains E_8_29_5.1) E_8_29_5.2.1 E_8_29_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_8_29_6 : PEnt := ([2, 4, 1, 3, 0], none,
  [.cycle 0 1 [18, 16]])
theorem V_8_29_6 : checkPairCase (survO.getD 8 default).2.2 (survO.getD 29 default).2.2
    E_8_29_6.1 false (samePerms.contains E_8_29_6.1) E_8_29_6.2.1 E_8_29_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_8_29_7 : PEnt := ([3, 4, 1, 2, 0], none,
  [.cycle 0 1 [11, 9]])
theorem V_8_29_7 : checkPairCase (survO.getD 8 default).2.2 (survO.getD 29 default).2.2
    E_8_29_7.1 false (samePerms.contains E_8_29_7.1) E_8_29_7.2.1 E_8_29_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_8_29 : List PEnt := [E_8_29_0, E_8_29_1, E_8_29_2, E_8_29_3, E_8_29_4, E_8_29_5, E_8_29_6, E_8_29_7]

theorem C_8_29_cov : covB (survO.getD 8 default).1 (survO.getD 29 default).1 (survO.getD 8 default).2.2 (survO.getD 29 default).2.2 C_8_29 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_8_29_valid : ValidP (survO.getD 8 default).2.2 (survO.getD 29 default).2.2 C_8_29 := by
  intro c hc
  simp only [C_8_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact V_8_29_0
  · exact V_8_29_1
  · exact V_8_29_2
  · exact V_8_29_3
  · exact V_8_29_4
  · exact V_8_29_5
  · exact V_8_29_6
  · exact V_8_29_7

end P20.E138
