module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_9_25_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (0, 1, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 4 [0, 1] none 3 3 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 13 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem V_9_25_0 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 25 default).2.2
    E_9_25_0.1 false (samePerms.contains E_9_25_0.1) E_9_25_0.2.1 E_9_25_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_25_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 1, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 4 [0, 1] none 3 3 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (2, 3, 0)) 3 7 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 15 [0, 1] (some (2, 4, 0)) 3 7 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 13 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem V_9_25_1 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 25 default).2.2
    E_9_25_1.1 false (samePerms.contains E_9_25_1.1) E_9_25_1.2.1 E_9_25_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_25_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [17, 15]])
theorem V_9_25_2 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 25 default).2.2
    E_9_25_2.1 false (samePerms.contains E_9_25_2.1) E_9_25_2.2.1 E_9_25_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_25_3 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [17, 15]])
theorem V_9_25_3 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 25 default).2.2
    E_9_25_3.1 false (samePerms.contains E_9_25_3.1) E_9_25_3.2.1 E_9_25_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_25_4 : PEnt := ([2, 4, 1, 3, 0], none,
  [.cycle 0 1 [17, 15]])
theorem V_9_25_4 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 25 default).2.2
    E_9_25_4.1 false (samePerms.contains E_9_25_4.1) E_9_25_4.2.1 E_9_25_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_25_5 : PEnt := ([3, 4, 0, 1, 2], none,
  [.cycle 1 1 [17, 15]])
theorem V_9_25_5 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 25 default).2.2
    E_9_25_5.1 false (samePerms.contains E_9_25_5.1) E_9_25_5.2.1 E_9_25_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_25_6 : PEnt := ([3, 4, 0, 2, 1], none,
  [.cycle 1 1 [17, 15]])
theorem V_9_25_6 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 25 default).2.2
    E_9_25_6.1 false (samePerms.contains E_9_25_6.1) E_9_25_6.2.1 E_9_25_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_25_7 : PEnt := ([3, 4, 1, 2, 0], none,
  [.cycle 0 1 [16, 14]])
theorem V_9_25_7 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 25 default).2.2
    E_9_25_7.1 false (samePerms.contains E_9_25_7.1) E_9_25_7.2.1 E_9_25_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_25_8 : PEnt := ([4, 3, 0, 1, 2], none,
  [.cycle 1 1 [17, 15]])
theorem V_9_25_8 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 25 default).2.2
    E_9_25_8.1 false (samePerms.contains E_9_25_8.1) E_9_25_8.2.1 E_9_25_8.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_25_9 : PEnt := ([4, 3, 0, 2, 1], none,
  [.cycle 1 1 [17, 15]])
theorem V_9_25_9 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 25 default).2.2
    E_9_25_9.1 false (samePerms.contains E_9_25_9.1) E_9_25_9.2.1 E_9_25_9.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_25_10 : PEnt := ([4, 3, 1, 0, 2], none,
  [.cycle 0 1 [16, 14]])
theorem V_9_25_10 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 25 default).2.2
    E_9_25_10.1 false (samePerms.contains E_9_25_10.1) E_9_25_10.2.1 E_9_25_10.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_9_25 : List PEnt := [E_9_25_0, E_9_25_1, E_9_25_2, E_9_25_3, E_9_25_4, E_9_25_5, E_9_25_6, E_9_25_7, E_9_25_8, E_9_25_9, E_9_25_10]

theorem C_9_25_cov : covB (survO.getD 9 default).1 (survO.getD 25 default).1 (survO.getD 9 default).2.2 (survO.getD 25 default).2.2 C_9_25 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_9_25_valid : ValidP (survO.getD 9 default).2.2 (survO.getD 25 default).2.2 C_9_25 := by
  intro c hc
  simp only [C_9_25, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact V_9_25_0
  · exact V_9_25_1
  · exact V_9_25_2
  · exact V_9_25_3
  · exact V_9_25_4
  · exact V_9_25_5
  · exact V_9_25_6
  · exact V_9_25_7
  · exact V_9_25_8
  · exact V_9_25_9
  · exact V_9_25_10

end P20.E138
