module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_4_9_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (3, 2, 0)) 3 4 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 0, 0)) 3 9 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 3 [0, 2] (some (3, 1, 2)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 66, [[]]⟩],
    .signedAdd 12 [0, 2] (some (2, 0, 0)) 2 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 2] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_4_9_0 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 9 default).2.2
    E_4_9_0.1 false (samePerms.contains E_4_9_0.1) E_4_9_0.2.1 E_4_9_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_9_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (3, 2, 0)) 3 4 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 3 [0, 2] (some (3, 2, 2)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 66, [[]]⟩],
    .signedAdd 12 [0, 2] (some (2, 0, 0)) 2 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 2] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_4_9_1 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 9 default).2.2
    E_4_9_1.1 false (samePerms.contains E_4_9_1.1) E_4_9_1.2.1 E_4_9_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_9_2 : PEnt := ([2, 3, 4, 0, 1], none,
  [.cycle 3 1 [8, 6]])
theorem V_4_9_2 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 9 default).2.2
    E_4_9_2.1 false (samePerms.contains E_4_9_2.1) E_4_9_2.2.1 E_4_9_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_9_3 : PEnt := ([2, 3, 4, 1, 0], none,
  [.cycle 3 1 [8, 6]])
theorem V_4_9_3 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 9 default).2.2
    E_4_9_3.1 false (samePerms.contains E_4_9_3.1) E_4_9_3.2.1 E_4_9_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_9_4 : PEnt := ([2, 4, 0, 1, 3], none,
  [.cycle 4 1 [4, 2]])
theorem V_4_9_4 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 9 default).2.2
    E_4_9_4.1 false (samePerms.contains E_4_9_4.1) E_4_9_4.2.1 E_4_9_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_9_5 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 4 1 [4, 2]])
theorem V_4_9_5 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 9 default).2.2
    E_4_9_5.1 false (samePerms.contains E_4_9_5.1) E_4_9_5.2.1 E_4_9_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_9_6 : PEnt := ([2, 4, 3, 0, 1], none,
  [.cycle 4 1 [4, 2]])
theorem V_4_9_6 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 9 default).2.2
    E_4_9_6.1 false (samePerms.contains E_4_9_6.1) E_4_9_6.2.1 E_4_9_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_9_7 : PEnt := ([2, 4, 3, 1, 0], none,
  [.cycle 4 1 [4, 2]])
theorem V_4_9_7 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 9 default).2.2
    E_4_9_7.1 false (samePerms.contains E_4_9_7.1) E_4_9_7.2.1 E_4_9_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_9_8 : PEnt := ([3, 2, 4, 1, 0], none,
  [.cycle 3 1 [8, 6]])
theorem V_4_9_8 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 9 default).2.2
    E_4_9_8.1 false (samePerms.contains E_4_9_8.1) E_4_9_8.2.1 E_4_9_8.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_9_9 : PEnt := ([4, 2, 0, 3, 1], none,
  [.cycle 4 1 [4, 2]])
theorem V_4_9_9 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 9 default).2.2
    E_4_9_9.1 false (samePerms.contains E_4_9_9.1) E_4_9_9.2.1 E_4_9_9.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_9_10 : PEnt := ([4, 2, 3, 0, 1], none,
  [.cycle 4 1 [4, 2]])
theorem V_4_9_10 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 9 default).2.2
    E_4_9_10.1 false (samePerms.contains E_4_9_10.1) E_4_9_10.2.1 E_4_9_10.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_4_9 : List PEnt := [E_4_9_0, E_4_9_1, E_4_9_2, E_4_9_3, E_4_9_4, E_4_9_5, E_4_9_6, E_4_9_7, E_4_9_8, E_4_9_9, E_4_9_10]

theorem C_4_9_cov : covB (survO.getD 4 default).1 (survO.getD 9 default).1 (survO.getD 4 default).2.2 (survO.getD 9 default).2.2 C_4_9 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_4_9_valid : ValidP (survO.getD 4 default).2.2 (survO.getD 9 default).2.2 C_4_9 := by
  intro c hc
  simp only [C_4_9, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact V_4_9_0
  · exact V_4_9_1
  · exact V_4_9_2
  · exact V_4_9_3
  · exact V_4_9_4
  · exact V_4_9_5
  · exact V_4_9_6
  · exact V_4_9_7
  · exact V_4_9_8
  · exact V_4_9_9
  · exact V_4_9_10

end P20.E138
