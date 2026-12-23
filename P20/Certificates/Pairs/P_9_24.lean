module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_9_24_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (0, 1, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 4 [0, 1] none 3 3 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem V_9_24_0 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 24 default).2.2
    E_9_24_0.1 false (samePerms.contains E_9_24_0.1) E_9_24_0.2.1 E_9_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_24_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 1, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 4 [0, 1] none 3 3 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 3, 0)) 3 7 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 4, 0)) 3 7 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem V_9_24_1 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 24 default).2.2
    E_9_24_1.1 false (samePerms.contains E_9_24_1.1) E_9_24_1.2.1 E_9_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_24_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [13, 11]])
theorem V_9_24_2 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 24 default).2.2
    E_9_24_2.1 false (samePerms.contains E_9_24_2.1) E_9_24_2.2.1 E_9_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_24_3 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [13, 11]])
theorem V_9_24_3 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 24 default).2.2
    E_9_24_3.1 false (samePerms.contains E_9_24_3.1) E_9_24_3.2.1 E_9_24_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_24_4 : PEnt := ([2, 4, 1, 3, 0], none,
  [.cycle 0 1 [13, 11]])
theorem V_9_24_4 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 24 default).2.2
    E_9_24_4.1 false (samePerms.contains E_9_24_4.1) E_9_24_4.2.1 E_9_24_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_24_5 : PEnt := ([3, 4, 0, 1, 2], none,
  [.cycle 1 1 [13, 11]])
theorem V_9_24_5 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 24 default).2.2
    E_9_24_5.1 false (samePerms.contains E_9_24_5.1) E_9_24_5.2.1 E_9_24_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_24_6 : PEnt := ([3, 4, 0, 2, 1], none,
  [.cycle 1 1 [13, 11]])
theorem V_9_24_6 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 24 default).2.2
    E_9_24_6.1 false (samePerms.contains E_9_24_6.1) E_9_24_6.2.1 E_9_24_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_24_7 : PEnt := ([3, 4, 1, 2, 0], none,
  [.cycle 0 1 [12, 10]])
theorem V_9_24_7 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 24 default).2.2
    E_9_24_7.1 false (samePerms.contains E_9_24_7.1) E_9_24_7.2.1 E_9_24_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_24_8 : PEnt := ([4, 3, 0, 1, 2], none,
  [.cycle 1 1 [13, 11]])
theorem V_9_24_8 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 24 default).2.2
    E_9_24_8.1 false (samePerms.contains E_9_24_8.1) E_9_24_8.2.1 E_9_24_8.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_24_9 : PEnt := ([4, 3, 0, 2, 1], none,
  [.cycle 1 1 [13, 11]])
theorem V_9_24_9 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 24 default).2.2
    E_9_24_9.1 false (samePerms.contains E_9_24_9.1) E_9_24_9.2.1 E_9_24_9.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_9_24_10 : PEnt := ([4, 3, 1, 0, 2], none,
  [.cycle 0 1 [12, 10]])
theorem V_9_24_10 : checkPairCase (survO.getD 9 default).2.2 (survO.getD 24 default).2.2
    E_9_24_10.1 false (samePerms.contains E_9_24_10.1) E_9_24_10.2.1 E_9_24_10.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_9_24 : List PEnt := [E_9_24_0, E_9_24_1, E_9_24_2, E_9_24_3, E_9_24_4, E_9_24_5, E_9_24_6, E_9_24_7, E_9_24_8, E_9_24_9, E_9_24_10]

theorem C_9_24_cov : covB (survO.getD 9 default).1 (survO.getD 24 default).1 (survO.getD 9 default).2.2 (survO.getD 24 default).2.2 C_9_24 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_9_24_valid : ValidP (survO.getD 9 default).2.2 (survO.getD 24 default).2.2 C_9_24 := by
  intro c hc
  simp only [C_9_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact V_9_24_0
  · exact V_9_24_1
  · exact V_9_24_2
  · exact V_9_24_3
  · exact V_9_24_4
  · exact V_9_24_5
  · exact V_9_24_6
  · exact V_9_24_7
  · exact V_9_24_8
  · exact V_9_24_9
  · exact V_9_24_10

end P20.E138
