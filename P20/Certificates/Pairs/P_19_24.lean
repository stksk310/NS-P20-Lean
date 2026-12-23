module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_19_24_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] none 4 3 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 10 [0, 1] (some (2, 1, 0)) 3 7 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 14 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 3] (some (2, 1, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [15]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedEnd 13 [0, 4] (some (4, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_19_24_0 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 24 default).2.2
    E_19_24_0.1 false (samePerms.contains E_19_24_0.1) E_19_24_0.2.1 E_19_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_24_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] none 4 3 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (2, 1, 0)) 3 7 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (2, 4, 0)) 3 8 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 13 [0, 4] (some (4, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_19_24_1 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 24 default).2.2
    E_19_24_1.1 false (samePerms.contains E_19_24_1.1) E_19_24_1.2.1 E_19_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_24_2 : PEnt := ([2, 3, 1, 4, 0], none,
  [.cycle 0 1 [12, 10]])
theorem V_19_24_2 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 24 default).2.2
    E_19_24_2.1 false (samePerms.contains E_19_24_2.1) E_19_24_2.2.1 E_19_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_24_3 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [11, 9]])
theorem V_19_24_3 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 24 default).2.2
    E_19_24_3.1 false (samePerms.contains E_19_24_3.1) E_19_24_3.2.1 E_19_24_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_24_4 : PEnt := ([3, 4, 1, 0, 2], none,
  [.cycle 0 1 [13, 11]])
theorem V_19_24_4 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 24 default).2.2
    E_19_24_4.1 false (samePerms.contains E_19_24_4.1) E_19_24_4.2.1 E_19_24_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_19_24_5 : PEnt := ([4, 3, 1, 2, 0], none,
  [.cycle 0 1 [13, 11]])
theorem V_19_24_5 : checkPairCase (survO.getD 19 default).2.2 (survO.getD 24 default).2.2
    E_19_24_5.1 false (samePerms.contains E_19_24_5.1) E_19_24_5.2.1 E_19_24_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_19_24 : List PEnt := [E_19_24_0, E_19_24_1, E_19_24_2, E_19_24_3, E_19_24_4, E_19_24_5]

theorem C_19_24_cov : covB (survO.getD 19 default).1 (survO.getD 24 default).1 (survO.getD 19 default).2.2 (survO.getD 24 default).2.2 C_19_24 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_19_24_valid : ValidP (survO.getD 19 default).2.2 (survO.getD 24 default).2.2 C_19_24 := by
  intro c hc
  simp only [C_19_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact V_19_24_0
  · exact V_19_24_1
  · exact V_19_24_2
  · exact V_19_24_3
  · exact V_19_24_4
  · exact V_19_24_5

end P20.E138
