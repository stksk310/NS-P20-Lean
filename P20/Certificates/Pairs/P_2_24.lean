module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_2_24_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 2] (some (4, 3, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 2] (some (3, 0, 0)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 15 [0, 2] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 16 [0, 4] (some (2, 1, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [17]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 12 [0, 6] (some (3, 1, 1)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 66, [[]]⟩],
    .signedAdd 4 [0, 7] (some (0, 4, 1)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 16 [0, 7] (some (4, 3, 1)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 4, 66, [[]]⟩],
    .signedAdd 22 [0, 7] (some (0, 2, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedEnd 12 [0, 8] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [9, 13]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_2_24_0 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 24 default).2.2
    E_2_24_0.1 false (samePerms.contains E_2_24_0.1) E_2_24_0.2.1 E_2_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_24_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 13 [0, 2] (some (3, 0, 0)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 15 [0, 2] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 15 [0, 2] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_2_24_1 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 24 default).2.2
    E_2_24_1.1 false (samePerms.contains E_2_24_1.1) E_2_24_1.2.1 E_2_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_24_2 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [11, 9]])
theorem V_2_24_2 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 24 default).2.2
    E_2_24_2.1 false (samePerms.contains E_2_24_2.1) E_2_24_2.2.1 E_2_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_2_24 : List PEnt := [E_2_24_0, E_2_24_1, E_2_24_2]

theorem C_2_24_cov : covB (survO.getD 2 default).1 (survO.getD 24 default).1 (survO.getD 2 default).2.2 (survO.getD 24 default).2.2 C_2_24 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_2_24_valid : ValidP (survO.getD 2 default).2.2 (survO.getD 24 default).2.2 C_2_24 := by
  intro c hc
  simp only [C_2_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact V_2_24_0
  · exact V_2_24_1
  · exact V_2_24_2

end P20.E138
