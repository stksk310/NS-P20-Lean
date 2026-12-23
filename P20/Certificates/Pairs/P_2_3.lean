module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_2_3_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 13 [0, 2] none 2 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 13 [0, 2] (some (2, 1, 0)) 2 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 4] (some (2, 1, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [2]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 4 [0, 7] (some (0, 4, 1)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 16 [0, 7] (some (4, 3, 1)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [4]]⟩, ⟨(some 1), 4, 66, [[]]⟩],
    .signedAdd 22 [0, 7] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 11 [0, 10] (some (3, 0, 0)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 63, [[]]⟩],
    .signedEnd 15 [0, 10] (some (3, 0, 3)) ⟨⟨[0, 1], [[], [6]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_2_3_0 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 3 default).2.2
    E_2_3_0.1 false (samePerms.contains E_2_3_0.1) E_2_3_0.2.1 E_2_3_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_3_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 15 [0, 2] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_2_3_1 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 3 default).2.2
    E_2_3_1.1 false (samePerms.contains E_2_3_1.1) E_2_3_1.2.1 E_2_3_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_3_2 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 4 1 [10, 8]])
theorem V_2_3_2 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 3 default).2.2
    E_2_3_2.1 false (samePerms.contains E_2_3_2.1) E_2_3_2.2.1 E_2_3_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_2_3 : List PEnt := [E_2_3_0, E_2_3_1, E_2_3_2]

theorem C_2_3_cov : covB (survO.getD 2 default).1 (survO.getD 3 default).1 (survO.getD 2 default).2.2 (survO.getD 3 default).2.2 C_2_3 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_2_3_valid : ValidP (survO.getD 2 default).2.2 (survO.getD 3 default).2.2 C_2_3 := by
  intro c hc
  simp only [C_2_3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact V_2_3_0
  · exact V_2_3_1
  · exact V_2_3_2

end P20.E138
