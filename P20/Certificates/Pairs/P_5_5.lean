module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_5_5_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 16 [0, 4] (some (2, 1, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [2]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 4 [0, 7] (some (0, 4, 1)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 16 [0, 7] (some (4, 3, 1)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [4]]⟩, ⟨(some 1), 4, 66, [[]]⟩],
    .signedAdd 23 [0, 7] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 11 [0, 10] (some (3, 0, 0)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 63, [[]]⟩],
    .signedEnd 15 [0, 10] (some (3, 0, 3)) ⟨⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_5_5_0 : checkPairCase (survO.getD 5 default).2.2 (survO.getD 5 default).2.2
    E_5_5_0.1 false (samePerms.contains E_5_5_0.1) E_5_5_0.2.1 E_5_5_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_5_5_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 17 [0, 1] (some (2, 0, 0)) 3 9 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 15 [0, 2] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_5_5_1 : checkPairCase (survO.getD 5 default).2.2 (survO.getD 5 default).2.2
    E_5_5_1.1 false (samePerms.contains E_5_5_1.1) E_5_5_1.2.1 E_5_5_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_5_5_2 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [15, 13]])
theorem V_5_5_2 : checkPairCase (survO.getD 5 default).2.2 (survO.getD 5 default).2.2
    E_5_5_2.1 false (samePerms.contains E_5_5_2.1) E_5_5_2.2.1 E_5_5_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_5_5 : List PEnt := [E_5_5_0, E_5_5_1, E_5_5_2]

theorem C_5_5_cov : covB (survO.getD 5 default).1 (survO.getD 5 default).1 (survO.getD 5 default).2.2 (survO.getD 5 default).2.2 C_5_5 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_5_5_valid : ValidP (survO.getD 5 default).2.2 (survO.getD 5 default).2.2 C_5_5 := by
  intro c hc
  simp only [C_5_5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact V_5_5_0
  · exact V_5_5_1
  · exact V_5_5_2

end P20.E138
