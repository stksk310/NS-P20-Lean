module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_18_31_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 3, 2)) 4 2 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 13 [0, 4] (some (4, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_18_31_0 : checkPairCase (survO.getD 18 default).2.2 (survO.getD 31 default).2.2
    E_18_31_0.1 false (samePerms.contains E_18_31_0.1) E_18_31_0.2.1 E_18_31_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_18_31_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [9, 7]])
theorem V_18_31_1 : checkPairCase (survO.getD 18 default).2.2 (survO.getD 31 default).2.2
    E_18_31_1.1 false (samePerms.contains E_18_31_1.1) E_18_31_1.2.1 E_18_31_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_18_31_2 : PEnt := ([4, 3, 2, 0, 1], none,
  [.signedAdd 11 [0, 5] (some (0, 2, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 11], []]⟩, ⟨[0, 1], [[], [2]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [5]]⟩, ⟨(some 1), 4, 65, [[]]⟩],
    .signedEnd 16 [0, 6] (some (0, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [7, 14]]⟩⟩])
theorem V_18_31_2 : checkPairCase (survO.getD 18 default).2.2 (survO.getD 31 default).2.2
    E_18_31_2.1 false (samePerms.contains E_18_31_2.1) E_18_31_2.2.1 E_18_31_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_18_31 : List PEnt := [E_18_31_0, E_18_31_1, E_18_31_2]

theorem C_18_31_cov : covB (survO.getD 18 default).1 (survO.getD 31 default).1 (survO.getD 18 default).2.2 (survO.getD 31 default).2.2 C_18_31 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_18_31_valid : ValidP (survO.getD 18 default).2.2 (survO.getD 31 default).2.2 C_18_31 := by
  intro c hc
  simp only [C_18_31, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact V_18_31_0
  · exact V_18_31_1
  · exact V_18_31_2

end P20.E138
