module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_24_32_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (4, 3, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 13 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_24_32_0 : checkPairCase (survO.getD 24 default).2.2 (survO.getD 32 default).2.2
    E_24_32_0.1 false (samePerms.contains E_24_32_0.1) E_24_32_0.2.1 E_24_32_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_24_32_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 4 [0, 1] (some (4, 3, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 13 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_24_32_1 : checkPairCase (survO.getD 24 default).2.2 (survO.getD 32 default).2.2
    E_24_32_1.1 false (samePerms.contains E_24_32_1.1) E_24_32_1.2.1 E_24_32_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_24_32_2 : PEnt := ([0, 4, 2, 1, 3], none,
  [.cycle 4 1 [4, 2]])
theorem V_24_32_2 : checkPairCase (survO.getD 24 default).2.2 (survO.getD 32 default).2.2
    E_24_32_2.1 false (samePerms.contains E_24_32_2.1) E_24_32_2.2.1 E_24_32_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_24_32_3 : PEnt := ([3, 4, 2, 1, 0], none,
  [.cycle 4 1 [4, 2]])
theorem V_24_32_3 : checkPairCase (survO.getD 24 default).2.2 (survO.getD 32 default).2.2
    E_24_32_3.1 false (samePerms.contains E_24_32_3.1) E_24_32_3.2.1 E_24_32_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_24_32_4 : PEnt := ([4, 3, 2, 1, 0], none,
  [.cycle 3 1 [6, 4]])
theorem V_24_32_4 : checkPairCase (survO.getD 24 default).2.2 (survO.getD 32 default).2.2
    E_24_32_4.1 false (samePerms.contains E_24_32_4.1) E_24_32_4.2.1 E_24_32_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_24_32 : List PEnt := [E_24_32_0, E_24_32_1, E_24_32_2, E_24_32_3, E_24_32_4]

theorem C_24_32_cov : covB (survO.getD 24 default).1 (survO.getD 32 default).1 (survO.getD 24 default).2.2 (survO.getD 32 default).2.2 C_24_32 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_24_32_valid : ValidP (survO.getD 24 default).2.2 (survO.getD 32 default).2.2 C_24_32 := by
  intro c hc
  simp only [C_24_32, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact V_24_32_0
  · exact V_24_32_1
  · exact V_24_32_2
  · exact V_24_32_3
  · exact V_24_32_4

end P20.E138
