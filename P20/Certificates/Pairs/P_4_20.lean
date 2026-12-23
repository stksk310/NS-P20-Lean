module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_4_20_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (3, 2, 0)) 3 4 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 0, 0)) 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 2] (some (4, 3, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 15 [0, 2] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_4_20_0 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 20 default).2.2
    E_4_20_0.1 false (samePerms.contains E_4_20_0.1) E_4_20_0.2.1 E_4_20_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_20_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (3, 2, 0)) 3 4 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 0, 0)) 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 3 [0, 2] (some (3, 2, 2)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 66, [[]]⟩],
    .signedAdd 5 [0, 2] (some (4, 3, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 15 [0, 2] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_4_20_1 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 20 default).2.2
    E_4_20_1.1 false (samePerms.contains E_4_20_1.1) E_4_20_1.2.1 E_4_20_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_20_2 : PEnt := ([0, 4, 2, 1, 3], none,
  [.cycle 4 1 [4, 2]])
theorem V_4_20_2 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 20 default).2.2
    E_4_20_2.1 false (samePerms.contains E_4_20_2.1) E_4_20_2.2.1 E_4_20_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_20_3 : PEnt := ([3, 4, 2, 1, 0], none,
  [.cycle 4 1 [4, 2]])
theorem V_4_20_3 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 20 default).2.2
    E_4_20_3.1 false (samePerms.contains E_4_20_3.1) E_4_20_3.2.1 E_4_20_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_4_20_4 : PEnt := ([4, 3, 2, 1, 0], none,
  [.cycle 3 1 [8, 6]])
theorem V_4_20_4 : checkPairCase (survO.getD 4 default).2.2 (survO.getD 20 default).2.2
    E_4_20_4.1 false (samePerms.contains E_4_20_4.1) E_4_20_4.2.1 E_4_20_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_4_20 : List PEnt := [E_4_20_0, E_4_20_1, E_4_20_2, E_4_20_3, E_4_20_4]

theorem C_4_20_cov : covB (survO.getD 4 default).1 (survO.getD 20 default).1 (survO.getD 4 default).2.2 (survO.getD 20 default).2.2 C_4_20 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_4_20_valid : ValidP (survO.getD 4 default).2.2 (survO.getD 20 default).2.2 C_4_20 := by
  intro c hc
  simp only [C_4_20, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact V_4_20_0
  · exact V_4_20_1
  · exact V_4_20_2
  · exact V_4_20_3
  · exact V_4_20_4

end P20.E138
