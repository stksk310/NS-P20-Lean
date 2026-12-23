module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_1_19_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 2] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 14 [0, 2] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_1_19_0 : checkPairCase (survO.getD 1 default).2.2 (survO.getD 19 default).2.2
    E_1_19_0.1 false (samePerms.contains E_1_19_0.1) E_1_19_0.2.1 E_1_19_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_1_19_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 2] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 14 [0, 2] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_1_19_1 : checkPairCase (survO.getD 1 default).2.2 (survO.getD 19 default).2.2
    E_1_19_1.1 false (samePerms.contains E_1_19_1.1) E_1_19_1.2.1 E_1_19_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_1_19_2 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 4 1 [4, 2]])
theorem V_1_19_2 : checkPairCase (survO.getD 1 default).2.2 (survO.getD 19 default).2.2
    E_1_19_2.1 false (samePerms.contains E_1_19_2.1) E_1_19_2.2.1 E_1_19_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_1_19_3 : PEnt := ([3, 2, 4, 0, 1], none,
  [.cycle 3 1 [6, 4]])
theorem V_1_19_3 : checkPairCase (survO.getD 1 default).2.2 (survO.getD 19 default).2.2
    E_1_19_3.1 false (samePerms.contains E_1_19_3.1) E_1_19_3.2.1 E_1_19_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_1_19_4 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 4 1 [4, 2]])
theorem V_1_19_4 : checkPairCase (survO.getD 1 default).2.2 (survO.getD 19 default).2.2
    E_1_19_4.1 false (samePerms.contains E_1_19_4.1) E_1_19_4.2.1 E_1_19_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_1_19_5 : PEnt := ([4, 2, 3, 1, 0], none,
  [.cycle 4 1 [4, 2]])
theorem V_1_19_5 : checkPairCase (survO.getD 1 default).2.2 (survO.getD 19 default).2.2
    E_1_19_5.1 false (samePerms.contains E_1_19_5.1) E_1_19_5.2.1 E_1_19_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_1_19 : List PEnt := [E_1_19_0, E_1_19_1, E_1_19_2, E_1_19_3, E_1_19_4, E_1_19_5]

theorem C_1_19_cov : covB (survO.getD 1 default).1 (survO.getD 19 default).1 (survO.getD 1 default).2.2 (survO.getD 19 default).2.2 C_1_19 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_1_19_valid : ValidP (survO.getD 1 default).2.2 (survO.getD 19 default).2.2 C_1_19 := by
  intro c hc
  simp only [C_1_19, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact V_1_19_0
  · exact V_1_19_1
  · exact V_1_19_2
  · exact V_1_19_3
  · exact V_1_19_4
  · exact V_1_19_5

end P20.E138
