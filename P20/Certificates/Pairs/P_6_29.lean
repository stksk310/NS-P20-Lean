module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_6_29_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 2] (some (4, 3, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 13 [0, 2] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_6_29_0 : checkPairCase (survO.getD 6 default).2.2 (survO.getD 29 default).2.2
    E_6_29_0.1 false (samePerms.contains E_6_29_0.1) E_6_29_0.2.1 E_6_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_6_29_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 13 [0, 2] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_6_29_1 : checkPairCase (survO.getD 6 default).2.2 (survO.getD 29 default).2.2
    E_6_29_1.1 false (samePerms.contains E_6_29_1.1) E_6_29_1.2.1 E_6_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_6_29_2 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [15, 13]])
theorem V_6_29_2 : checkPairCase (survO.getD 6 default).2.2 (survO.getD 29 default).2.2
    E_6_29_2.1 false (samePerms.contains E_6_29_2.1) E_6_29_2.2.1 E_6_29_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_6_29 : List PEnt := [E_6_29_0, E_6_29_1, E_6_29_2]

theorem C_6_29_cov : covB (survO.getD 6 default).1 (survO.getD 29 default).1 (survO.getD 6 default).2.2 (survO.getD 29 default).2.2 C_6_29 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_6_29_valid : ValidP (survO.getD 6 default).2.2 (survO.getD 29 default).2.2 C_6_29 := by
  intro c hc
  simp only [C_6_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact V_6_29_0
  · exact V_6_29_1
  · exact V_6_29_2

end P20.E138
