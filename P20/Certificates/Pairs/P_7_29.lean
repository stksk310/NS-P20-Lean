module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_7_29_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [19, 17]])
theorem V_7_29_0 : checkPairCase (survO.getD 7 default).2.2 (survO.getD 29 default).2.2
    E_7_29_0.1 false (samePerms.contains E_7_29_0.1) E_7_29_0.2.1 E_7_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_7_29_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 2, 0)) 4 2 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 12 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_7_29_1 : checkPairCase (survO.getD 7 default).2.2 (survO.getD 29 default).2.2
    E_7_29_1.1 false (samePerms.contains E_7_29_1.1) E_7_29_1.2.1 E_7_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_7_29_2 : PEnt := ([1, 3, 2, 0, 4], none,
  [.cycle 1 1 [15, 13]])
theorem V_7_29_2 : checkPairCase (survO.getD 7 default).2.2 (survO.getD 29 default).2.2
    E_7_29_2.1 false (samePerms.contains E_7_29_2.1) E_7_29_2.2.1 E_7_29_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_7_29 : List PEnt := [E_7_29_0, E_7_29_1, E_7_29_2]

theorem C_7_29_cov : covB (survO.getD 7 default).1 (survO.getD 29 default).1 (survO.getD 7 default).2.2 (survO.getD 29 default).2.2 C_7_29 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_7_29_valid : ValidP (survO.getD 7 default).2.2 (survO.getD 29 default).2.2 C_7_29 := by
  intro c hc
  simp only [C_7_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact V_7_29_0
  · exact V_7_29_1
  · exact V_7_29_2

end P20.E138
