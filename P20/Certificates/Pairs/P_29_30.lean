module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_29_30_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 5]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 12 [0, 1] (some (2, 1, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_29_30_0 : checkPairCase (survO.getD 29 default).2.2 (survO.getD 30 default).2.2
    E_29_30_0.1 false (samePerms.contains E_29_30_0.1) E_29_30_0.2.1 E_29_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_29_30_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [10, 8]])
theorem V_29_30_1 : checkPairCase (survO.getD 29 default).2.2 (survO.getD 30 default).2.2
    E_29_30_1.1 false (samePerms.contains E_29_30_1.1) E_29_30_1.2.1 E_29_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_29_30_2 : PEnt := ([2, 4, 3, 0, 1], none,
  [.cycle 0 1 [8, 6]])
theorem V_29_30_2 : checkPairCase (survO.getD 29 default).2.2 (survO.getD 30 default).2.2
    E_29_30_2.1 false (samePerms.contains E_29_30_2.1) E_29_30_2.2.1 E_29_30_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_29_30_3 : PEnt := ([3, 0, 4, 2, 1], none,
  [.cycle 0 1 [8, 6]])
theorem V_29_30_3 : checkPairCase (survO.getD 29 default).2.2 (survO.getD 30 default).2.2
    E_29_30_3.1 false (samePerms.contains E_29_30_3.1) E_29_30_3.2.1 E_29_30_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_29_30 : List PEnt := [E_29_30_0, E_29_30_1, E_29_30_2, E_29_30_3]

theorem C_29_30_cov : covB (survO.getD 29 default).1 (survO.getD 30 default).1 (survO.getD 29 default).2.2 (survO.getD 30 default).2.2 C_29_30 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_29_30_valid : ValidP (survO.getD 29 default).2.2 (survO.getD 30 default).2.2 C_29_30 := by
  intro c hc
  simp only [C_29_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact V_29_30_0
  · exact V_29_30_1
  · exact V_29_30_2
  · exact V_29_30_3

end P20.E138
