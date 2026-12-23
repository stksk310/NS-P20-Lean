module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_10_31_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 12 [0, 4] (some (4, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_10_31_0 : checkPairCase (survO.getD 10 default).2.2 (survO.getD 31 default).2.2
    E_10_31_0.1 false (samePerms.contains E_10_31_0.1) E_10_31_0.2.1 E_10_31_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_10_31_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 14 [0, 1] (some (2, 3, 0)) 3 7 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 12 [0, 4] (some (4, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_10_31_1 : checkPairCase (survO.getD 10 default).2.2 (survO.getD 31 default).2.2
    E_10_31_1.1 false (samePerms.contains E_10_31_1.1) E_10_31_1.2.1 E_10_31_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_10_31_2 : PEnt := ([4, 3, 2, 0, 1], none,
  [.signedEnd 15 [0, 5] (some (0, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [5, 12]]⟩⟩])
theorem V_10_31_2 : checkPairCase (survO.getD 10 default).2.2 (survO.getD 31 default).2.2
    E_10_31_2.1 false (samePerms.contains E_10_31_2.1) E_10_31_2.2.1 E_10_31_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_10_31 : List PEnt := [E_10_31_0, E_10_31_1, E_10_31_2]

theorem C_10_31_cov : covB (survO.getD 10 default).1 (survO.getD 31 default).1 (survO.getD 10 default).2.2 (survO.getD 31 default).2.2 C_10_31 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_10_31_valid : ValidP (survO.getD 10 default).2.2 (survO.getD 31 default).2.2 C_10_31 := by
  intro c hc
  simp only [C_10_31, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact V_10_31_0
  · exact V_10_31_1
  · exact V_10_31_2

end P20.E138
