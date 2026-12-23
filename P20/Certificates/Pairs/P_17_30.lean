module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_17_30_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 3, 2)) 4 2 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 13 [0, 4] (some (4, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_17_30_0 : checkPairCase (survO.getD 17 default).2.2 (survO.getD 30 default).2.2
    E_17_30_0.1 false (samePerms.contains E_17_30_0.1) E_17_30_0.2.1 E_17_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_17_30_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 0, 2)) 4 2 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 2 [0, 3] (some (3, 1, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 2]]⟩⟩])
theorem V_17_30_1 : checkPairCase (survO.getD 17 default).2.2 (survO.getD 30 default).2.2
    E_17_30_1.1 false (samePerms.contains E_17_30_1.1) E_17_30_1.2.1 E_17_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_17_30_2 : PEnt := ([4, 3, 2, 0, 1], none,
  [.signedAdd 3 [0, 7] (some (0, 1, 1)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [9]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 8 [0, 7] (some (0, 2, 0)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [7]]⟩⟩ [⟨none, 0, 66, [[], [9]]⟩, ⟨(some 1), 6, 65, [[]]⟩],
    .signedAdd 16 [0, 7] none 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [9]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [7]]⟩, ⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 10 [0, 9] (some (3, 0, 0)) 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 9], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedAdd 10 [0, 9] (some (3, 2, 0)) 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 9], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 13 [0, 9] (some (3, 0, 3)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedAdd 19 [0, 9] none 2 6 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [3]]⟩, ⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 13 [0, 10] (some (4, 0, 3)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 13], [8]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 63, [[]]⟩],
    .signedAdd 13 [0, 10] (some (4, 1, 3)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 13], [8]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 2 [0, 12] (some (0, 2, 2)) 4 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [11]]⟩, ⟨(some 1), 7, 65, [[]]⟩],
    .signedAdd 13 [0, 14] (some (3, 0, 0)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 6, 63, [[]]⟩],
    .signedAdd 13 [0, 14] (some (3, 1, 0)) 1 7 ⟨⟨[1, 0], [[], [10, 8]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[1], []]⟩, ⟨(some 0), 2, 64, [[]]⟩],
    .signedEnd 13 [0, 14] (some (3, 2, 0)) ⟨⟨[1, 0], [[], [10, 8]]⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_17_30_2 : checkPairCase (survO.getD 17 default).2.2 (survO.getD 30 default).2.2
    E_17_30_2.1 false (samePerms.contains E_17_30_2.1) E_17_30_2.2.1 E_17_30_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_17_30 : List PEnt := [E_17_30_0, E_17_30_1, E_17_30_2]

theorem C_17_30_cov : covB (survO.getD 17 default).1 (survO.getD 30 default).1 (survO.getD 17 default).2.2 (survO.getD 30 default).2.2 C_17_30 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_17_30_valid : ValidP (survO.getD 17 default).2.2 (survO.getD 30 default).2.2 C_17_30 := by
  intro c hc
  simp only [C_17_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact V_17_30_0
  · exact V_17_30_1
  · exact V_17_30_2

end P20.E138
