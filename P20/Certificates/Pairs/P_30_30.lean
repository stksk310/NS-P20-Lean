module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_30_30_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 5]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 11 [0, 1] (some (2, 1, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_30_30_0 : checkPairCase (survO.getD 30 default).2.2 (survO.getD 30 default).2.2
    E_30_30_0.1 false (samePerms.contains E_30_30_0.1) E_30_30_0.2.1 E_30_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_30_30_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 12 [0, 4] (some (4, 0, 2)) ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_30_30_1 : checkPairCase (survO.getD 30 default).2.2 (survO.getD 30 default).2.2
    E_30_30_1.1 false (samePerms.contains E_30_30_1.1) E_30_30_1.2.1 E_30_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_30_30_2 : PEnt := ([2, 4, 3, 0, 1], none,
  [.signedAdd 5 [0, 6] none 2 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [5]]⟩⟩ [⟨none, 0, 66, [[], [3]]⟩, ⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 15 [0, 6] none 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [5]]⟩⟩ [⟨none, 0, 66, [[], [3]]⟩, ⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 13 [0, 8] none 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [7]]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 13 [0, 8] (some (0, 4, 3)) 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [7]]⟩⟩ [⟨none, 0, 66, [[], [5]]⟩, ⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 13 [0, 9] (some (4, 0, 3)) 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 15], [10]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 63, [[]]⟩],
    .signedAdd 4 [0, 14] (some (2, 1, 2)) 2 2 ⟨⟨[1, 0], [[], [12, 4]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 14] (some (4, 1, 0)) 1 8 ⟨⟨[1, 0], [[], [12, 10]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[1], []]⟩, ⟨(some 0), 2, 64, [[]]⟩],
    .signedEnd 13 [0, 14] (some (4, 3, 0)) ⟨⟨[1, 0], [[], [12, 10]]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_30_30_2 : checkPairCase (survO.getD 30 default).2.2 (survO.getD 30 default).2.2
    E_30_30_2.1 false (samePerms.contains E_30_30_2.1) E_30_30_2.2.1 E_30_30_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_30_30_3 : PEnt := ([3, 4, 0, 2, 1], none,
  [.signedAdd 10 [0, 5] (some (0, 1, 3)) 2 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 13], [6]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [3]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 5 [0, 6] none 2 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [5]]⟩⟩ [⟨none, 0, 66, [[], [5]]⟩, ⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 17 [0, 7] (some (0, 3, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], [8]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 19 [0, 8] (some (3, 0, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [7]]⟩⟩ [⟨(some 1), 4, 63, [[]]⟩],
    .signedAdd 19 [0, 9] none 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 19], [10]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 1 [0, 11] (some (3, 1, 2)) 3 2 ⟨⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [8]]⟩, ⟨(some 1), 5, 66, [[]]⟩],
    .signedEnd 10 [0, 14] (some (4, 1, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[1, 0], [[], [10, 8]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_30_30_3 : checkPairCase (survO.getD 30 default).2.2 (survO.getD 30 default).2.2
    E_30_30_3.1 false (samePerms.contains E_30_30_3.1) E_30_30_3.2.1 E_30_30_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_30_30 : List PEnt := [E_30_30_0, E_30_30_1, E_30_30_2, E_30_30_3]

theorem C_30_30_cov : covB (survO.getD 30 default).1 (survO.getD 30 default).1 (survO.getD 30 default).2.2 (survO.getD 30 default).2.2 C_30_30 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_30_30_valid : ValidP (survO.getD 30 default).2.2 (survO.getD 30 default).2.2 C_30_30 := by
  intro c hc
  simp only [C_30_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact V_30_30_0
  · exact V_30_30_1
  · exact V_30_30_2
  · exact V_30_30_3

end P20.E138
