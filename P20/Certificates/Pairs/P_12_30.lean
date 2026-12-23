module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_12_30_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 12 [0, 4] (some (4, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_12_30_0 : checkPairCase (survO.getD 12 default).2.2 (survO.getD 30 default).2.2
    E_12_30_0.1 false (samePerms.contains E_12_30_0.1) E_12_30_0.2.1 E_12_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_12_30_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 12 [0, 4] (some (4, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_12_30_1 : checkPairCase (survO.getD 12 default).2.2 (survO.getD 30 default).2.2
    E_12_30_1.1 false (samePerms.contains E_12_30_1.1) E_12_30_1.2.1 E_12_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_12_30_2 : PEnt := ([4, 3, 2, 0, 1], none,
  [.signedAdd 15 [0, 5] (some (0, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [6]]⟩, ⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 2 [0, 6] (some (0, 1, 1)) 4 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 7 [0, 6] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [8]]⟩⟩ [⟨none, 0, 66, [[], [5]]⟩, ⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 15 [0, 6] none 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 15 [0, 6] (some (4, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [8]]⟩, ⟨(some 1), 5, 66, [[]]⟩],
    .signedAdd 18 [0, 6] (some (0, 2, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], [8]]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 9 [0, 8] (some (3, 2, 0)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 12 [0, 8] (some (3, 0, 3)) 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 11], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 63, [[]]⟩],
    .signedAdd 18 [0, 8] none 2 7 ⟨⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [4]]⟩, ⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 12 [0, 9] (some (4, 0, 3)) 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 11], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 63, [[]]⟩],
    .signedAdd 12 [0, 9] (some (4, 1, 3)) 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 11], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 2 [0, 11] (some (0, 2, 2)) 4 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 7, 65, [[]]⟩],
    .signedAdd 3 [0, 13] (some (4, 1, 2)) 4 3 ⟨⟨[1, 0], [[], [12, 4]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 13] (some (3, 1, 0)) 1 6 ⟨⟨[1, 0], [[], [12, 10]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[1], []]⟩, ⟨(some 0), 2, 64, [[]]⟩],
    .signedEnd 12 [0, 13] (some (3, 2, 0)) ⟨⟨[1, 0], [[], [12, 10]]⟩, ⟨[0, 1], [[2, 11], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_12_30_2 : checkPairCase (survO.getD 12 default).2.2 (survO.getD 30 default).2.2
    E_12_30_2.1 false (samePerms.contains E_12_30_2.1) E_12_30_2.2.1 E_12_30_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_12_30 : List PEnt := [E_12_30_0, E_12_30_1, E_12_30_2]

theorem C_12_30_cov : covB (survO.getD 12 default).1 (survO.getD 30 default).1 (survO.getD 12 default).2.2 (survO.getD 30 default).2.2 C_12_30 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_12_30_valid : ValidP (survO.getD 12 default).2.2 (survO.getD 30 default).2.2 C_12_30 := by
  intro c hc
  simp only [C_12_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact V_12_30_0
  · exact V_12_30_1
  · exact V_12_30_2

end P20.E138
