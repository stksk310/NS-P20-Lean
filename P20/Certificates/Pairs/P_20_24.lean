module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_20_24_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] none 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 4 [0, 1] (some (0, 3, 0)) 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (2, 0, 0)) 3 6 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 4 [0, 2] none 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 4 [0, 2] (some (0, 3, 0)) 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 12 [0, 2] (some (2, 0, 0)) 4 6 ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 2] (some (2, 0, 0)) 4 7 ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 5] (some (4, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [6]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_20_24_0 : checkPairCase (survO.getD 20 default).2.2 (survO.getD 24 default).2.2
    E_20_24_0.1 false (samePerms.contains E_20_24_0.1) E_20_24_0.2.1 E_20_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_20_24_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] none 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 4 [0, 1] (some (0, 3, 0)) 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (2, 0, 0)) 3 6 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 0, 0)) 3 7 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 4 [0, 2] none 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 4 [0, 2] (some (0, 3, 0)) 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 11 [0, 2] (some (2, 0, 0)) 4 6 ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 5] (some (4, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [6]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem V_20_24_1 : checkPairCase (survO.getD 20 default).2.2 (survO.getD 24 default).2.2
    E_20_24_1.1 false (samePerms.contains E_20_24_1.1) E_20_24_1.2.1 E_20_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_20_24_2 : PEnt := ([0, 3, 2, 4, 1], none,
  [.cycle 1 1 [13, 11]])
theorem V_20_24_2 : checkPairCase (survO.getD 20 default).2.2 (survO.getD 24 default).2.2
    E_20_24_2.1 false (samePerms.contains E_20_24_2.1) E_20_24_2.2.1 E_20_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_20_24_3 : PEnt := ([4, 3, 2, 0, 1], none,
  [.cycle 1 1 [15, 13]])
theorem V_20_24_3 : checkPairCase (survO.getD 20 default).2.2 (survO.getD 24 default).2.2
    E_20_24_3.1 false (samePerms.contains E_20_24_3.1) E_20_24_3.2.1 E_20_24_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_20_24_4 : PEnt := ([4, 3, 2, 1, 0], none,
  [.cycle 1 1 [13, 11]])
theorem V_20_24_4 : checkPairCase (survO.getD 20 default).2.2 (survO.getD 24 default).2.2
    E_20_24_4.1 false (samePerms.contains E_20_24_4.1) E_20_24_4.2.1 E_20_24_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_20_24 : List PEnt := [E_20_24_0, E_20_24_1, E_20_24_2, E_20_24_3, E_20_24_4]

theorem C_20_24_cov : covB (survO.getD 20 default).1 (survO.getD 24 default).1 (survO.getD 20 default).2.2 (survO.getD 24 default).2.2 C_20_24 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_20_24_valid : ValidP (survO.getD 20 default).2.2 (survO.getD 24 default).2.2 C_20_24 := by
  intro c hc
  simp only [C_20_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact V_20_24_0
  · exact V_20_24_1
  · exact V_20_24_2
  · exact V_20_24_3
  · exact V_20_24_4

end P20.E138
