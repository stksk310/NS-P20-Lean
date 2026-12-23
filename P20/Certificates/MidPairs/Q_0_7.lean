module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_10_0 : PEnt := ([0, 2, 4, 1, 3], none,
  [.signedAdd 15 [0, 1] (some (0, 1, 3)) 1 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 15 [0, 1] (some (0, 4, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 19 [0, 2] (some (0, 1, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 9 [0, 3] none 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 3] (some (3, 1, 3)) 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 16], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 12 [0, 4] (some (4, 0, 3)) 2 4 ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 4] none 2 7 ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[2, 22], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 17 [0, 5] (some (4, 1, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 16]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_10_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 10 default).2.2
    EM_0_10_0.1 true (samePerms.contains EM_0_10_0.1) EM_0_10_0.2.1 EM_0_10_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_10_1 : PEnt := ([2, 0, 4, 1, 3], none,
  [.signedAdd 12 [0, 1] (some (2, 4, 3)) 2 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (0, 4, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 2] (some (2, 1, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 9 [0, 3] none 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 21 [0, 3] (some (3, 0, 2)) 0 9 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 22], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 12 [0, 4] (some (4, 2, 3)) 2 4 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 21 [0, 4] none 0 9 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 22], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedEnd 17 [0, 5] (some (4, 1, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 15]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_10_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 10 default).2.2
    EM_0_10_1.1 true (samePerms.contains EM_0_10_1.1) EM_0_10_1.2.1 EM_0_10_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_10_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 2] (some (0, 3, 0)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 1, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_10_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 10 default).2.2
    EM_0_10_2.1 true (samePerms.contains EM_0_10_2.1) EM_0_10_2.2.1 EM_0_10_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_10_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_10_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 10 default).2.2
    EM_0_10_3.1 true (samePerms.contains EM_0_10_3.1) EM_0_10_3.2.1 EM_0_10_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_10_4 : PEnt := ([3, 2, 4, 1, 0], none,
  [.signedEnd 12 [0, 1] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_10_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 10 default).2.2
    EM_0_10_4.1 true (samePerms.contains EM_0_10_4.1) EM_0_10_4.2.1 EM_0_10_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_10_5 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_10_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 10 default).2.2
    EM_0_10_5.1 true (samePerms.contains EM_0_10_5.1) EM_0_10_5.2.1 EM_0_10_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_10 : List PEnt := [EM_0_10_0, EM_0_10_1, EM_0_10_2, EM_0_10_3, EM_0_10_4, EM_0_10_5]

theorem CM_0_10_ok : covM (Nat.blt 10 survO.length) (survM.getD 0 default).1 (survB.getD 10 default).1 (survM.getD 0 default).2.2
      (survB.getD 10 default).2.2 CM_0_10 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 10 default).2.2 CM_0_10 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_10, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_10_0
  · exact VM_0_10_1
  · exact VM_0_10_2
  · exact VM_0_10_3
  · exact VM_0_10_4
  · exact VM_0_10_5

end P20.E138
