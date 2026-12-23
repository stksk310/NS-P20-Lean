module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_30_0 : PEnt := ([0, 2, 4, 3, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_30_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 30 default).2.2
    EM_0_30_0.1 true (samePerms.contains EM_0_30_0.1) EM_0_30_0.2.1 EM_0_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_30_1 : PEnt := ([1, 0, 4, 3, 2], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_30_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 30 default).2.2
    EM_0_30_1.1 true (samePerms.contains EM_0_30_1.1) EM_0_30_1.2.1 EM_0_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_30_2 : PEnt := ([2, 0, 4, 3, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_30_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 30 default).2.2
    EM_0_30_2.1 true (samePerms.contains EM_0_30_2.1) EM_0_30_2.2.1 EM_0_30_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_30_3 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_30_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 30 default).2.2
    EM_0_30_3.1 true (samePerms.contains EM_0_30_3.1) EM_0_30_3.2.1 EM_0_30_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_30_4 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 4, 2)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 8 [0, 1] (some (3, 4, 2)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 1] (some (3, 4, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 17 [0, 1] (some (0, 2, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 13]]⟩⟩])
theorem VM_0_30_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 30 default).2.2
    EM_0_30_4.1 true (samePerms.contains EM_0_30_4.1) EM_0_30_4.2.1 EM_0_30_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_30_5 : PEnt := ([4, 2, 1, 0, 3], none,
  [.signedAdd 15 [0, 1] (some (0, 1, 3)) 1 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 10]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 19 [0, 2] (some (0, 1, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 9 [0, 3] none 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 21 [0, 4] none 2 8 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 4] (some (2, 1, 2)) 2 8 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 2 [0, 8] (some (0, 3, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 9] none 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], [13]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 21 [0, 10] none 2 8 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 21 [0, 10] (some (2, 1, 2)) 2 8 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 66, [[]]⟩],
    .signedAdd 2 [0, 13] none 3 2 ⟨⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [10]]⟩, ⟨(some 1), 7, 65, [[]]⟩],
    .signedAdd 2 [0, 13] (some (3, 2, 2)) 3 2 ⟨⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [10]]⟩, ⟨(some 1), 7, 66, [[]]⟩],
    .signedAdd 3 [0, 13] none 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [10]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 6, 64, [[]]⟩],
    .signedAdd 5 [0, 13] none 3 3 ⟨⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 7, 65, [[]]⟩],
    .signedEnd 3 [0, 14] (some (2, 1, 2)) ⟨⟨[1, 0], [[], [12, 2]]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_30_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 30 default).2.2
    EM_0_30_5.1 true (samePerms.contains EM_0_30_5.1) EM_0_30_5.2.1 EM_0_30_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_30_6 : PEnt := ([4, 3, 0, 2, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_30_6 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 30 default).2.2
    EM_0_30_6.1 true (samePerms.contains EM_0_30_6.1) EM_0_30_6.2.1 EM_0_30_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_30 : List PEnt := [EM_0_30_0, EM_0_30_1, EM_0_30_2, EM_0_30_3, EM_0_30_4, EM_0_30_5, EM_0_30_6]

theorem CM_0_30_ok : covM (Nat.blt 30 survO.length) (survM.getD 0 default).1 (survB.getD 30 default).1 (survM.getD 0 default).2.2
      (survB.getD 30 default).2.2 CM_0_30 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 30 default).2.2 CM_0_30 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_30_0
  · exact VM_0_30_1
  · exact VM_0_30_2
  · exact VM_0_30_3
  · exact VM_0_30_4
  · exact VM_0_30_5
  · exact VM_0_30_6

end P20.E138
