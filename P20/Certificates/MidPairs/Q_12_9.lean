module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_12_19_0 : PEnt := ([2, 0, 3, 4, 1], none,
  [.signedAdd 17 [0, 2] none 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 4] (some (3, 2, 3)) 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 2 [0, 5] (some (4, 1, 0)) 3 2 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 16 [0, 5] none 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 16 [0, 10] (some (3, 2, 3)) 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 2 [0, 11] (some (4, 1, 0)) 3 2 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 16 [0, 11] none 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [8]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 2 [0, 13] (some (0, 3, 2)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [13]]⟩⟩ [⟨(some 1), 6, 64, [[]]⟩],
    .signedAdd 16 [0, 14] (some (2, 0, 0)) 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 6, 63, [[]]⟩],
    .signedAdd 16 [0, 14] (some (2, 1, 0)) 1 5 ⟨⟨[1, 0], [[], [10, 13]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[1], []]⟩, ⟨(some 0), 2, 64, [[]]⟩],
    .signedAdd 2 [0, 18] (some (0, 2, 3)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [12]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 8, 65, [[]]⟩],
    .signedAdd 19 [0, 20] (some (3, 1, 0)) 4 9 ⟨⟨[0, 1], [[], [14]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [19]]⟩, ⟨(some 1), 10, 65, [[]]⟩],
    .signedAdd 13 [1, 2] (some (1, 4, 3)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[1, 0], [[], [16]]⟩, ⟨[], []⟩⟩ [⟨(some 0), 2, 64, [[]]⟩],
    .signedAdd 18 [1, 2] (some (1, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [17]]⟩, ⟨[0, 1], [[1], []]⟩⟩ [⟨(some 0), 2, 64, [[]]⟩],
    .signedAdd 7 [1, 3] none 2 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[1], [4, 7]]⟩⟩ [⟨(some 0), 2, 64, [[]]⟩],
    .signedAdd 15 [1, 3] (some (1, 4, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[1], [4, 16]]⟩⟩ [⟨(some 0), 2, 64, [[]]⟩],
    .signedAdd 2 [1, 13] (some (1, 2, 2)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[1], [13]]⟩⟩ [⟨(some 1), 6, 65, [[]]⟩],
    .signedAdd 4 [1, 14] (some (1, 0, 2)) 2 3 ⟨⟨[1, 0], [[], [10, 13, 16]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩⟩ [⟨(some 0), 2, 64, [[]]⟩],
    .signedAdd 10 [1, 14] (some (1, 0, 2)) 2 5 ⟨⟨[1, 0], [[], [10, 13, 18]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩⟩ [⟨(some 0), 2, 64, [[]]⟩],
    .signedEnd 0 [1, 16] (some (1, 0, 2)) ⟨⟨[0, 1], [[], [12]]⟩, ⟨[1, 0], [[], [16]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩⟩])
theorem VM_12_19_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 19 default).2.2
    EM_12_19_0.1 true (samePerms.contains EM_12_19_0.1) EM_12_19_0.2.1 EM_12_19_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_19_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_19_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 19 default).2.2
    EM_12_19_1.1 true (samePerms.contains EM_12_19_1.1) EM_12_19_1.2.1 EM_12_19_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_19_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_19_2 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 19 default).2.2
    EM_12_19_2.1 true (samePerms.contains EM_12_19_2.1) EM_12_19_2.2.1 EM_12_19_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_19_3 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_19_3 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 19 default).2.2
    EM_12_19_3.1 true (samePerms.contains EM_12_19_3.1) EM_12_19_3.2.1 EM_12_19_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_19_4 : PEnt := ([3, 2, 0, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_19_4 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 19 default).2.2
    EM_12_19_4.1 true (samePerms.contains EM_12_19_4.1) EM_12_19_4.2.1 EM_12_19_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_19_5 : PEnt := ([3, 2, 0, 4, 1], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_19_5 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 19 default).2.2
    EM_12_19_5.1 true (samePerms.contains EM_12_19_5.1) EM_12_19_5.2.1 EM_12_19_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_19_6 : PEnt := ([3, 2, 4, 1, 0], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_19_6 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 19 default).2.2
    EM_12_19_6.1 true (samePerms.contains EM_12_19_6.1) EM_12_19_6.2.1 EM_12_19_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_19 : List PEnt := [EM_12_19_0, EM_12_19_1, EM_12_19_2, EM_12_19_3, EM_12_19_4, EM_12_19_5, EM_12_19_6]

theorem CM_12_19_ok : covM (Nat.blt 19 survO.length) (survM.getD 12 default).1 (survB.getD 19 default).1 (survM.getD 12 default).2.2
      (survB.getD 19 default).2.2 CM_12_19 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 19 default).2.2 CM_12_19 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_19, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_12_19_0
  · exact VM_12_19_1
  · exact VM_12_19_2
  · exact VM_12_19_3
  · exact VM_12_19_4
  · exact VM_12_19_5
  · exact VM_12_19_6

end P20.E138
