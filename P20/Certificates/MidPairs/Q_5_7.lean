module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_5_18_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [17, 15]])
theorem VM_5_18_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 18 default).2.2
    EM_5_18_0.1 true (samePerms.contains EM_5_18_0.1) EM_5_18_0.2.1 EM_5_18_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_18_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_18_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 18 default).2.2
    EM_5_18_1.1 true (samePerms.contains EM_5_18_1.1) EM_5_18_1.2.1 EM_5_18_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_18 : List PEnt := [EM_5_18_0, EM_5_18_1]

theorem CM_5_18_ok : covM (Nat.blt 18 survO.length) (survM.getD 5 default).1 (survB.getD 18 default).1 (survM.getD 5 default).2.2
      (survB.getD 18 default).2.2 CM_5_18 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 18 default).2.2 CM_5_18 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_18, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_18_0
  · exact VM_5_18_1

def EM_5_19_0 : PEnt := ([0, 2, 3, 1, 4], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_19_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 19 default).2.2
    EM_5_19_0.1 true (samePerms.contains EM_5_19_0.1) EM_5_19_0.2.1 EM_5_19_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_19_1 : PEnt := ([0, 3, 2, 1, 4], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_19_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 19 default).2.2
    EM_5_19_1.1 true (samePerms.contains EM_5_19_1.1) EM_5_19_1.2.1 EM_5_19_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_19_2 : PEnt := ([2, 0, 3, 4, 1], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_19_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 19 default).2.2
    EM_5_19_2.1 true (samePerms.contains EM_5_19_2.1) EM_5_19_2.2.1 EM_5_19_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_19_3 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_19_3 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 19 default).2.2
    EM_5_19_3.1 true (samePerms.contains EM_5_19_3.1) EM_5_19_3.2.1 EM_5_19_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_19_4 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_19_4 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 19 default).2.2
    EM_5_19_4.1 true (samePerms.contains EM_5_19_4.1) EM_5_19_4.2.1 EM_5_19_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_19_5 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 1] (some (0, 2, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 19 [0, 2] (some (0, 1, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 16]]⟩⟩])
theorem VM_5_19_5 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 19 default).2.2
    EM_5_19_5.1 true (samePerms.contains EM_5_19_5.1) EM_5_19_5.2.1 EM_5_19_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_19_6 : PEnt := ([3, 0, 1, 4, 2], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_19_6 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 19 default).2.2
    EM_5_19_6.1 true (samePerms.contains EM_5_19_6.1) EM_5_19_6.2.1 EM_5_19_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_19_7 : PEnt := ([3, 0, 2, 1, 4], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_19_7 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 19 default).2.2
    EM_5_19_7.1 true (samePerms.contains EM_5_19_7.1) EM_5_19_7.2.1 EM_5_19_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_19_8 : PEnt := ([3, 0, 2, 4, 1], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_19_8 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 19 default).2.2
    EM_5_19_8.1 true (samePerms.contains EM_5_19_8.1) EM_5_19_8.2.1 EM_5_19_8.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_19_9 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (0, 1, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 1] (some (0, 3, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 3] (some (3, 2, 3)) 2 7 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 19 [0, 3] (some (3, 0, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 19 [0, 4] (some (4, 0, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedAdd 11 [0, 5] (some (0, 3, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 5 [0, 7] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 15 [0, 7] (some (0, 1, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 16 [0, 7] (some (0, 3, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 4 [0, 9] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 16 [0, 9] (some (3, 2, 3)) 2 7 ⟨⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 5 [0, 11] (some (0, 3, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], [9]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 4 [0, 13] none 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [9]]⟩⟩ [⟨(some 1), 6, 64, [[]]⟩],
    .signedAdd 4 [0, 13] (some (0, 1, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [9]]⟩⟩ [⟨(some 1), 6, 65, [[]]⟩],
    .signedAdd 4 [0, 18] none 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [12]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 7, 64, [[]]⟩],
    .signedAdd 4 [0, 18] (some (0, 1, 3)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [12]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 7, 65, [[]]⟩],
    .signedAdd 5 [0, 18] none 3 3 ⟨⟨[0, 1], [[], [10]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 8, 65, [[]]⟩],
    .signedAdd 4 [0, 19] (some (2, 4, 3)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], [15]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 8, 64, [[]]⟩],
    .signedEnd 5 [0, 21] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [15, 4]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_19_9 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 19 default).2.2
    EM_5_19_9.1 true (samePerms.contains EM_5_19_9.1) EM_5_19_9.2.1 EM_5_19_9.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_19 : List PEnt := [EM_5_19_0, EM_5_19_1, EM_5_19_2, EM_5_19_3, EM_5_19_4, EM_5_19_5, EM_5_19_6, EM_5_19_7, EM_5_19_8, EM_5_19_9]

theorem CM_5_19_ok : covM (Nat.blt 19 survO.length) (survM.getD 5 default).1 (survB.getD 19 default).1 (survM.getD 5 default).2.2
      (survB.getD 19 default).2.2 CM_5_19 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 19 default).2.2 CM_5_19 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_19, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_5_19_0
  · exact VM_5_19_1
  · exact VM_5_19_2
  · exact VM_5_19_3
  · exact VM_5_19_4
  · exact VM_5_19_5
  · exact VM_5_19_6
  · exact VM_5_19_7
  · exact VM_5_19_8
  · exact VM_5_19_9

end P20.E138
