module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_11_18_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [21, 19]])
theorem VM_11_18_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 18 default).2.2
    EM_11_18_0.1 true (samePerms.contains EM_11_18_0.1) EM_11_18_0.2.1 EM_11_18_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_18_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_18_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 18 default).2.2
    EM_11_18_1.1 true (samePerms.contains EM_11_18_1.1) EM_11_18_1.2.1 EM_11_18_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_18 : List PEnt := [EM_11_18_0, EM_11_18_1]

theorem CM_11_18_ok : covM (Nat.blt 18 survO.length) (survM.getD 11 default).1 (survB.getD 18 default).1 (survM.getD 11 default).2.2
      (survB.getD 18 default).2.2 CM_11_18 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 18 default).2.2 CM_11_18 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_18, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_18_0
  · exact VM_11_18_1

def EM_11_19_0 : PEnt := ([0, 2, 3, 1, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_19_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 19 default).2.2
    EM_11_19_0.1 true (samePerms.contains EM_11_19_0.1) EM_11_19_0.2.1 EM_11_19_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_19_1 : PEnt := ([0, 3, 2, 1, 4], none,
  [.signedAdd 16 [0, 1] (some (0, 2, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 12 [0, 2] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 17 [0, 2] none 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 2] (some (4, 3, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 19 [0, 2] (some (0, 2, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 17 [0, 3] (some (2, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 16]]⟩⟩])
theorem VM_11_19_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 19 default).2.2
    EM_11_19_1.1 true (samePerms.contains EM_11_19_1.1) EM_11_19_1.2.1 EM_11_19_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_19_2 : PEnt := ([2, 0, 3, 4, 1], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_19_2 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 19 default).2.2
    EM_11_19_2.1 true (samePerms.contains EM_11_19_2.1) EM_11_19_2.2.1 EM_11_19_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_19_3 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 1, 2)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[1, 0], [[], [2, 5]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [2, 5, 4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_19_3 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 19 default).2.2
    EM_11_19_3.1 true (samePerms.contains EM_11_19_3.1) EM_11_19_3.2.1 EM_11_19_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_19_4 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 1, 2)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[1, 0], [[], [2, 5]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [2, 5, 4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_19_4 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 19 default).2.2
    EM_11_19_4.1 true (samePerms.contains EM_11_19_4.1) EM_11_19_4.2.1 EM_11_19_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_19_5 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_19_5 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 19 default).2.2
    EM_11_19_5.1 true (samePerms.contains EM_11_19_5.1) EM_11_19_5.2.1 EM_11_19_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_19_6 : PEnt := ([3, 0, 2, 1, 4], none,
  [.signedAdd 14 [0, 2] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 1 [0, 4] (some (3, 1, 0)) 2 2 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 16 [0, 4] (some (3, 2, 3)) 2 6 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 19 [0, 4] (some (3, 2, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 5] (some (4, 1, 3)) 3 7 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [3]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 16 [0, 5] (some (2, 3, 3)) 2 6 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 19 [0, 5] (some (4, 0, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedAdd 19 [0, 5] (some (4, 3, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 14 [0, 8] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [6]]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 1 [0, 10] (some (3, 1, 0)) 2 2 ⟨⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 16 [0, 10] (some (3, 2, 3)) 2 6 ⟨⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 19 [0, 10] (some (3, 2, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [8]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 14 [0, 11] (some (4, 1, 3)) 3 7 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 19 [0, 11] (some (4, 0, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 63, [[]]⟩],
    .signedAdd 19 [0, 11] (some (4, 3, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 2 [1, 3] (some (3, 4, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [4, 2]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 8 [1, 3] (some (3, 4, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [4, 7]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 17 [1, 3] (some (1, 2, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 16]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 10 [1, 4] (some (1, 0, 0)) 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[15], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 4 [1, 10] (some (1, 0, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[12], [8]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 5 [1, 14] (some (0, 2, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[1, 0], [[], [19]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 11 [1, 14] (some (0, 2, 2)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[1, 0], [[], [21]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 4 [1, 15] (some (1, 2, 2)) ⟨⟨[1, 0], [[], [12, 2]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_19_6 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 19 default).2.2
    EM_11_19_6.1 true (samePerms.contains EM_11_19_6.1) EM_11_19_6.2.1 EM_11_19_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_19_7 : PEnt := ([3, 2, 0, 1, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_19_7 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 19 default).2.2
    EM_11_19_7.1 true (samePerms.contains EM_11_19_7.1) EM_11_19_7.2.1 EM_11_19_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_19_8 : PEnt := ([3, 2, 0, 4, 1], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_19_8 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 19 default).2.2
    EM_11_19_8.1 true (samePerms.contains EM_11_19_8.1) EM_11_19_8.2.1 EM_11_19_8.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_19_9 : PEnt := ([3, 2, 4, 1, 0], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_19_9 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 19 default).2.2
    EM_11_19_9.1 true (samePerms.contains EM_11_19_9.1) EM_11_19_9.2.1 EM_11_19_9.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_19 : List PEnt := [EM_11_19_0, EM_11_19_1, EM_11_19_2, EM_11_19_3, EM_11_19_4, EM_11_19_5, EM_11_19_6, EM_11_19_7, EM_11_19_8, EM_11_19_9]

theorem CM_11_19_ok : covM (Nat.blt 19 survO.length) (survM.getD 11 default).1 (survB.getD 19 default).1 (survM.getD 11 default).2.2
      (survB.getD 19 default).2.2 CM_11_19 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 19 default).2.2 CM_11_19 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_19, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_11_19_0
  · exact VM_11_19_1
  · exact VM_11_19_2
  · exact VM_11_19_3
  · exact VM_11_19_4
  · exact VM_11_19_5
  · exact VM_11_19_6
  · exact VM_11_19_7
  · exact VM_11_19_8
  · exact VM_11_19_9

end P20.E138
