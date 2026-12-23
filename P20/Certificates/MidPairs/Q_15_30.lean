module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_15_30_0 : PEnt := ([1, 4, 0, 3, 2], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_30_0 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 30 default).2.2
    EM_15_30_0.1 true (samePerms.contains EM_15_30_0.1) EM_15_30_0.2.1 EM_15_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_30_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_30_1 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 30 default).2.2
    EM_15_30_1.1 true (samePerms.contains EM_15_30_1.1) EM_15_30_1.2.1 EM_15_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_30_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 2 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 1] (some (0, 4, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (3, 4, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [17]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_15_30_2 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 30 default).2.2
    EM_15_30_2.1 true (samePerms.contains EM_15_30_2.1) EM_15_30_2.2.1 EM_15_30_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_30_3 : PEnt := ([2, 3, 1, 4, 0], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_30_3 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 30 default).2.2
    EM_15_30_3.1 true (samePerms.contains EM_15_30_3.1) EM_15_30_3.2.1 EM_15_30_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_30_4 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_30_4 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 30 default).2.2
    EM_15_30_4.1 true (samePerms.contains EM_15_30_4.1) EM_15_30_4.2.1 EM_15_30_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_30_5 : PEnt := ([4, 3, 1, 2, 0], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_30_5 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 30 default).2.2
    EM_15_30_5.1 true (samePerms.contains EM_15_30_5.1) EM_15_30_5.2.1 EM_15_30_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_15_30 : List PEnt := [EM_15_30_0, EM_15_30_1, EM_15_30_2, EM_15_30_3, EM_15_30_4, EM_15_30_5]

theorem CM_15_30_ok : covM (Nat.blt 30 survO.length) (survM.getD 15 default).1 (survB.getD 30 default).1 (survM.getD 15 default).2.2
      (survB.getD 30 default).2.2 CM_15_30 = true ∧
    ValidM (survM.getD 15 default).2.2 (survB.getD 30 default).2.2 CM_15_30 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_15_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_15_30_0
  · exact VM_15_30_1
  · exact VM_15_30_2
  · exact VM_15_30_3
  · exact VM_15_30_4
  · exact VM_15_30_5

def EM_15_31_0 : PEnt := ([1, 4, 0, 3, 2], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_31_0 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 31 default).2.2
    EM_15_31_0.1 true (samePerms.contains EM_15_31_0.1) EM_15_31_0.2.1 EM_15_31_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_31_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_31_1 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 31 default).2.2
    EM_15_31_1.1 true (samePerms.contains EM_15_31_1.1) EM_15_31_1.2.1 EM_15_31_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_31_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 2 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 1] (some (0, 4, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (3, 4, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 4, 0)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [17]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_15_31_2 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 31 default).2.2
    EM_15_31_2.1 true (samePerms.contains EM_15_31_2.1) EM_15_31_2.2.1 EM_15_31_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_31_3 : PEnt := ([2, 3, 1, 4, 0], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_31_3 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 31 default).2.2
    EM_15_31_3.1 true (samePerms.contains EM_15_31_3.1) EM_15_31_3.2.1 EM_15_31_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_31_4 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_31_4 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 31 default).2.2
    EM_15_31_4.1 true (samePerms.contains EM_15_31_4.1) EM_15_31_4.2.1 EM_15_31_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_31_5 : PEnt := ([4, 3, 1, 2, 0], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_31_5 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 31 default).2.2
    EM_15_31_5.1 true (samePerms.contains EM_15_31_5.1) EM_15_31_5.2.1 EM_15_31_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_15_31 : List PEnt := [EM_15_31_0, EM_15_31_1, EM_15_31_2, EM_15_31_3, EM_15_31_4, EM_15_31_5]

theorem CM_15_31_ok : covM (Nat.blt 31 survO.length) (survM.getD 15 default).1 (survB.getD 31 default).1 (survM.getD 15 default).2.2
      (survB.getD 31 default).2.2 CM_15_31 = true ∧
    ValidM (survM.getD 15 default).2.2 (survB.getD 31 default).2.2 CM_15_31 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_15_31, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_15_31_0
  · exact VM_15_31_1
  · exact VM_15_31_2
  · exact VM_15_31_3
  · exact VM_15_31_4
  · exact VM_15_31_5

end P20.E138
