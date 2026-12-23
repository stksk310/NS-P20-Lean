module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_45_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 17 [0, 1] (some (0, 2, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 10]]⟩⟩])
theorem VM_0_45_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 45 default).2.2
    EM_0_45_0.1 true (samePerms.contains EM_0_45_0.1) EM_0_45_0.2.1 EM_0_45_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_45_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 15 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 2] (some (0, 3, 0)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 9 [0, 3] none 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 2)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [2]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 6 [0, 4] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 2 [0, 5] (some (4, 1, 2)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [2]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 2 [0, 8] (some (0, 3, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 9] none 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], [13]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 4 [0, 9] (some (3, 4, 3)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], [13]]⟩, ⟨[0, 1], [[13], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 63, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 1, 2)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 6 [0, 10] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedAdd 12 [0, 13] (some (2, 4, 0)) 2 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [7]]⟩⟩ [⟨none, 0, 67, [[], [8]]⟩, ⟨(some 1), 5, 66, [[]]⟩],
    .signedAdd 2 [0, 16] (some (4, 1, 2)) 3 2 ⟨⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 6, 65, [[]]⟩],
    .signedAdd 3 [0, 16] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 6, 63, [[]]⟩],
    .signedAdd 3 [0, 16] (some (4, 1, 2)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 6, 64, [[]]⟩],
    .signedAdd 4 [0, 16] (some (0, 3, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[13], []]⟩, ⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 6, 64, [[]]⟩],
    .signedAdd 5 [0, 16] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 6, 65, [[]]⟩],
    .signedAdd 6 [0, 16] (some (4, 3, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 6, 63, [[]]⟩],
    .signedAdd 2 [0, 17] (some (0, 3, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], [20]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 7, 64, [[]]⟩],
    .signedAdd 1 [0, 18] (some (4, 1, 3)) 4 2 ⟨⟨[0, 1], [[], [6]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [11]]⟩, ⟨(some 1), 6, 66, [[]]⟩],
    .signedAdd 3 [0, 18] (some (2, 0, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [11]]⟩⟩ [⟨(some 1), 7, 64, [[]]⟩],
    .signedAdd 3 [0, 18] (some (2, 4, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [11]]⟩⟩ [⟨(some 1), 7, 65, [[]]⟩],
    .signedAdd 10 [0, 18] (some (2, 0, 3)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [11]]⟩⟩ [⟨(some 1), 7, 63, [[]]⟩],
    .signedAdd 10 [0, 18] (some (2, 1, 3)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [11]]⟩⟩ [⟨(some 1), 7, 64, [[]]⟩],
    .signedAdd 2 [0, 19] (some (2, 4, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [13]]⟩⟩ [⟨(some 1), 8, 65, [[]]⟩],
    .signedAdd 3 [0, 20] none 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], [22]]⟩, ⟨[0, 1], [[], [10]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 8, 65, [[]]⟩],
    .signedAdd 6 [0, 20] (some (3, 2, 0)) 2 0 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[2, 10], [22]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 6, 63, [[]]⟩],
    .signedAdd 10 [0, 20] (some (3, 4, 3)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[1], [22]]⟩, ⟨[0, 1], [[14], [10]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 8, 64, [[]]⟩],
    .signedAdd 3 [0, 21] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 9, 65, [[]]⟩],
    .signedAdd 6 [0, 21] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[], [8]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 7, 62, [[]]⟩],
    .signedAdd 10 [0, 21] (some (2, 0, 0)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[14], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 9, 64, [[]]⟩],
    .signedAdd 20 [0, 21] (some (4, 3, 3)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 23], []]⟩, ⟨[0, 1], [[17], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 9, 63, [[]]⟩],
    .signedEnd 5 [1, 2] (some (2, 4, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [15]]⟩, ⟨[0, 1], [[17], []]⟩⟩])
theorem VM_0_45_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 45 default).2.2
    EM_0_45_1.1 true (samePerms.contains EM_0_45_1.1) EM_0_45_1.2.1 EM_0_45_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_45 : List PEnt := [EM_0_45_0, EM_0_45_1]

theorem CM_0_45_ok : covM (Nat.blt 45 survO.length) (survM.getD 0 default).1 (survB.getD 45 default).1 (survM.getD 0 default).2.2
      (survB.getD 45 default).2.2 CM_0_45 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 45 default).2.2 CM_0_45 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_45, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_45_0
  · exact VM_0_45_1

def EM_0_46_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 4, 2)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 8 [0, 1] (some (3, 4, 2)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_46_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 46 default).2.2
    EM_0_46_0.1 true (samePerms.contains EM_0_46_0.1) EM_0_46_0.2.1 EM_0_46_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_46_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_46_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 46 default).2.2
    EM_0_46_1.1 true (samePerms.contains EM_0_46_1.1) EM_0_46_1.2.1 EM_0_46_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_46 : List PEnt := [EM_0_46_0, EM_0_46_1]

theorem CM_0_46_ok : covM (Nat.blt 46 survO.length) (survM.getD 0 default).1 (survB.getD 46 default).1 (survM.getD 0 default).2.2
      (survB.getD 46 default).2.2 CM_0_46 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 46 default).2.2 CM_0_46 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_46, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_46_0
  · exact VM_0_46_1

def EM_0_47_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_47_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 47 default).2.2
    EM_0_47_0.1 true (samePerms.contains EM_0_47_0.1) EM_0_47_0.2.1 EM_0_47_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_47_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_47_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 47 default).2.2
    EM_0_47_1.1 true (samePerms.contains EM_0_47_1.1) EM_0_47_1.2.1 EM_0_47_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_47 : List PEnt := [EM_0_47_0, EM_0_47_1]

theorem CM_0_47_ok : covM (Nat.blt 47 survO.length) (survM.getD 0 default).1 (survB.getD 47 default).1 (survM.getD 0 default).2.2
      (survB.getD 47 default).2.2 CM_0_47 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 47 default).2.2 CM_0_47 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_47, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_47_0
  · exact VM_0_47_1

def EM_0_48_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_48_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 48 default).2.2
    EM_0_48_0.1 true (samePerms.contains EM_0_48_0.1) EM_0_48_0.2.1 EM_0_48_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_48_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_48_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 48 default).2.2
    EM_0_48_1.1 true (samePerms.contains EM_0_48_1.1) EM_0_48_1.2.1 EM_0_48_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_48 : List PEnt := [EM_0_48_0, EM_0_48_1]

theorem CM_0_48_ok : covM (Nat.blt 48 survO.length) (survM.getD 0 default).1 (survB.getD 48 default).1 (survM.getD 0 default).2.2
      (survB.getD 48 default).2.2 CM_0_48 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 48 default).2.2 CM_0_48 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_48, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_48_0
  · exact VM_0_48_1

def EM_0_49_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_49_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 49 default).2.2
    EM_0_49_0.1 true (samePerms.contains EM_0_49_0.1) EM_0_49_0.2.1 EM_0_49_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_49_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_49_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 49 default).2.2
    EM_0_49_1.1 true (samePerms.contains EM_0_49_1.1) EM_0_49_1.2.1 EM_0_49_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_49 : List PEnt := [EM_0_49_0, EM_0_49_1]

theorem CM_0_49_ok : covM (Nat.blt 49 survO.length) (survM.getD 0 default).1 (survB.getD 49 default).1 (survM.getD 0 default).2.2
      (survB.getD 49 default).2.2 CM_0_49 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 49 default).2.2 CM_0_49 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_49, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_49_0
  · exact VM_0_49_1

def EM_0_50_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_50_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 50 default).2.2
    EM_0_50_0.1 true (samePerms.contains EM_0_50_0.1) EM_0_50_0.2.1 EM_0_50_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_50_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_50_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 50 default).2.2
    EM_0_50_1.1 true (samePerms.contains EM_0_50_1.1) EM_0_50_1.2.1 EM_0_50_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_50 : List PEnt := [EM_0_50_0, EM_0_50_1]

theorem CM_0_50_ok : covM (Nat.blt 50 survO.length) (survM.getD 0 default).1 (survB.getD 50 default).1 (survM.getD 0 default).2.2
      (survB.getD 50 default).2.2 CM_0_50 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 50 default).2.2 CM_0_50 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_50, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_50_0
  · exact VM_0_50_1

end P20.E138
