module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_39_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_39_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 39 default).2.2
    EM_0_39_0.1 true (samePerms.contains EM_0_39_0.1) EM_0_39_0.2.1 EM_0_39_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_39_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_39_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 39 default).2.2
    EM_0_39_1.1 true (samePerms.contains EM_0_39_1.1) EM_0_39_1.2.1 EM_0_39_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_39 : List PEnt := [EM_0_39_0, EM_0_39_1]

theorem CM_0_39_ok : covM (Nat.blt 39 survO.length) (survM.getD 0 default).1 (survB.getD 39 default).1 (survM.getD 0 default).2.2
      (survB.getD 39 default).2.2 CM_0_39 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 39 default).2.2 CM_0_39 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_39, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_39_0
  · exact VM_0_39_1

def EM_0_40_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 1 1 [25, 23]])
theorem VM_0_40_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 40 default).2.2
    EM_0_40_0.1 true (samePerms.contains EM_0_40_0.1) EM_0_40_0.2.1 EM_0_40_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_40_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 1 1 [23, 21]])
theorem VM_0_40_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 40 default).2.2
    EM_0_40_1.1 true (samePerms.contains EM_0_40_1.1) EM_0_40_1.2.1 EM_0_40_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_40 : List PEnt := [EM_0_40_0, EM_0_40_1]

theorem CM_0_40_ok : covM (Nat.blt 40 survO.length) (survM.getD 0 default).1 (survB.getD 40 default).1 (survM.getD 0 default).2.2
      (survB.getD 40 default).2.2 CM_0_40 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 40 default).2.2 CM_0_40 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_40, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_40_0
  · exact VM_0_40_1

def EM_0_41_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_41_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 41 default).2.2
    EM_0_41_0.1 true (samePerms.contains EM_0_41_0.1) EM_0_41_0.2.1 EM_0_41_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_41_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_41_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 41 default).2.2
    EM_0_41_1.1 true (samePerms.contains EM_0_41_1.1) EM_0_41_1.2.1 EM_0_41_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_41 : List PEnt := [EM_0_41_0, EM_0_41_1]

theorem CM_0_41_ok : covM (Nat.blt 41 survO.length) (survM.getD 0 default).1 (survB.getD 41 default).1 (survM.getD 0 default).2.2
      (survB.getD 41 default).2.2 CM_0_41 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 41 default).2.2 CM_0_41 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_41, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_41_0
  · exact VM_0_41_1

def EM_0_42_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_42_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 42 default).2.2
    EM_0_42_0.1 true (samePerms.contains EM_0_42_0.1) EM_0_42_0.2.1 EM_0_42_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_42_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 20 [0, 1] (some (0, 1, 2)) 1 11 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 13]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 4, 2)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 23], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 18 [0, 2] (some (0, 3, 0)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 6 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[10], [2]]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 2 [0, 8] (some (0, 3, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 9] none 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], [13]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[10], [4]]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedAdd 17 [0, 12] (some (0, 1, 2)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [9]]⟩, ⟨(some 1), 6, 65, [[]]⟩],
    .signedEnd 1 [0, 13] (some (0, 1, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [8, 3]]⟩⟩])
theorem VM_0_42_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 42 default).2.2
    EM_0_42_1.1 true (samePerms.contains EM_0_42_1.1) EM_0_42_1.2.1 EM_0_42_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_42 : List PEnt := [EM_0_42_0, EM_0_42_1]

theorem CM_0_42_ok : covM (Nat.blt 42 survO.length) (survM.getD 0 default).1 (survB.getD 42 default).1 (survM.getD 0 default).2.2
      (survB.getD 42 default).2.2 CM_0_42 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 42 default).2.2 CM_0_42 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_42, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_42_0
  · exact VM_0_42_1

def EM_0_43_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_43_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 43 default).2.2
    EM_0_43_0.1 true (samePerms.contains EM_0_43_0.1) EM_0_43_0.2.1 EM_0_43_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_43_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 20 [0, 1] (some (0, 1, 2)) 1 12 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 13]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 4, 2)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 25], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 18 [0, 2] (some (0, 3, 0)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 23], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 6 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[8], [2]]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 16 [0, 4] none 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [2]]⟩],
    .signedAdd 2 [0, 8] (some (0, 3, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 9] none 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], [13]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[8], [4]]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedAdd 17 [0, 12] (some (0, 1, 2)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [9]]⟩, ⟨(some 1), 6, 65, [[]]⟩],
    .signedEnd 1 [0, 13] (some (0, 1, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [8, 3]]⟩⟩])
theorem VM_0_43_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 43 default).2.2
    EM_0_43_1.1 true (samePerms.contains EM_0_43_1.1) EM_0_43_1.2.1 EM_0_43_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_43 : List PEnt := [EM_0_43_0, EM_0_43_1]

theorem CM_0_43_ok : covM (Nat.blt 43 survO.length) (survM.getD 0 default).1 (survB.getD 43 default).1 (survM.getD 0 default).2.2
      (survB.getD 43 default).2.2 CM_0_43 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 43 default).2.2 CM_0_43 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_43, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_43_0
  · exact VM_0_43_1

def EM_0_44_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_44_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 44 default).2.2
    EM_0_44_0.1 true (samePerms.contains EM_0_44_0.1) EM_0_44_0.2.1 EM_0_44_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_44_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 19 [0, 1] (some (0, 1, 2)) 1 11 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 13]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 4, 2)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 23], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 2] (some (0, 3, 0)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 6 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[8], [2]]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 2 [0, 8] (some (0, 3, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 9] none 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], [13]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[8], [4]]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedEnd 1 [0, 13] (some (0, 1, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [8, 3]]⟩⟩])
theorem VM_0_44_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 44 default).2.2
    EM_0_44_1.1 true (samePerms.contains EM_0_44_1.1) EM_0_44_1.2.1 EM_0_44_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_44 : List PEnt := [EM_0_44_0, EM_0_44_1]

theorem CM_0_44_ok : covM (Nat.blt 44 survO.length) (survM.getD 0 default).1 (survB.getD 44 default).1 (survM.getD 0 default).2.2
      (survB.getD 44 default).2.2 CM_0_44 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 44 default).2.2 CM_0_44 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_44, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_44_0
  · exact VM_0_44_1

end P20.E138
