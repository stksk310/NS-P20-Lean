module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_1_41_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (3, 4, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (3, 1, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_1_41_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 41 default).2.2
    EM_1_41_0.1 true (samePerms.contains EM_1_41_0.1) EM_1_41_0.2.1 EM_1_41_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_41_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 10 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_1_41_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 41 default).2.2
    EM_1_41_1.1 true (samePerms.contains EM_1_41_1.1) EM_1_41_1.2.1 EM_1_41_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_41 : List PEnt := [EM_1_41_0, EM_1_41_1]

theorem CM_1_41_ok : covM (Nat.blt 41 survO.length) (survM.getD 1 default).1 (survB.getD 41 default).1 (survM.getD 1 default).2.2
      (survB.getD 41 default).2.2 CM_1_41 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 41 default).2.2 CM_1_41 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_41, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_41_0
  · exact VM_1_41_1

def EM_1_42_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (2, 4, 3)) 2 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 14 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 14 [0, 1] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩])
theorem VM_1_42_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 42 default).2.2
    EM_1_42_0.1 true (samePerms.contains EM_1_42_0.1) EM_1_42_0.2.1 EM_1_42_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_42_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 18 [0, 1] (some (0, 1, 2)) 1 11 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 17]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 4, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 23], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 7 [0, 2] (some (0, 3, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_1_42_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 42 default).2.2
    EM_1_42_1.1 true (samePerms.contains EM_1_42_1.1) EM_1_42_1.2.1 EM_1_42_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_42 : List PEnt := [EM_1_42_0, EM_1_42_1]

theorem CM_1_42_ok : covM (Nat.blt 42 survO.length) (survM.getD 1 default).1 (survB.getD 42 default).1 (survM.getD 1 default).2.2
      (survB.getD 42 default).2.2 CM_1_42 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 42 default).2.2 CM_1_42 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_42, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_42_0
  · exact VM_1_42_1

def EM_1_43_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (2, 4, 3)) 2 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 14 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 14 [0, 1] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩])
theorem VM_1_43_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 43 default).2.2
    EM_1_43_0.1 true (samePerms.contains EM_1_43_0.1) EM_1_43_0.2.1 EM_1_43_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_43_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 18 [0, 1] (some (0, 1, 2)) 1 12 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 17]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 4, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 25], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 7 [0, 2] (some (0, 3, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 23], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_1_43_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 43 default).2.2
    EM_1_43_1.1 true (samePerms.contains EM_1_43_1.1) EM_1_43_1.2.1 EM_1_43_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_43 : List PEnt := [EM_1_43_0, EM_1_43_1]

theorem CM_1_43_ok : covM (Nat.blt 43 survO.length) (survM.getD 1 default).1 (survB.getD 43 default).1 (survM.getD 1 default).2.2
      (survB.getD 43 default).2.2 CM_1_43 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 43 default).2.2 CM_1_43 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_43, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_43_0
  · exact VM_1_43_1

def EM_1_44_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (2, 4, 3)) 2 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 15 [0, 1] (some (0, 2, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 16]]⟩⟩])
theorem VM_1_44_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 44 default).2.2
    EM_1_44_0.1 true (samePerms.contains EM_1_44_0.1) EM_1_44_0.2.1 EM_1_44_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_44_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 17 [0, 1] (some (0, 1, 2)) 1 11 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 17]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 4, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 23], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 7 [0, 2] (some (0, 3, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 15 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_1_44_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 44 default).2.2
    EM_1_44_1.1 true (samePerms.contains EM_1_44_1.1) EM_1_44_1.2.1 EM_1_44_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_44 : List PEnt := [EM_1_44_0, EM_1_44_1]

theorem CM_1_44_ok : covM (Nat.blt 44 survO.length) (survM.getD 1 default).1 (survB.getD 44 default).1 (survM.getD 1 default).2.2
      (survB.getD 44 default).2.2 CM_1_44 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 44 default).2.2 CM_1_44 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_44, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_44_0
  · exact VM_1_44_1

def EM_1_45_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 15 [0, 1] (some (0, 2, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩])
theorem VM_1_45_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 45 default).2.2
    EM_1_45_0.1 true (samePerms.contains EM_1_45_0.1) EM_1_45_0.2.1 EM_1_45_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_45_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 13 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 7 [0, 2] (some (0, 3, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 15 [0, 2] (some (0, 3, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_1_45_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 45 default).2.2
    EM_1_45_1.1 true (samePerms.contains EM_1_45_1.1) EM_1_45_1.2.1 EM_1_45_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_45 : List PEnt := [EM_1_45_0, EM_1_45_1]

theorem CM_1_45_ok : covM (Nat.blt 45 survO.length) (survM.getD 1 default).1 (survB.getD 45 default).1 (survM.getD 1 default).2.2
      (survB.getD 45 default).2.2 CM_1_45 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 45 default).2.2 CM_1_45 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_45, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_45_0
  · exact VM_1_45_1

def EM_1_46_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 4, 2)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 7 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 10 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_1_46_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 46 default).2.2
    EM_1_46_0.1 true (samePerms.contains EM_1_46_0.1) EM_1_46_0.2.1 EM_1_46_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_46_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 15 [0, 1] (some (0, 2, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 23], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 16]]⟩⟩])
theorem VM_1_46_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 46 default).2.2
    EM_1_46_1.1 true (samePerms.contains EM_1_46_1.1) EM_1_46_1.2.1 EM_1_46_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_46 : List PEnt := [EM_1_46_0, EM_1_46_1]

theorem CM_1_46_ok : covM (Nat.blt 46 survO.length) (survM.getD 1 default).1 (survB.getD 46 default).1 (survM.getD 1 default).2.2
      (survB.getD 46 default).2.2 CM_1_46 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 46 default).2.2 CM_1_46 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_46, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_46_0
  · exact VM_1_46_1

end P20.E138
