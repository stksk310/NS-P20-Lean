module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_10_46_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_46_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 46 default).2.2
    EM_10_46_0.1 true (samePerms.contains EM_10_46_0.1) EM_10_46_0.2.1 EM_10_46_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_46_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 3, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_46_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 46 default).2.2
    EM_10_46_1.1 true (samePerms.contains EM_10_46_1.1) EM_10_46_1.2.1 EM_10_46_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_46 : List PEnt := [EM_10_46_0, EM_10_46_1]

theorem CM_10_46_ok : covM (Nat.blt 46 survO.length) (survM.getD 10 default).1 (survB.getD 46 default).1 (survM.getD 10 default).2.2
      (survB.getD 46 default).2.2 CM_10_46 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 46 default).2.2 CM_10_46 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_46, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_46_0
  · exact VM_10_46_1

def EM_10_47_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_47_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 47 default).2.2
    EM_10_47_0.1 true (samePerms.contains EM_10_47_0.1) EM_10_47_0.2.1 EM_10_47_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_47_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_47_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 47 default).2.2
    EM_10_47_1.1 true (samePerms.contains EM_10_47_1.1) EM_10_47_1.2.1 EM_10_47_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_47 : List PEnt := [EM_10_47_0, EM_10_47_1]

theorem CM_10_47_ok : covM (Nat.blt 47 survO.length) (survM.getD 10 default).1 (survB.getD 47 default).1 (survM.getD 10 default).2.2
      (survB.getD 47 default).2.2 CM_10_47 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 47 default).2.2 CM_10_47 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_47, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_47_0
  · exact VM_10_47_1

def EM_10_48_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_48_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 48 default).2.2
    EM_10_48_0.1 true (samePerms.contains EM_10_48_0.1) EM_10_48_0.2.1 EM_10_48_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_48_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_48_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 48 default).2.2
    EM_10_48_1.1 true (samePerms.contains EM_10_48_1.1) EM_10_48_1.2.1 EM_10_48_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_48 : List PEnt := [EM_10_48_0, EM_10_48_1]

theorem CM_10_48_ok : covM (Nat.blt 48 survO.length) (survM.getD 10 default).1 (survB.getD 48 default).1 (survM.getD 10 default).2.2
      (survB.getD 48 default).2.2 CM_10_48 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 48 default).2.2 CM_10_48 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_48, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_48_0
  · exact VM_10_48_1

def EM_10_49_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_49_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 49 default).2.2
    EM_10_49_0.1 true (samePerms.contains EM_10_49_0.1) EM_10_49_0.2.1 EM_10_49_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_49_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_49_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 49 default).2.2
    EM_10_49_1.1 true (samePerms.contains EM_10_49_1.1) EM_10_49_1.2.1 EM_10_49_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_49 : List PEnt := [EM_10_49_0, EM_10_49_1]

theorem CM_10_49_ok : covM (Nat.blt 49 survO.length) (survM.getD 10 default).1 (survB.getD 49 default).1 (survM.getD 10 default).2.2
      (survB.getD 49 default).2.2 CM_10_49 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 49 default).2.2 CM_10_49 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_49, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_49_0
  · exact VM_10_49_1

def EM_10_50_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_50_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 50 default).2.2
    EM_10_50_0.1 true (samePerms.contains EM_10_50_0.1) EM_10_50_0.2.1 EM_10_50_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_50_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_50_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 50 default).2.2
    EM_10_50_1.1 true (samePerms.contains EM_10_50_1.1) EM_10_50_1.2.1 EM_10_50_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_50 : List PEnt := [EM_10_50_0, EM_10_50_1]

theorem CM_10_50_ok : covM (Nat.blt 50 survO.length) (survM.getD 10 default).1 (survB.getD 50 default).1 (survM.getD 10 default).2.2
      (survB.getD 50 default).2.2 CM_10_50 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 50 default).2.2 CM_10_50 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_50, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_50_0
  · exact VM_10_50_1

def EM_10_51_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [16, 14]])
theorem VM_10_51_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 51 default).2.2
    EM_10_51_0.1 true (samePerms.contains EM_10_51_0.1) EM_10_51_0.2.1 EM_10_51_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_51_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_51_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 51 default).2.2
    EM_10_51_1.1 true (samePerms.contains EM_10_51_1.1) EM_10_51_1.2.1 EM_10_51_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_51 : List PEnt := [EM_10_51_0, EM_10_51_1]

theorem CM_10_51_ok : covM (Nat.blt 51 survO.length) (survM.getD 10 default).1 (survB.getD 51 default).1 (survM.getD 10 default).2.2
      (survB.getD 51 default).2.2 CM_10_51 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 51 default).2.2 CM_10_51 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_51, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_51_0
  · exact VM_10_51_1

end P20.E138
