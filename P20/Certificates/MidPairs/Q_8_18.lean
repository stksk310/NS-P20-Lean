module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_8_46_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_46_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 46 default).2.2
    EM_8_46_0.1 true (samePerms.contains EM_8_46_0.1) EM_8_46_0.2.1 EM_8_46_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_46_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_46_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 46 default).2.2
    EM_8_46_1.1 true (samePerms.contains EM_8_46_1.1) EM_8_46_1.2.1 EM_8_46_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_46 : List PEnt := [EM_8_46_0, EM_8_46_1]

theorem CM_8_46_ok : covM (Nat.blt 46 survO.length) (survM.getD 8 default).1 (survB.getD 46 default).1 (survM.getD 8 default).2.2
      (survB.getD 46 default).2.2 CM_8_46 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 46 default).2.2 CM_8_46 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_46, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_46_0
  · exact VM_8_46_1

def EM_8_47_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_47_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 47 default).2.2
    EM_8_47_0.1 true (samePerms.contains EM_8_47_0.1) EM_8_47_0.2.1 EM_8_47_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_47_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_47_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 47 default).2.2
    EM_8_47_1.1 true (samePerms.contains EM_8_47_1.1) EM_8_47_1.2.1 EM_8_47_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_47 : List PEnt := [EM_8_47_0, EM_8_47_1]

theorem CM_8_47_ok : covM (Nat.blt 47 survO.length) (survM.getD 8 default).1 (survB.getD 47 default).1 (survM.getD 8 default).2.2
      (survB.getD 47 default).2.2 CM_8_47 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 47 default).2.2 CM_8_47 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_47, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_47_0
  · exact VM_8_47_1

def EM_8_48_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_48_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 48 default).2.2
    EM_8_48_0.1 true (samePerms.contains EM_8_48_0.1) EM_8_48_0.2.1 EM_8_48_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_48_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_48_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 48 default).2.2
    EM_8_48_1.1 true (samePerms.contains EM_8_48_1.1) EM_8_48_1.2.1 EM_8_48_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_48 : List PEnt := [EM_8_48_0, EM_8_48_1]

theorem CM_8_48_ok : covM (Nat.blt 48 survO.length) (survM.getD 8 default).1 (survB.getD 48 default).1 (survM.getD 8 default).2.2
      (survB.getD 48 default).2.2 CM_8_48 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 48 default).2.2 CM_8_48 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_48, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_48_0
  · exact VM_8_48_1

def EM_8_49_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_49_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 49 default).2.2
    EM_8_49_0.1 true (samePerms.contains EM_8_49_0.1) EM_8_49_0.2.1 EM_8_49_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_49_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_49_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 49 default).2.2
    EM_8_49_1.1 true (samePerms.contains EM_8_49_1.1) EM_8_49_1.2.1 EM_8_49_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_49 : List PEnt := [EM_8_49_0, EM_8_49_1]

theorem CM_8_49_ok : covM (Nat.blt 49 survO.length) (survM.getD 8 default).1 (survB.getD 49 default).1 (survM.getD 8 default).2.2
      (survB.getD 49 default).2.2 CM_8_49 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 49 default).2.2 CM_8_49 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_49, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_49_0
  · exact VM_8_49_1

def EM_8_50_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_50_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 50 default).2.2
    EM_8_50_0.1 true (samePerms.contains EM_8_50_0.1) EM_8_50_0.2.1 EM_8_50_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_50_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_50_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 50 default).2.2
    EM_8_50_1.1 true (samePerms.contains EM_8_50_1.1) EM_8_50_1.2.1 EM_8_50_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_50 : List PEnt := [EM_8_50_0, EM_8_50_1]

theorem CM_8_50_ok : covM (Nat.blt 50 survO.length) (survM.getD 8 default).1 (survB.getD 50 default).1 (survM.getD 8 default).2.2
      (survB.getD 50 default).2.2 CM_8_50 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 50 default).2.2 CM_8_50 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_50, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_50_0
  · exact VM_8_50_1

def EM_8_51_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [12, 10]])
theorem VM_8_51_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 51 default).2.2
    EM_8_51_0.1 true (samePerms.contains EM_8_51_0.1) EM_8_51_0.2.1 EM_8_51_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_51_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_51_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 51 default).2.2
    EM_8_51_1.1 true (samePerms.contains EM_8_51_1.1) EM_8_51_1.2.1 EM_8_51_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_51 : List PEnt := [EM_8_51_0, EM_8_51_1]

theorem CM_8_51_ok : covM (Nat.blt 51 survO.length) (survM.getD 8 default).1 (survB.getD 51 default).1 (survM.getD 8 default).2.2
      (survB.getD 51 default).2.2 CM_8_51 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 51 default).2.2 CM_8_51 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_51, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_51_0
  · exact VM_8_51_1

end P20.E138
