module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_5_63_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [10, 8]])
theorem VM_5_63_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 63 default).2.2
    EM_5_63_0.1 true (samePerms.contains EM_5_63_0.1) EM_5_63_0.2.1 EM_5_63_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_63_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [10, 8]])
theorem VM_5_63_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 63 default).2.2
    EM_5_63_1.1 true (samePerms.contains EM_5_63_1.1) EM_5_63_1.2.1 EM_5_63_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_63 : List PEnt := [EM_5_63_0, EM_5_63_1]

theorem CM_5_63_ok : covM (Nat.blt 63 survO.length) (survM.getD 5 default).1 (survB.getD 63 default).1 (survM.getD 5 default).2.2
      (survB.getD 63 default).2.2 CM_5_63 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 63 default).2.2 CM_5_63 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_63, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_63_0
  · exact VM_5_63_1

def EM_5_64_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_5_64_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 64 default).2.2
    EM_5_64_0.1 true (samePerms.contains EM_5_64_0.1) EM_5_64_0.2.1 EM_5_64_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_64_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_5_64_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 64 default).2.2
    EM_5_64_1.1 true (samePerms.contains EM_5_64_1.1) EM_5_64_1.2.1 EM_5_64_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_64 : List PEnt := [EM_5_64_0, EM_5_64_1]

theorem CM_5_64_ok : covM (Nat.blt 64 survO.length) (survM.getD 5 default).1 (survB.getD 64 default).1 (survM.getD 5 default).2.2
      (survB.getD 64 default).2.2 CM_5_64 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 64 default).2.2 CM_5_64 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_64, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_64_0
  · exact VM_5_64_1

def EM_5_65_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [10, 8]])
theorem VM_5_65_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 65 default).2.2
    EM_5_65_0.1 true (samePerms.contains EM_5_65_0.1) EM_5_65_0.2.1 EM_5_65_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_65_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [10, 8]])
theorem VM_5_65_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 65 default).2.2
    EM_5_65_1.1 true (samePerms.contains EM_5_65_1.1) EM_5_65_1.2.1 EM_5_65_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_65 : List PEnt := [EM_5_65_0, EM_5_65_1]

theorem CM_5_65_ok : covM (Nat.blt 65 survO.length) (survM.getD 5 default).1 (survB.getD 65 default).1 (survM.getD 5 default).2.2
      (survB.getD 65 default).2.2 CM_5_65 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 65 default).2.2 CM_5_65 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_65, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_65_0
  · exact VM_5_65_1

def EM_5_66_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_5_66_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 66 default).2.2
    EM_5_66_0.1 true (samePerms.contains EM_5_66_0.1) EM_5_66_0.2.1 EM_5_66_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_66_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_5_66_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 66 default).2.2
    EM_5_66_1.1 true (samePerms.contains EM_5_66_1.1) EM_5_66_1.2.1 EM_5_66_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_66 : List PEnt := [EM_5_66_0, EM_5_66_1]

theorem CM_5_66_ok : covM (Nat.blt 66 survO.length) (survM.getD 5 default).1 (survB.getD 66 default).1 (survM.getD 5 default).2.2
      (survB.getD 66 default).2.2 CM_5_66 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 66 default).2.2 CM_5_66 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_66, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_66_0
  · exact VM_5_66_1

def EM_5_67_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 6 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_67_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 67 default).2.2
    EM_5_67_0.1 true (samePerms.contains EM_5_67_0.1) EM_5_67_0.2.1 EM_5_67_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_67_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 6 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_67_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 67 default).2.2
    EM_5_67_1.1 true (samePerms.contains EM_5_67_1.1) EM_5_67_1.2.1 EM_5_67_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_67 : List PEnt := [EM_5_67_0, EM_5_67_1]

theorem CM_5_67_ok : covM (Nat.blt 67 survO.length) (survM.getD 5 default).1 (survB.getD 67 default).1 (survM.getD 5 default).2.2
      (survB.getD 67 default).2.2 CM_5_67 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 67 default).2.2 CM_5_67 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_67, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_67_0
  · exact VM_5_67_1

def EM_5_68_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [10, 8]])
theorem VM_5_68_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 68 default).2.2
    EM_5_68_0.1 true (samePerms.contains EM_5_68_0.1) EM_5_68_0.2.1 EM_5_68_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_68_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [10, 8]])
theorem VM_5_68_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 68 default).2.2
    EM_5_68_1.1 true (samePerms.contains EM_5_68_1.1) EM_5_68_1.2.1 EM_5_68_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_68 : List PEnt := [EM_5_68_0, EM_5_68_1]

theorem CM_5_68_ok : covM (Nat.blt 68 survO.length) (survM.getD 5 default).1 (survB.getD 68 default).1 (survM.getD 5 default).2.2
      (survB.getD 68 default).2.2 CM_5_68 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 68 default).2.2 CM_5_68 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_68, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_68_0
  · exact VM_5_68_1

end P20.E138
