module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_9_61_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [18, 16]])
theorem VM_9_61_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 61 default).2.2
    EM_9_61_0.1 true (samePerms.contains EM_9_61_0.1) EM_9_61_0.2.1 EM_9_61_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_61_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [18, 16]])
theorem VM_9_61_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 61 default).2.2
    EM_9_61_1.1 true (samePerms.contains EM_9_61_1.1) EM_9_61_1.2.1 EM_9_61_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_61 : List PEnt := [EM_9_61_0, EM_9_61_1]

theorem CM_9_61_ok : covM (Nat.blt 61 survO.length) (survM.getD 9 default).1 (survB.getD 61 default).1 (survM.getD 9 default).2.2
      (survB.getD 61 default).2.2 CM_9_61 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 61 default).2.2 CM_9_61 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_61, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_61_0
  · exact VM_9_61_1

def EM_9_62_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 3, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_9_62_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 62 default).2.2
    EM_9_62_0.1 true (samePerms.contains EM_9_62_0.1) EM_9_62_0.2.1 EM_9_62_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_62_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_62_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 62 default).2.2
    EM_9_62_1.1 true (samePerms.contains EM_9_62_1.1) EM_9_62_1.2.1 EM_9_62_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_62 : List PEnt := [EM_9_62_0, EM_9_62_1]

theorem CM_9_62_ok : covM (Nat.blt 62 survO.length) (survM.getD 9 default).1 (survB.getD 62 default).1 (survM.getD 9 default).2.2
      (survB.getD 62 default).2.2 CM_9_62 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 62 default).2.2 CM_9_62 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_62, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_62_0
  · exact VM_9_62_1

def EM_9_63_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_9_63_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 63 default).2.2
    EM_9_63_0.1 true (samePerms.contains EM_9_63_0.1) EM_9_63_0.2.1 EM_9_63_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_63_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_9_63_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 63 default).2.2
    EM_9_63_1.1 true (samePerms.contains EM_9_63_1.1) EM_9_63_1.2.1 EM_9_63_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_63 : List PEnt := [EM_9_63_0, EM_9_63_1]

theorem CM_9_63_ok : covM (Nat.blt 63 survO.length) (survM.getD 9 default).1 (survB.getD 63 default).1 (survM.getD 9 default).2.2
      (survB.getD 63 default).2.2 CM_9_63 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 63 default).2.2 CM_9_63 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_63, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_63_0
  · exact VM_9_63_1

def EM_9_64_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [18, 16]])
theorem VM_9_64_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 64 default).2.2
    EM_9_64_0.1 true (samePerms.contains EM_9_64_0.1) EM_9_64_0.2.1 EM_9_64_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_64_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [18, 16]])
theorem VM_9_64_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 64 default).2.2
    EM_9_64_1.1 true (samePerms.contains EM_9_64_1.1) EM_9_64_1.2.1 EM_9_64_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_64 : List PEnt := [EM_9_64_0, EM_9_64_1]

theorem CM_9_64_ok : covM (Nat.blt 64 survO.length) (survM.getD 9 default).1 (survB.getD 64 default).1 (survM.getD 9 default).2.2
      (survB.getD 64 default).2.2 CM_9_64 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 64 default).2.2 CM_9_64 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_64, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_64_0
  · exact VM_9_64_1

def EM_9_65_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_9_65_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 65 default).2.2
    EM_9_65_0.1 true (samePerms.contains EM_9_65_0.1) EM_9_65_0.2.1 EM_9_65_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_65_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_9_65_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 65 default).2.2
    EM_9_65_1.1 true (samePerms.contains EM_9_65_1.1) EM_9_65_1.2.1 EM_9_65_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_65 : List PEnt := [EM_9_65_0, EM_9_65_1]

theorem CM_9_65_ok : covM (Nat.blt 65 survO.length) (survM.getD 9 default).1 (survB.getD 65 default).1 (survM.getD 9 default).2.2
      (survB.getD 65 default).2.2 CM_9_65 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 65 default).2.2 CM_9_65 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_65, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_65_0
  · exact VM_9_65_1

def EM_9_66_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [18, 16]])
theorem VM_9_66_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 66 default).2.2
    EM_9_66_0.1 true (samePerms.contains EM_9_66_0.1) EM_9_66_0.2.1 EM_9_66_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_66_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [18, 16]])
theorem VM_9_66_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 66 default).2.2
    EM_9_66_1.1 true (samePerms.contains EM_9_66_1.1) EM_9_66_1.2.1 EM_9_66_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_66 : List PEnt := [EM_9_66_0, EM_9_66_1]

theorem CM_9_66_ok : covM (Nat.blt 66 survO.length) (survM.getD 9 default).1 (survB.getD 66 default).1 (survM.getD 9 default).2.2
      (survB.getD 66 default).2.2 CM_9_66 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 66 default).2.2 CM_9_66 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_66, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_66_0
  · exact VM_9_66_1

end P20.E138
