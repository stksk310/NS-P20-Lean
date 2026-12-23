module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_12_53_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_53_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 53 default).2.2
    EM_12_53_0.1 true (samePerms.contains EM_12_53_0.1) EM_12_53_0.2.1 EM_12_53_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_53_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_53_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 53 default).2.2
    EM_12_53_1.1 true (samePerms.contains EM_12_53_1.1) EM_12_53_1.2.1 EM_12_53_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_53 : List PEnt := [EM_12_53_0, EM_12_53_1]

theorem CM_12_53_ok : covM (Nat.blt 53 survO.length) (survM.getD 12 default).1 (survB.getD 53 default).1 (survM.getD 12 default).2.2
      (survB.getD 53 default).2.2 CM_12_53 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 53 default).2.2 CM_12_53 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_53, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_12_53_0
  · exact VM_12_53_1

def EM_12_54_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_54_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 54 default).2.2
    EM_12_54_0.1 true (samePerms.contains EM_12_54_0.1) EM_12_54_0.2.1 EM_12_54_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_54_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_54_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 54 default).2.2
    EM_12_54_1.1 true (samePerms.contains EM_12_54_1.1) EM_12_54_1.2.1 EM_12_54_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_54 : List PEnt := [EM_12_54_0, EM_12_54_1]

theorem CM_12_54_ok : covM (Nat.blt 54 survO.length) (survM.getD 12 default).1 (survB.getD 54 default).1 (survM.getD 12 default).2.2
      (survB.getD 54 default).2.2 CM_12_54 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 54 default).2.2 CM_12_54 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_54, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_12_54_0
  · exact VM_12_54_1

def EM_12_55_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_55_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 55 default).2.2
    EM_12_55_0.1 true (samePerms.contains EM_12_55_0.1) EM_12_55_0.2.1 EM_12_55_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_55_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_55_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 55 default).2.2
    EM_12_55_1.1 true (samePerms.contains EM_12_55_1.1) EM_12_55_1.2.1 EM_12_55_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_55 : List PEnt := [EM_12_55_0, EM_12_55_1]

theorem CM_12_55_ok : covM (Nat.blt 55 survO.length) (survM.getD 12 default).1 (survB.getD 55 default).1 (survM.getD 12 default).2.2
      (survB.getD 55 default).2.2 CM_12_55 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 55 default).2.2 CM_12_55 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_55, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_12_55_0
  · exact VM_12_55_1

def EM_12_56_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_56_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 56 default).2.2
    EM_12_56_0.1 true (samePerms.contains EM_12_56_0.1) EM_12_56_0.2.1 EM_12_56_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_56_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [20, 18]])
theorem VM_12_56_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 56 default).2.2
    EM_12_56_1.1 true (samePerms.contains EM_12_56_1.1) EM_12_56_1.2.1 EM_12_56_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_56 : List PEnt := [EM_12_56_0, EM_12_56_1]

theorem CM_12_56_ok : covM (Nat.blt 56 survO.length) (survM.getD 12 default).1 (survB.getD 56 default).1 (survM.getD 12 default).2.2
      (survB.getD 56 default).2.2 CM_12_56 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 56 default).2.2 CM_12_56 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_56, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_12_56_0
  · exact VM_12_56_1

def EM_12_57_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_57_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 57 default).2.2
    EM_12_57_0.1 true (samePerms.contains EM_12_57_0.1) EM_12_57_0.2.1 EM_12_57_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_57_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_57_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 57 default).2.2
    EM_12_57_1.1 true (samePerms.contains EM_12_57_1.1) EM_12_57_1.2.1 EM_12_57_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_57 : List PEnt := [EM_12_57_0, EM_12_57_1]

theorem CM_12_57_ok : covM (Nat.blt 57 survO.length) (survM.getD 12 default).1 (survB.getD 57 default).1 (survM.getD 12 default).2.2
      (survB.getD 57 default).2.2 CM_12_57 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 57 default).2.2 CM_12_57 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_57, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_12_57_0
  · exact VM_12_57_1

def EM_12_58_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_58_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 58 default).2.2
    EM_12_58_0.1 true (samePerms.contains EM_12_58_0.1) EM_12_58_0.2.1 EM_12_58_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_58_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_58_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 58 default).2.2
    EM_12_58_1.1 true (samePerms.contains EM_12_58_1.1) EM_12_58_1.2.1 EM_12_58_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_58 : List PEnt := [EM_12_58_0, EM_12_58_1]

theorem CM_12_58_ok : covM (Nat.blt 58 survO.length) (survM.getD 12 default).1 (survB.getD 58 default).1 (survM.getD 12 default).2.2
      (survB.getD 58 default).2.2 CM_12_58 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 58 default).2.2 CM_12_58 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_58, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_12_58_0
  · exact VM_12_58_1

end P20.E138
