module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_2_49_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_49_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 49 default).2.2
    EM_2_49_0.1 true (samePerms.contains EM_2_49_0.1) EM_2_49_0.2.1 EM_2_49_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_49_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_49_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 49 default).2.2
    EM_2_49_1.1 true (samePerms.contains EM_2_49_1.1) EM_2_49_1.2.1 EM_2_49_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_49 : List PEnt := [EM_2_49_0, EM_2_49_1]

theorem CM_2_49_ok : covM (Nat.blt 49 survO.length) (survM.getD 2 default).1 (survB.getD 49 default).1 (survM.getD 2 default).2.2
      (survB.getD 49 default).2.2 CM_2_49 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 49 default).2.2 CM_2_49 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_49, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_49_0
  · exact VM_2_49_1

def EM_2_50_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_50_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 50 default).2.2
    EM_2_50_0.1 true (samePerms.contains EM_2_50_0.1) EM_2_50_0.2.1 EM_2_50_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_50_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_50_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 50 default).2.2
    EM_2_50_1.1 true (samePerms.contains EM_2_50_1.1) EM_2_50_1.2.1 EM_2_50_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_50 : List PEnt := [EM_2_50_0, EM_2_50_1]

theorem CM_2_50_ok : covM (Nat.blt 50 survO.length) (survM.getD 2 default).1 (survB.getD 50 default).1 (survM.getD 2 default).2.2
      (survB.getD 50 default).2.2 CM_2_50 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 50 default).2.2 CM_2_50 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_50, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_50_0
  · exact VM_2_50_1

def EM_2_51_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_51_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 51 default).2.2
    EM_2_51_0.1 true (samePerms.contains EM_2_51_0.1) EM_2_51_0.2.1 EM_2_51_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_51_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [16, 14]])
theorem VM_2_51_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 51 default).2.2
    EM_2_51_1.1 true (samePerms.contains EM_2_51_1.1) EM_2_51_1.2.1 EM_2_51_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_51 : List PEnt := [EM_2_51_0, EM_2_51_1]

theorem CM_2_51_ok : covM (Nat.blt 51 survO.length) (survM.getD 2 default).1 (survB.getD 51 default).1 (survM.getD 2 default).2.2
      (survB.getD 51 default).2.2 CM_2_51 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 51 default).2.2 CM_2_51 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_51, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_51_0
  · exact VM_2_51_1

def EM_2_52_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_52_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 52 default).2.2
    EM_2_52_0.1 true (samePerms.contains EM_2_52_0.1) EM_2_52_0.2.1 EM_2_52_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_52_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_52_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 52 default).2.2
    EM_2_52_1.1 true (samePerms.contains EM_2_52_1.1) EM_2_52_1.2.1 EM_2_52_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_52 : List PEnt := [EM_2_52_0, EM_2_52_1]

theorem CM_2_52_ok : covM (Nat.blt 52 survO.length) (survM.getD 2 default).1 (survB.getD 52 default).1 (survM.getD 2 default).2.2
      (survB.getD 52 default).2.2 CM_2_52 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 52 default).2.2 CM_2_52 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_52, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_52_0
  · exact VM_2_52_1

def EM_2_53_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_53_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 53 default).2.2
    EM_2_53_0.1 true (samePerms.contains EM_2_53_0.1) EM_2_53_0.2.1 EM_2_53_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_53_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_53_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 53 default).2.2
    EM_2_53_1.1 true (samePerms.contains EM_2_53_1.1) EM_2_53_1.2.1 EM_2_53_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_53 : List PEnt := [EM_2_53_0, EM_2_53_1]

theorem CM_2_53_ok : covM (Nat.blt 53 survO.length) (survM.getD 2 default).1 (survB.getD 53 default).1 (survM.getD 2 default).2.2
      (survB.getD 53 default).2.2 CM_2_53 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 53 default).2.2 CM_2_53 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_53, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_53_0
  · exact VM_2_53_1

def EM_2_54_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_54_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 54 default).2.2
    EM_2_54_0.1 true (samePerms.contains EM_2_54_0.1) EM_2_54_0.2.1 EM_2_54_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_54_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_54_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 54 default).2.2
    EM_2_54_1.1 true (samePerms.contains EM_2_54_1.1) EM_2_54_1.2.1 EM_2_54_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_54 : List PEnt := [EM_2_54_0, EM_2_54_1]

theorem CM_2_54_ok : covM (Nat.blt 54 survO.length) (survM.getD 2 default).1 (survB.getD 54 default).1 (survM.getD 2 default).2.2
      (survB.getD 54 default).2.2 CM_2_54 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 54 default).2.2 CM_2_54 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_54, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_54_0
  · exact VM_2_54_1

end P20.E138
