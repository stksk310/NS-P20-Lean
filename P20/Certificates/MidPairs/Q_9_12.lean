module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_9_49_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_49_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 49 default).2.2
    EM_9_49_0.1 true (samePerms.contains EM_9_49_0.1) EM_9_49_0.2.1 EM_9_49_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_49_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_49_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 49 default).2.2
    EM_9_49_1.1 true (samePerms.contains EM_9_49_1.1) EM_9_49_1.2.1 EM_9_49_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_49 : List PEnt := [EM_9_49_0, EM_9_49_1]

theorem CM_9_49_ok : covM (Nat.blt 49 survO.length) (survM.getD 9 default).1 (survB.getD 49 default).1 (survM.getD 9 default).2.2
      (survB.getD 49 default).2.2 CM_9_49 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 49 default).2.2 CM_9_49 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_49, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_49_0
  · exact VM_9_49_1

def EM_9_50_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_50_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 50 default).2.2
    EM_9_50_0.1 true (samePerms.contains EM_9_50_0.1) EM_9_50_0.2.1 EM_9_50_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_50_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_50_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 50 default).2.2
    EM_9_50_1.1 true (samePerms.contains EM_9_50_1.1) EM_9_50_1.2.1 EM_9_50_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_50 : List PEnt := [EM_9_50_0, EM_9_50_1]

theorem CM_9_50_ok : covM (Nat.blt 50 survO.length) (survM.getD 9 default).1 (survB.getD 50 default).1 (survM.getD 9 default).2.2
      (survB.getD 50 default).2.2 CM_9_50 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 50 default).2.2 CM_9_50 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_50, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_50_0
  · exact VM_9_50_1

def EM_9_51_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [16, 14]])
theorem VM_9_51_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 51 default).2.2
    EM_9_51_0.1 true (samePerms.contains EM_9_51_0.1) EM_9_51_0.2.1 EM_9_51_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_51_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_51_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 51 default).2.2
    EM_9_51_1.1 true (samePerms.contains EM_9_51_1.1) EM_9_51_1.2.1 EM_9_51_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_51 : List PEnt := [EM_9_51_0, EM_9_51_1]

theorem CM_9_51_ok : covM (Nat.blt 51 survO.length) (survM.getD 9 default).1 (survB.getD 51 default).1 (survM.getD 9 default).2.2
      (survB.getD 51 default).2.2 CM_9_51 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 51 default).2.2 CM_9_51 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_51, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_51_0
  · exact VM_9_51_1

def EM_9_52_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_52_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 52 default).2.2
    EM_9_52_0.1 true (samePerms.contains EM_9_52_0.1) EM_9_52_0.2.1 EM_9_52_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_52_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_52_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 52 default).2.2
    EM_9_52_1.1 true (samePerms.contains EM_9_52_1.1) EM_9_52_1.2.1 EM_9_52_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_52 : List PEnt := [EM_9_52_0, EM_9_52_1]

theorem CM_9_52_ok : covM (Nat.blt 52 survO.length) (survM.getD 9 default).1 (survB.getD 52 default).1 (survM.getD 9 default).2.2
      (survB.getD 52 default).2.2 CM_9_52 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 52 default).2.2 CM_9_52 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_52, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_52_0
  · exact VM_9_52_1

def EM_9_53_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_53_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 53 default).2.2
    EM_9_53_0.1 true (samePerms.contains EM_9_53_0.1) EM_9_53_0.2.1 EM_9_53_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_53_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_53_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 53 default).2.2
    EM_9_53_1.1 true (samePerms.contains EM_9_53_1.1) EM_9_53_1.2.1 EM_9_53_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_53 : List PEnt := [EM_9_53_0, EM_9_53_1]

theorem CM_9_53_ok : covM (Nat.blt 53 survO.length) (survM.getD 9 default).1 (survB.getD 53 default).1 (survM.getD 9 default).2.2
      (survB.getD 53 default).2.2 CM_9_53 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 53 default).2.2 CM_9_53 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_53, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_53_0
  · exact VM_9_53_1

def EM_9_54_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_54_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 54 default).2.2
    EM_9_54_0.1 true (samePerms.contains EM_9_54_0.1) EM_9_54_0.2.1 EM_9_54_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_54_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_54_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 54 default).2.2
    EM_9_54_1.1 true (samePerms.contains EM_9_54_1.1) EM_9_54_1.2.1 EM_9_54_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_54 : List PEnt := [EM_9_54_0, EM_9_54_1]

theorem CM_9_54_ok : covM (Nat.blt 54 survO.length) (survM.getD 9 default).1 (survB.getD 54 default).1 (survM.getD 9 default).2.2
      (survB.getD 54 default).2.2 CM_9_54 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 54 default).2.2 CM_9_54 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_54, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_54_0
  · exact VM_9_54_1

end P20.E138
