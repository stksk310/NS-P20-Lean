module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_5_51_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_51_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 51 default).2.2
    EM_5_51_0.1 true (samePerms.contains EM_5_51_0.1) EM_5_51_0.2.1 EM_5_51_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_51_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_51_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 51 default).2.2
    EM_5_51_1.1 true (samePerms.contains EM_5_51_1.1) EM_5_51_1.2.1 EM_5_51_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_51 : List PEnt := [EM_5_51_0, EM_5_51_1]

theorem CM_5_51_ok : covM (Nat.blt 51 survO.length) (survM.getD 5 default).1 (survB.getD 51 default).1 (survM.getD 5 default).2.2
      (survB.getD 51 default).2.2 CM_5_51 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 51 default).2.2 CM_5_51 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_51, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_51_0
  · exact VM_5_51_1

def EM_5_52_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_52_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 52 default).2.2
    EM_5_52_0.1 true (samePerms.contains EM_5_52_0.1) EM_5_52_0.2.1 EM_5_52_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_52_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_52_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 52 default).2.2
    EM_5_52_1.1 true (samePerms.contains EM_5_52_1.1) EM_5_52_1.2.1 EM_5_52_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_52 : List PEnt := [EM_5_52_0, EM_5_52_1]

theorem CM_5_52_ok : covM (Nat.blt 52 survO.length) (survM.getD 5 default).1 (survB.getD 52 default).1 (survM.getD 5 default).2.2
      (survB.getD 52 default).2.2 CM_5_52 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 52 default).2.2 CM_5_52 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_52, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_52_0
  · exact VM_5_52_1

def EM_5_53_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_53_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 53 default).2.2
    EM_5_53_0.1 true (samePerms.contains EM_5_53_0.1) EM_5_53_0.2.1 EM_5_53_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_53_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_53_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 53 default).2.2
    EM_5_53_1.1 true (samePerms.contains EM_5_53_1.1) EM_5_53_1.2.1 EM_5_53_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_53 : List PEnt := [EM_5_53_0, EM_5_53_1]

theorem CM_5_53_ok : covM (Nat.blt 53 survO.length) (survM.getD 5 default).1 (survB.getD 53 default).1 (survM.getD 5 default).2.2
      (survB.getD 53 default).2.2 CM_5_53 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 53 default).2.2 CM_5_53 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_53, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_53_0
  · exact VM_5_53_1

def EM_5_54_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_54_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 54 default).2.2
    EM_5_54_0.1 true (samePerms.contains EM_5_54_0.1) EM_5_54_0.2.1 EM_5_54_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_54_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_54_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 54 default).2.2
    EM_5_54_1.1 true (samePerms.contains EM_5_54_1.1) EM_5_54_1.2.1 EM_5_54_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_54 : List PEnt := [EM_5_54_0, EM_5_54_1]

theorem CM_5_54_ok : covM (Nat.blt 54 survO.length) (survM.getD 5 default).1 (survB.getD 54 default).1 (survM.getD 5 default).2.2
      (survB.getD 54 default).2.2 CM_5_54 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 54 default).2.2 CM_5_54 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_54, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_54_0
  · exact VM_5_54_1

def EM_5_55_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_55_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 55 default).2.2
    EM_5_55_0.1 true (samePerms.contains EM_5_55_0.1) EM_5_55_0.2.1 EM_5_55_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_55_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_55_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 55 default).2.2
    EM_5_55_1.1 true (samePerms.contains EM_5_55_1.1) EM_5_55_1.2.1 EM_5_55_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_55 : List PEnt := [EM_5_55_0, EM_5_55_1]

theorem CM_5_55_ok : covM (Nat.blt 55 survO.length) (survM.getD 5 default).1 (survB.getD 55 default).1 (survM.getD 5 default).2.2
      (survB.getD 55 default).2.2 CM_5_55 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 55 default).2.2 CM_5_55 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_55, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_55_0
  · exact VM_5_55_1

def EM_5_56_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_56_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 56 default).2.2
    EM_5_56_0.1 true (samePerms.contains EM_5_56_0.1) EM_5_56_0.2.1 EM_5_56_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_56_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [16, 14]])
theorem VM_5_56_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 56 default).2.2
    EM_5_56_1.1 true (samePerms.contains EM_5_56_1.1) EM_5_56_1.2.1 EM_5_56_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_56 : List PEnt := [EM_5_56_0, EM_5_56_1]

theorem CM_5_56_ok : covM (Nat.blt 56 survO.length) (survM.getD 5 default).1 (survB.getD 56 default).1 (survM.getD 5 default).2.2
      (survB.getD 56 default).2.2 CM_5_56 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 56 default).2.2 CM_5_56 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_56, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_56_0
  · exact VM_5_56_1

end P20.E138
