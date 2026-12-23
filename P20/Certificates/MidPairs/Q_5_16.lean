module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_5_33_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_33_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 33 default).2.2
    EM_5_33_0.1 true (samePerms.contains EM_5_33_0.1) EM_5_33_0.2.1 EM_5_33_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_33_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_33_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 33 default).2.2
    EM_5_33_1.1 true (samePerms.contains EM_5_33_1.1) EM_5_33_1.2.1 EM_5_33_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_33 : List PEnt := [EM_5_33_0, EM_5_33_1]

theorem CM_5_33_ok : covM (Nat.blt 33 survO.length) (survM.getD 5 default).1 (survB.getD 33 default).1 (survM.getD 5 default).2.2
      (survB.getD 33 default).2.2 CM_5_33 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 33 default).2.2 CM_5_33 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_33, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_33_0
  · exact VM_5_33_1

def EM_5_34_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_34_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 34 default).2.2
    EM_5_34_0.1 true (samePerms.contains EM_5_34_0.1) EM_5_34_0.2.1 EM_5_34_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_34_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_34_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 34 default).2.2
    EM_5_34_1.1 true (samePerms.contains EM_5_34_1.1) EM_5_34_1.2.1 EM_5_34_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_34 : List PEnt := [EM_5_34_0, EM_5_34_1]

theorem CM_5_34_ok : covM (Nat.blt 34 survO.length) (survM.getD 5 default).1 (survB.getD 34 default).1 (survM.getD 5 default).2.2
      (survB.getD 34 default).2.2 CM_5_34 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 34 default).2.2 CM_5_34 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_34, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_34_0
  · exact VM_5_34_1

def EM_5_35_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_5_35_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 35 default).2.2
    EM_5_35_0.1 true (samePerms.contains EM_5_35_0.1) EM_5_35_0.2.1 EM_5_35_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_35_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_35_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 35 default).2.2
    EM_5_35_1.1 true (samePerms.contains EM_5_35_1.1) EM_5_35_1.2.1 EM_5_35_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_35 : List PEnt := [EM_5_35_0, EM_5_35_1]

theorem CM_5_35_ok : covM (Nat.blt 35 survO.length) (survM.getD 5 default).1 (survB.getD 35 default).1 (survM.getD 5 default).2.2
      (survB.getD 35 default).2.2 CM_5_35 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 35 default).2.2 CM_5_35 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_35, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_35_0
  · exact VM_5_35_1

def EM_5_36_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_36_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 36 default).2.2
    EM_5_36_0.1 true (samePerms.contains EM_5_36_0.1) EM_5_36_0.2.1 EM_5_36_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_36_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_36_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 36 default).2.2
    EM_5_36_1.1 true (samePerms.contains EM_5_36_1.1) EM_5_36_1.2.1 EM_5_36_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_36 : List PEnt := [EM_5_36_0, EM_5_36_1]

theorem CM_5_36_ok : covM (Nat.blt 36 survO.length) (survM.getD 5 default).1 (survB.getD 36 default).1 (survM.getD 5 default).2.2
      (survB.getD 36 default).2.2 CM_5_36 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 36 default).2.2 CM_5_36 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_36, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_36_0
  · exact VM_5_36_1

def EM_5_37_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_37_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 37 default).2.2
    EM_5_37_0.1 true (samePerms.contains EM_5_37_0.1) EM_5_37_0.2.1 EM_5_37_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_37_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_37_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 37 default).2.2
    EM_5_37_1.1 true (samePerms.contains EM_5_37_1.1) EM_5_37_1.2.1 EM_5_37_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_37 : List PEnt := [EM_5_37_0, EM_5_37_1]

theorem CM_5_37_ok : covM (Nat.blt 37 survO.length) (survM.getD 5 default).1 (survB.getD 37 default).1 (survM.getD 5 default).2.2
      (survB.getD 37 default).2.2 CM_5_37 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 37 default).2.2 CM_5_37 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_37, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_37_0
  · exact VM_5_37_1

def EM_5_38_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_38_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 38 default).2.2
    EM_5_38_0.1 true (samePerms.contains EM_5_38_0.1) EM_5_38_0.2.1 EM_5_38_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_38_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_38_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 38 default).2.2
    EM_5_38_1.1 true (samePerms.contains EM_5_38_1.1) EM_5_38_1.2.1 EM_5_38_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_38 : List PEnt := [EM_5_38_0, EM_5_38_1]

theorem CM_5_38_ok : covM (Nat.blt 38 survO.length) (survM.getD 5 default).1 (survB.getD 38 default).1 (survM.getD 5 default).2.2
      (survB.getD 38 default).2.2 CM_5_38 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 38 default).2.2 CM_5_38 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_38, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_5_38_0
  · exact VM_5_38_1

end P20.E138
