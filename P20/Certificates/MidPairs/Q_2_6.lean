module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_2_19_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_19_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 19 default).2.2
    EM_2_19_0.1 true (samePerms.contains EM_2_19_0.1) EM_2_19_0.2.1 EM_2_19_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_19_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_19_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 19 default).2.2
    EM_2_19_1.1 true (samePerms.contains EM_2_19_1.1) EM_2_19_1.2.1 EM_2_19_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_19_2 : PEnt := ([2, 4, 0, 3, 1], none,
  [.signedAdd 18 [0, 1] (some (0, 1, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 17 [0, 2] (some (0, 1, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 20]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_19_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 19 default).2.2
    EM_2_19_2.1 true (samePerms.contains EM_2_19_2.1) EM_2_19_2.2.1 EM_2_19_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_19 : List PEnt := [EM_2_19_0, EM_2_19_1, EM_2_19_2]

theorem CM_2_19_ok : covM (Nat.blt 19 survO.length) (survM.getD 2 default).1 (survB.getD 19 default).1 (survM.getD 2 default).2.2
      (survB.getD 19 default).2.2 CM_2_19 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 19 default).2.2 CM_2_19 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_19, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_19_0
  · exact VM_2_19_1
  · exact VM_2_19_2

def EM_2_20_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_20_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 20 default).2.2
    EM_2_20_0.1 true (samePerms.contains EM_2_20_0.1) EM_2_20_0.2.1 EM_2_20_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_20_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_20_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 20 default).2.2
    EM_2_20_1.1 true (samePerms.contains EM_2_20_1.1) EM_2_20_1.2.1 EM_2_20_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_20_2 : PEnt := ([4, 0, 2, 1, 3], none,
  [.signedAdd 13 [0, 1] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 13 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_20_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 20 default).2.2
    EM_2_20_2.1 true (samePerms.contains EM_2_20_2.1) EM_2_20_2.2.1 EM_2_20_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_20 : List PEnt := [EM_2_20_0, EM_2_20_1, EM_2_20_2]

theorem CM_2_20_ok : covM (Nat.blt 20 survO.length) (survM.getD 2 default).1 (survB.getD 20 default).1 (survM.getD 2 default).2.2
      (survB.getD 20 default).2.2 CM_2_20 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 20 default).2.2 CM_2_20 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_20, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_20_0
  · exact VM_2_20_1
  · exact VM_2_20_2

def EM_2_21_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_21_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 21 default).2.2
    EM_2_21_0.1 true (samePerms.contains EM_2_21_0.1) EM_2_21_0.2.1 EM_2_21_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_21_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_21_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 21 default).2.2
    EM_2_21_1.1 true (samePerms.contains EM_2_21_1.1) EM_2_21_1.2.1 EM_2_21_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_21_2 : PEnt := ([4, 0, 2, 1, 3], none,
  [.signedAdd 11 [0, 1] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (3, 2, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 13 [0, 1] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 11 [0, 2] (some (2, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_21_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 21 default).2.2
    EM_2_21_2.1 true (samePerms.contains EM_2_21_2.1) EM_2_21_2.2.1 EM_2_21_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_21 : List PEnt := [EM_2_21_0, EM_2_21_1, EM_2_21_2]

theorem CM_2_21_ok : covM (Nat.blt 21 survO.length) (survM.getD 2 default).1 (survB.getD 21 default).1 (survM.getD 2 default).2.2
      (survB.getD 21 default).2.2 CM_2_21 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 21 default).2.2 CM_2_21 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_21, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_21_0
  · exact VM_2_21_1
  · exact VM_2_21_2

def EM_2_22_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_22_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 22 default).2.2
    EM_2_22_0.1 true (samePerms.contains EM_2_22_0.1) EM_2_22_0.2.1 EM_2_22_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_22_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_22_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 22 default).2.2
    EM_2_22_1.1 true (samePerms.contains EM_2_22_1.1) EM_2_22_1.2.1 EM_2_22_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_22_2 : PEnt := ([4, 0, 2, 1, 3], none,
  [.signedAdd 12 [0, 1] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_22_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 22 default).2.2
    EM_2_22_2.1 true (samePerms.contains EM_2_22_2.1) EM_2_22_2.2.1 EM_2_22_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_22 : List PEnt := [EM_2_22_0, EM_2_22_1, EM_2_22_2]

theorem CM_2_22_ok : covM (Nat.blt 22 survO.length) (survM.getD 2 default).1 (survB.getD 22 default).1 (survM.getD 2 default).2.2
      (survB.getD 22 default).2.2 CM_2_22 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 22 default).2.2 CM_2_22 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_22, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_22_0
  · exact VM_2_22_1
  · exact VM_2_22_2

end P20.E138
