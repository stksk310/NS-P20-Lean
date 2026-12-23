module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_1_25_0 : PEnt := ([2, 0, 4, 3, 1], none,
  [.cycle 1 1 [24, 22]])
theorem VM_1_25_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 25 default).2.2
    EM_1_25_0.1 true (samePerms.contains EM_1_25_0.1) EM_1_25_0.2.1 EM_1_25_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_25_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [18, 16]])
theorem VM_1_25_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 25 default).2.2
    EM_1_25_1.1 true (samePerms.contains EM_1_25_1.1) EM_1_25_1.2.1 EM_1_25_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_25_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [18, 16]])
theorem VM_1_25_2 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 25 default).2.2
    EM_1_25_2.1 true (samePerms.contains EM_1_25_2.1) EM_1_25_2.2.1 EM_1_25_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_25_3 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [22, 20]])
theorem VM_1_25_3 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 25 default).2.2
    EM_1_25_3.1 true (samePerms.contains EM_1_25_3.1) EM_1_25_3.2.1 EM_1_25_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_25 : List PEnt := [EM_1_25_0, EM_1_25_1, EM_1_25_2, EM_1_25_3]

theorem CM_1_25_ok : covM (Nat.blt 25 survO.length) (survM.getD 1 default).1 (survB.getD 25 default).1 (survM.getD 1 default).2.2
      (survB.getD 25 default).2.2 CM_1_25 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 25 default).2.2 CM_1_25 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_25, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact VM_1_25_0
  · exact VM_1_25_1
  · exact VM_1_25_2
  · exact VM_1_25_3

def EM_1_26_0 : PEnt := ([2, 0, 4, 3, 1], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 15 [0, 1] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩])
theorem VM_1_26_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 26 default).2.2
    EM_1_26_0.1 true (samePerms.contains EM_1_26_0.1) EM_1_26_0.2.1 EM_1_26_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_26_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 13 [0, 1] (some (0, 1, 3)) 1 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_1_26_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 26 default).2.2
    EM_1_26_1.1 true (samePerms.contains EM_1_26_1.1) EM_1_26_1.2.1 EM_1_26_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_26_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 4, 2)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 7 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 10 [0, 1] (some (3, 4, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (3, 1, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 16]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_1_26_2 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 26 default).2.2
    EM_1_26_2.1 true (samePerms.contains EM_1_26_2.1) EM_1_26_2.2.1 EM_1_26_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_26_3 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedEnd 10 [0, 1] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_1_26_3 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 26 default).2.2
    EM_1_26_3.1 true (samePerms.contains EM_1_26_3.1) EM_1_26_3.2.1 EM_1_26_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_26 : List PEnt := [EM_1_26_0, EM_1_26_1, EM_1_26_2, EM_1_26_3]

theorem CM_1_26_ok : covM (Nat.blt 26 survO.length) (survM.getD 1 default).1 (survB.getD 26 default).1 (survM.getD 1 default).2.2
      (survB.getD 26 default).2.2 CM_1_26 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 26 default).2.2 CM_1_26 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_26, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact VM_1_26_0
  · exact VM_1_26_1
  · exact VM_1_26_2
  · exact VM_1_26_3

def EM_1_27_0 : PEnt := ([2, 0, 4, 3, 1], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 15 [0, 1] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩])
theorem VM_1_27_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 27 default).2.2
    EM_1_27_0.1 true (samePerms.contains EM_1_27_0.1) EM_1_27_0.2.1 EM_1_27_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_27_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 13 [0, 1] (some (0, 1, 3)) 1 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_1_27_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 27 default).2.2
    EM_1_27_1.1 true (samePerms.contains EM_1_27_1.1) EM_1_27_1.2.1 EM_1_27_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_27_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 4, 2)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 7 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 10 [0, 1] (some (3, 4, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (3, 1, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 16]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_1_27_2 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 27 default).2.2
    EM_1_27_2.1 true (samePerms.contains EM_1_27_2.1) EM_1_27_2.2.1 EM_1_27_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_27_3 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedEnd 10 [0, 1] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_1_27_3 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 27 default).2.2
    EM_1_27_3.1 true (samePerms.contains EM_1_27_3.1) EM_1_27_3.2.1 EM_1_27_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_27 : List PEnt := [EM_1_27_0, EM_1_27_1, EM_1_27_2, EM_1_27_3]

theorem CM_1_27_ok : covM (Nat.blt 27 survO.length) (survM.getD 1 default).1 (survB.getD 27 default).1 (survM.getD 1 default).2.2
      (survB.getD 27 default).2.2 CM_1_27 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 27 default).2.2 CM_1_27 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_27, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact VM_1_27_0
  · exact VM_1_27_1
  · exact VM_1_27_2
  · exact VM_1_27_3

end P20.E138
