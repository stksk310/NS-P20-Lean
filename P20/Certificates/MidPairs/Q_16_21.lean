module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_16_24_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 13 [0, 1] (some (2, 0, 0)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 3, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [19]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_24_0 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 24 default).2.2
    EM_16_24_0.1 true (samePerms.contains EM_16_24_0.1) EM_16_24_0.2.1 EM_16_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_24_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 2 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (3, 4, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 12 [0, 1] (some (2, 0, 0)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 1, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 4, 0)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [21]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_24_1 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 24 default).2.2
    EM_16_24_1.1 true (samePerms.contains EM_16_24_1.1) EM_16_24_1.2.1 EM_16_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_24_2 : PEnt := ([2, 3, 1, 4, 0], none,
  [.cycle 0 1 [14, 12]])
theorem VM_16_24_2 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 24 default).2.2
    EM_16_24_2.1 true (samePerms.contains EM_16_24_2.1) EM_16_24_2.2.1 EM_16_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_24_3 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [14, 12]])
theorem VM_16_24_3 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 24 default).2.2
    EM_16_24_3.1 true (samePerms.contains EM_16_24_3.1) EM_16_24_3.2.1 EM_16_24_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_24_4 : PEnt := ([3, 4, 1, 0, 2], none,
  [.cycle 0 1 [14, 12]])
theorem VM_16_24_4 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 24 default).2.2
    EM_16_24_4.1 true (samePerms.contains EM_16_24_4.1) EM_16_24_4.2.1 EM_16_24_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_24_5 : PEnt := ([4, 3, 1, 2, 0], none,
  [.cycle 0 1 [14, 12]])
theorem VM_16_24_5 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 24 default).2.2
    EM_16_24_5.1 true (samePerms.contains EM_16_24_5.1) EM_16_24_5.2.1 EM_16_24_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_16_24 : List PEnt := [EM_16_24_0, EM_16_24_1, EM_16_24_2, EM_16_24_3, EM_16_24_4, EM_16_24_5]

theorem CM_16_24_ok : covM (Nat.blt 24 survO.length) (survM.getD 16 default).1 (survB.getD 24 default).1 (survM.getD 16 default).2.2
      (survB.getD 24 default).2.2 CM_16_24 = true ∧
    ValidM (survM.getD 16 default).2.2 (survB.getD 24 default).2.2 CM_16_24 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_16_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_16_24_0
  · exact VM_16_24_1
  · exact VM_16_24_2
  · exact VM_16_24_3
  · exact VM_16_24_4
  · exact VM_16_24_5

def EM_16_25_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 18 [0, 1] (some (4, 1, 2)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [19]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_25_0 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 25 default).2.2
    EM_16_25_0.1 true (samePerms.contains EM_16_25_0.1) EM_16_25_0.2.1 EM_16_25_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_25_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 2 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (3, 4, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 4, 0)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [21]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_25_1 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 25 default).2.2
    EM_16_25_1.1 true (samePerms.contains EM_16_25_1.1) EM_16_25_1.2.1 EM_16_25_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_25_2 : PEnt := ([2, 3, 1, 4, 0], none,
  [.cycle 0 1 [18, 16]])
theorem VM_16_25_2 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 25 default).2.2
    EM_16_25_2.1 true (samePerms.contains EM_16_25_2.1) EM_16_25_2.2.1 EM_16_25_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_25_3 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [18, 16]])
theorem VM_16_25_3 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 25 default).2.2
    EM_16_25_3.1 true (samePerms.contains EM_16_25_3.1) EM_16_25_3.2.1 EM_16_25_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_25_4 : PEnt := ([3, 4, 1, 0, 2], none,
  [.cycle 0 1 [18, 16]])
theorem VM_16_25_4 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 25 default).2.2
    EM_16_25_4.1 true (samePerms.contains EM_16_25_4.1) EM_16_25_4.2.1 EM_16_25_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_25_5 : PEnt := ([4, 3, 1, 2, 0], none,
  [.cycle 0 1 [18, 16]])
theorem VM_16_25_5 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 25 default).2.2
    EM_16_25_5.1 true (samePerms.contains EM_16_25_5.1) EM_16_25_5.2.1 EM_16_25_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_16_25 : List PEnt := [EM_16_25_0, EM_16_25_1, EM_16_25_2, EM_16_25_3, EM_16_25_4, EM_16_25_5]

theorem CM_16_25_ok : covM (Nat.blt 25 survO.length) (survM.getD 16 default).1 (survB.getD 25 default).1 (survM.getD 16 default).2.2
      (survB.getD 25 default).2.2 CM_16_25 = true ∧
    ValidM (survM.getD 16 default).2.2 (survB.getD 25 default).2.2 CM_16_25 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_16_25, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_16_25_0
  · exact VM_16_25_1
  · exact VM_16_25_2
  · exact VM_16_25_3
  · exact VM_16_25_4
  · exact VM_16_25_5

end P20.E138
