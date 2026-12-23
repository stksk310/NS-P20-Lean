module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_12_0_0 : PEnt := ([1, 2, 0, 3, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_0_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 0 default).2.2
    EM_12_0_0.1 true (samePerms.contains EM_12_0_0.1) EM_12_0_0.2.1 EM_12_0_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_0_1 : PEnt := ([1, 2, 3, 0, 4], none,
  [.signedAdd 12 [0, 1] none 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 2, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 17 [0, 1] none 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 4, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 14 [0, 2] (some (0, 3, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 21 [0, 2] (some (0, 3, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 12 [0, 3] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩⟩])
theorem VM_12_0_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 0 default).2.2
    EM_12_0_1.1 true (samePerms.contains EM_12_0_1.1) EM_12_0_1.2.1 EM_12_0_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_0_2 : PEnt := ([1, 2, 4, 3, 0], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_0_2 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 0 default).2.2
    EM_12_0_2.1 true (samePerms.contains EM_12_0_2.1) EM_12_0_2.2.1 EM_12_0_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_0_3 : PEnt := ([1, 3, 2, 0, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_0_3 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 0 default).2.2
    EM_12_0_3.1 true (samePerms.contains EM_12_0_3.1) EM_12_0_3.2.1 EM_12_0_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_0_4 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_0_4 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 0 default).2.2
    EM_12_0_4.1 true (samePerms.contains EM_12_0_4.1) EM_12_0_4.2.1 EM_12_0_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_0_5 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_0_5 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 0 default).2.2
    EM_12_0_5.1 true (samePerms.contains EM_12_0_5.1) EM_12_0_5.2.1 EM_12_0_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_0_6 : PEnt := ([4, 0, 1, 3, 2], none,
  [.signedAdd 12 [0, 1] none 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 14 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 15]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_12_0_6 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 0 default).2.2
    EM_12_0_6.1 true (samePerms.contains EM_12_0_6.1) EM_12_0_6.2.1 EM_12_0_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_0_7 : PEnt := ([4, 0, 2, 3, 1], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_0_7 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 0 default).2.2
    EM_12_0_7.1 true (samePerms.contains EM_12_0_7.1) EM_12_0_7.2.1 EM_12_0_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_0 : List PEnt := [EM_12_0_0, EM_12_0_1, EM_12_0_2, EM_12_0_3, EM_12_0_4, EM_12_0_5, EM_12_0_6, EM_12_0_7]

theorem CM_12_0_ok : covM (Nat.blt 0 survO.length) (survM.getD 12 default).1 (survB.getD 0 default).1 (survM.getD 12 default).2.2
      (survB.getD 0 default).2.2 CM_12_0 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 0 default).2.2 CM_12_0 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_12_0_0
  · exact VM_12_0_1
  · exact VM_12_0_2
  · exact VM_12_0_3
  · exact VM_12_0_4
  · exact VM_12_0_5
  · exact VM_12_0_6
  · exact VM_12_0_7

end P20.E138
