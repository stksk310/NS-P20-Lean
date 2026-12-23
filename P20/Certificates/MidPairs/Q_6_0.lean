module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_6_0_0 : PEnt := ([1, 2, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_0_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 0 default).2.2
    EM_6_0_0.1 true (samePerms.contains EM_6_0_0.1) EM_6_0_0.2.1 EM_6_0_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_0_1 : PEnt := ([1, 2, 4, 3, 0], none,
  [.signedAdd 20 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 10 [0, 3] (some (3, 1, 0)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 15 [0, 3] none 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 15 [0, 3] (some (0, 2, 3)) 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 20 [0, 3] none 2 8 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [3]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 10 [0, 4] none 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 15 [0, 4] (some (4, 1, 3)) 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedEnd 12 [0, 5] (some (4, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 13]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_0_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 0 default).2.2
    EM_6_0_1.1 true (samePerms.contains EM_6_0_1.1) EM_6_0_1.2.1 EM_6_0_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_0_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_0_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 0 default).2.2
    EM_6_0_2.1 true (samePerms.contains EM_6_0_2.1) EM_6_0_2.2.1 EM_6_0_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_0_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_0_3 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 0 default).2.2
    EM_6_0_3.1 true (samePerms.contains EM_6_0_3.1) EM_6_0_3.2.1 EM_6_0_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_0_4 : PEnt := ([4, 0, 1, 3, 2], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_0_4 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 0 default).2.2
    EM_6_0_4.1 true (samePerms.contains EM_6_0_4.1) EM_6_0_4.2.1 EM_6_0_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_0_5 : PEnt := ([4, 0, 2, 3, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_0_5 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 0 default).2.2
    EM_6_0_5.1 true (samePerms.contains EM_6_0_5.1) EM_6_0_5.2.1 EM_6_0_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_0_6 : PEnt := ([4, 0, 3, 2, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] none 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 3, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 2, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 2] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 10]]⟩⟩])
theorem VM_6_0_6 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 0 default).2.2
    EM_6_0_6.1 true (samePerms.contains EM_6_0_6.1) EM_6_0_6.2.1 EM_6_0_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_0_7 : PEnt := ([4, 3, 0, 2, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_0_7 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 0 default).2.2
    EM_6_0_7.1 true (samePerms.contains EM_6_0_7.1) EM_6_0_7.2.1 EM_6_0_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_0 : List PEnt := [EM_6_0_0, EM_6_0_1, EM_6_0_2, EM_6_0_3, EM_6_0_4, EM_6_0_5, EM_6_0_6, EM_6_0_7]

theorem CM_6_0_ok : covM (Nat.blt 0 survO.length) (survM.getD 6 default).1 (survB.getD 0 default).1 (survM.getD 6 default).2.2
      (survB.getD 0 default).2.2 CM_6_0 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 0 default).2.2 CM_6_0 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_6_0_0
  · exact VM_6_0_1
  · exact VM_6_0_2
  · exact VM_6_0_3
  · exact VM_6_0_4
  · exact VM_6_0_5
  · exact VM_6_0_6
  · exact VM_6_0_7

end P20.E138
