module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_0_0 : PEnt := ([0, 2, 4, 3, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_0_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 0 default).2.2
    EM_0_0_0.1 true (samePerms.contains EM_0_0_0.1) EM_0_0_0.2.1 EM_0_0_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_0_1 : PEnt := ([1, 2, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_0_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 0 default).2.2
    EM_0_0_1.1 true (samePerms.contains EM_0_0_1.1) EM_0_0_1.2.1 EM_0_0_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_0_2 : PEnt := ([2, 0, 4, 3, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_0_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 0 default).2.2
    EM_0_0_2.1 true (samePerms.contains EM_0_0_2.1) EM_0_0_2.2.1 EM_0_0_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_0_3 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_0_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 0 default).2.2
    EM_0_0_3.1 true (samePerms.contains EM_0_0_3.1) EM_0_0_3.2.1 EM_0_0_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_0_4 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_0_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 0 default).2.2
    EM_0_0_4.1 true (samePerms.contains EM_0_0_4.1) EM_0_0_4.2.1 EM_0_0_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_0_5 : PEnt := ([3, 0, 4, 2, 1], none,
  [.signedAdd 17 [0, 1] (some (2, 4, 2)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 20 [0, 1] (some (0, 1, 2)) 1 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 2] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 9 [0, 3] none 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 20 [0, 3] (some (4, 1, 2)) 4 6 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 20], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 17 [0, 4] (some (4, 1, 2)) 2 6 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 4] none 2 7 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 22], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 2 [0, 8] (some (0, 3, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 9] none 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], [13]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 17 [0, 10] (some (4, 1, 2)) 2 6 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 21 [0, 10] none 2 7 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[2, 22], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedEnd 2 [0, 14] (some (0, 1, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], [15]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [14]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_0_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 0 default).2.2
    EM_0_0_5.1 true (samePerms.contains EM_0_0_5.1) EM_0_0_5.2.1 EM_0_0_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_0_6 : PEnt := ([4, 3, 0, 2, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_0_6 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 0 default).2.2
    EM_0_0_6.1 true (samePerms.contains EM_0_0_6.1) EM_0_0_6.2.1 EM_0_0_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_0_7 : PEnt := ([4, 3, 1, 0, 2], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_0_7 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 0 default).2.2
    EM_0_0_7.1 true (samePerms.contains EM_0_0_7.1) EM_0_0_7.2.1 EM_0_0_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_0_8 : PEnt := ([4, 3, 2, 0, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_0_8 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 0 default).2.2
    EM_0_0_8.1 true (samePerms.contains EM_0_0_8.1) EM_0_0_8.2.1 EM_0_0_8.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_0 : List PEnt := [EM_0_0_0, EM_0_0_1, EM_0_0_2, EM_0_0_3, EM_0_0_4, EM_0_0_5, EM_0_0_6, EM_0_0_7, EM_0_0_8]

theorem CM_0_0_ok : covM (Nat.blt 0 survO.length) (survM.getD 0 default).1 (survB.getD 0 default).1 (survM.getD 0 default).2.2
      (survB.getD 0 default).2.2 CM_0_0 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 0 default).2.2 CM_0_0 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_0_0
  · exact VM_0_0_1
  · exact VM_0_0_2
  · exact VM_0_0_3
  · exact VM_0_0_4
  · exact VM_0_0_5
  · exact VM_0_0_6
  · exact VM_0_0_7
  · exact VM_0_0_8

end P20.E138
