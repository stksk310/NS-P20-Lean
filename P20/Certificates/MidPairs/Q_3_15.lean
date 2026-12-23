module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_3_32_0 : PEnt := ([0, 2, 3, 1, 4], none,
  [.signedAdd 10 [0, 1] (some (2, 1, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 1, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 3, 2)) 2 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_3_32_0 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 32 default).2.2
    EM_3_32_0.1 true (samePerms.contains EM_3_32_0.1) EM_3_32_0.2.1 EM_3_32_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_3_32_1 : PEnt := ([0, 3, 2, 1, 4], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 2)) 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 1, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_3_32_1 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 32 default).2.2
    EM_3_32_1.1 true (samePerms.contains EM_3_32_1.1) EM_3_32_1.2.1 EM_3_32_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_3_32_2 : PEnt := ([0, 3, 2, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 1, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_3_32_2 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 32 default).2.2
    EM_3_32_2.1 true (samePerms.contains EM_3_32_2.1) EM_3_32_2.2.1 EM_3_32_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_3_32_3 : PEnt := ([2, 0, 3, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 3, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (3, 2, 2)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 3, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_3_32_3 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 32 default).2.2
    EM_3_32_3.1 true (samePerms.contains EM_3_32_3.1) EM_3_32_3.2.1 EM_3_32_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_3_32_4 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_3_32_4 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 32 default).2.2
    EM_3_32_4.1 true (samePerms.contains EM_3_32_4.1) EM_3_32_4.2.1 EM_3_32_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_3_32_5 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_3_32_5 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 32 default).2.2
    EM_3_32_5.1 true (samePerms.contains EM_3_32_5.1) EM_3_32_5.2.1 EM_3_32_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_3_32_6 : PEnt := ([2, 3, 0, 1, 4], none,
  [.signedAdd 10 [0, 1] (some (4, 3, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 1] (some (0, 2, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] none 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (3, 2, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 3, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_3_32_6 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 32 default).2.2
    EM_3_32_6.1 true (samePerms.contains EM_3_32_6.1) EM_3_32_6.2.1 EM_3_32_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_3_32_7 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 3, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 1] (some (0, 1, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 3, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_3_32_7 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 32 default).2.2
    EM_3_32_7.1 true (samePerms.contains EM_3_32_7.1) EM_3_32_7.2.1 EM_3_32_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_3_32_8 : PEnt := ([3, 0, 2, 1, 4], none,
  [.signedAdd 10 [0, 1] (some (4, 2, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (2, 3, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_3_32_8 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 32 default).2.2
    EM_3_32_8.1 true (samePerms.contains EM_3_32_8.1) EM_3_32_8.2.1 EM_3_32_8.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_3_32_9 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 2, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_3_32_9 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 32 default).2.2
    EM_3_32_9.1 true (samePerms.contains EM_3_32_9.1) EM_3_32_9.2.1 EM_3_32_9.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_3_32 : List PEnt := [EM_3_32_0, EM_3_32_1, EM_3_32_2, EM_3_32_3, EM_3_32_4, EM_3_32_5, EM_3_32_6, EM_3_32_7, EM_3_32_8, EM_3_32_9]

theorem CM_3_32_ok : covM (Nat.blt 32 survO.length) (survM.getD 3 default).1 (survB.getD 32 default).1 (survM.getD 3 default).2.2
      (survB.getD 32 default).2.2 CM_3_32 = true ∧
    ValidM (survM.getD 3 default).2.2 (survB.getD 32 default).2.2 CM_3_32 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_3_32, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_3_32_0
  · exact VM_3_32_1
  · exact VM_3_32_2
  · exact VM_3_32_3
  · exact VM_3_32_4
  · exact VM_3_32_5
  · exact VM_3_32_6
  · exact VM_3_32_7
  · exact VM_3_32_8
  · exact VM_3_32_9

def EM_3_33_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_3_33_0 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 33 default).2.2
    EM_3_33_0.1 true (samePerms.contains EM_3_33_0.1) EM_3_33_0.2.1 EM_3_33_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_3_33_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_3_33_1 : checkPairCase (survM.getD 3 default).2.2 (survB.getD 33 default).2.2
    EM_3_33_1.1 true (samePerms.contains EM_3_33_1.1) EM_3_33_1.2.1 EM_3_33_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_3_33 : List PEnt := [EM_3_33_0, EM_3_33_1]

theorem CM_3_33_ok : covM (Nat.blt 33 survO.length) (survM.getD 3 default).1 (survB.getD 33 default).1 (survM.getD 3 default).2.2
      (survB.getD 33 default).2.2 CM_3_33 = true ∧
    ValidM (survM.getD 3 default).2.2 (survB.getD 33 default).2.2 CM_3_33 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_3_33, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_3_33_0
  · exact VM_3_33_1

end P20.E138
