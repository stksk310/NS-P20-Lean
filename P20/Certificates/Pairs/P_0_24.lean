module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_0_24_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [13, 11]])
theorem V_0_24_0 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 24 default).2.2
    E_0_24_0.1 false (samePerms.contains E_0_24_0.1) E_0_24_0.2.1 E_0_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_24_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [13, 11]])
theorem V_0_24_1 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 24 default).2.2
    E_0_24_1.1 false (samePerms.contains E_0_24_1.1) E_0_24_1.2.1 E_0_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_24_2 : PEnt := ([0, 2, 4, 1, 3], none,
  [.cycle 1 1 [13, 11]])
theorem V_0_24_2 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 24 default).2.2
    E_0_24_2.1 false (samePerms.contains E_0_24_2.1) E_0_24_2.2.1 E_0_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_24_3 : PEnt := ([0, 4, 2, 1, 3], none,
  [.cycle 1 1 [11, 9]])
theorem V_0_24_3 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 24 default).2.2
    E_0_24_3.1 false (samePerms.contains E_0_24_3.1) E_0_24_3.2.1 E_0_24_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_24_4 : PEnt := ([2, 0, 1, 3, 4], none,
  [.cycle 3 1 [15, 13]])
theorem V_0_24_4 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 24 default).2.2
    E_0_24_4.1 false (samePerms.contains E_0_24_4.1) E_0_24_4.2.1 E_0_24_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_24_5 : PEnt := ([2, 0, 1, 4, 3], none,
  [.cycle 3 1 [13, 11]])
theorem V_0_24_5 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 24 default).2.2
    E_0_24_5.1 false (samePerms.contains E_0_24_5.1) E_0_24_5.2.1 E_0_24_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_24_6 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [11, 9]])
theorem V_0_24_6 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 24 default).2.2
    E_0_24_6.1 false (samePerms.contains E_0_24_6.1) E_0_24_6.2.1 E_0_24_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_24_7 : PEnt := ([4, 0, 1, 2, 3], none,
  [.cycle 3 1 [13, 11]])
theorem V_0_24_7 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 24 default).2.2
    E_0_24_7.1 false (samePerms.contains E_0_24_7.1) E_0_24_7.2.1 E_0_24_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_24_8 : PEnt := ([4, 0, 1, 3, 2], none,
  [.cycle 3 1 [15, 13]])
theorem V_0_24_8 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 24 default).2.2
    E_0_24_8.1 false (samePerms.contains E_0_24_8.1) E_0_24_8.2.1 E_0_24_8.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_24_9 : PEnt := ([4, 0, 2, 3, 1], none,
  [.cycle 1 1 [11, 9]])
theorem V_0_24_9 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 24 default).2.2
    E_0_24_9.1 false (samePerms.contains E_0_24_9.1) E_0_24_9.2.1 E_0_24_9.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_0_24 : List PEnt := [E_0_24_0, E_0_24_1, E_0_24_2, E_0_24_3, E_0_24_4, E_0_24_5, E_0_24_6, E_0_24_7, E_0_24_8, E_0_24_9]

theorem C_0_24_cov : covB (survO.getD 0 default).1 (survO.getD 24 default).1 (survO.getD 0 default).2.2 (survO.getD 24 default).2.2 C_0_24 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_0_24_valid : ValidP (survO.getD 0 default).2.2 (survO.getD 24 default).2.2 C_0_24 := by
  intro c hc
  simp only [C_0_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact V_0_24_0
  · exact V_0_24_1
  · exact V_0_24_2
  · exact V_0_24_3
  · exact V_0_24_4
  · exact V_0_24_5
  · exact V_0_24_6
  · exact V_0_24_7
  · exact V_0_24_8
  · exact V_0_24_9

end P20.E138
