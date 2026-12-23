module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_0_5_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [21, 19]])
theorem V_0_5_0 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 5 default).2.2
    E_0_5_0.1 false (samePerms.contains E_0_5_0.1) E_0_5_0.2.1 E_0_5_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_5_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [17, 15]])
theorem V_0_5_1 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 5 default).2.2
    E_0_5_1.1 false (samePerms.contains E_0_5_1.1) E_0_5_1.2.1 E_0_5_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_5_2 : PEnt := ([0, 2, 4, 1, 3], none,
  [.cycle 1 1 [21, 19]])
theorem V_0_5_2 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 5 default).2.2
    E_0_5_2.1 false (samePerms.contains E_0_5_2.1) E_0_5_2.2.1 E_0_5_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_5_3 : PEnt := ([0, 4, 2, 1, 3], none,
  [.cycle 1 1 [21, 19]])
theorem V_0_5_3 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 5 default).2.2
    E_0_5_3.1 false (samePerms.contains E_0_5_3.1) E_0_5_3.2.1 E_0_5_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_5_4 : PEnt := ([2, 0, 1, 3, 4], none,
  [.cycle 3 1 [21, 19]])
theorem V_0_5_4 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 5 default).2.2
    E_0_5_4.1 false (samePerms.contains E_0_5_4.1) E_0_5_4.2.1 E_0_5_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_5_5 : PEnt := ([2, 0, 1, 4, 3], none,
  [.cycle 3 1 [19, 17]])
theorem V_0_5_5 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 5 default).2.2
    E_0_5_5.1 false (samePerms.contains E_0_5_5.1) E_0_5_5.2.1 E_0_5_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_5_6 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [15, 13]])
theorem V_0_5_6 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 5 default).2.2
    E_0_5_6.1 false (samePerms.contains E_0_5_6.1) E_0_5_6.2.1 E_0_5_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_5_7 : PEnt := ([4, 0, 1, 2, 3], none,
  [.cycle 3 1 [19, 17]])
theorem V_0_5_7 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 5 default).2.2
    E_0_5_7.1 false (samePerms.contains E_0_5_7.1) E_0_5_7.2.1 E_0_5_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_5_8 : PEnt := ([4, 0, 1, 3, 2], none,
  [.cycle 3 1 [21, 19]])
theorem V_0_5_8 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 5 default).2.2
    E_0_5_8.1 false (samePerms.contains E_0_5_8.1) E_0_5_8.2.1 E_0_5_8.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_0_5_9 : PEnt := ([4, 0, 2, 3, 1], none,
  [.cycle 1 1 [17, 15]])
theorem V_0_5_9 : checkPairCase (survO.getD 0 default).2.2 (survO.getD 5 default).2.2
    E_0_5_9.1 false (samePerms.contains E_0_5_9.1) E_0_5_9.2.1 E_0_5_9.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_0_5 : List PEnt := [E_0_5_0, E_0_5_1, E_0_5_2, E_0_5_3, E_0_5_4, E_0_5_5, E_0_5_6, E_0_5_7, E_0_5_8, E_0_5_9]

theorem C_0_5_cov : covB (survO.getD 0 default).1 (survO.getD 5 default).1 (survO.getD 0 default).2.2 (survO.getD 5 default).2.2 C_0_5 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_0_5_valid : ValidP (survO.getD 0 default).2.2 (survO.getD 5 default).2.2 C_0_5 := by
  intro c hc
  simp only [C_0_5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact V_0_5_0
  · exact V_0_5_1
  · exact V_0_5_2
  · exact V_0_5_3
  · exact V_0_5_4
  · exact V_0_5_5
  · exact V_0_5_6
  · exact V_0_5_7
  · exact V_0_5_8
  · exact V_0_5_9

end P20.E138
