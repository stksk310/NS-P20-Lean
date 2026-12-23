module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_7_24_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [13, 11]])
theorem V_7_24_0 : checkPairCase (survO.getD 7 default).2.2 (survO.getD 24 default).2.2
    E_7_24_0.1 false (samePerms.contains E_7_24_0.1) E_7_24_0.2.1 E_7_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_7_24_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [13, 11]])
theorem V_7_24_1 : checkPairCase (survO.getD 7 default).2.2 (survO.getD 24 default).2.2
    E_7_24_1.1 false (samePerms.contains E_7_24_1.1) E_7_24_1.2.1 E_7_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_7_24_2 : PEnt := ([0, 2, 3, 1, 4], none,
  [.cycle 1 1 [13, 11]])
theorem V_7_24_2 : checkPairCase (survO.getD 7 default).2.2 (survO.getD 24 default).2.2
    E_7_24_2.1 false (samePerms.contains E_7_24_2.1) E_7_24_2.2.1 E_7_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_7_24_3 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [11, 9]])
theorem V_7_24_3 : checkPairCase (survO.getD 7 default).2.2 (survO.getD 24 default).2.2
    E_7_24_3.1 false (samePerms.contains E_7_24_3.1) E_7_24_3.2.1 E_7_24_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_7_24_4 : PEnt := ([3, 0, 2, 4, 1], none,
  [.cycle 1 1 [11, 9]])
theorem V_7_24_4 : checkPairCase (survO.getD 7 default).2.2 (survO.getD 24 default).2.2
    E_7_24_4.1 false (samePerms.contains E_7_24_4.1) E_7_24_4.2.1 E_7_24_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_7_24 : List PEnt := [E_7_24_0, E_7_24_1, E_7_24_2, E_7_24_3, E_7_24_4]

theorem C_7_24_cov : covB (survO.getD 7 default).1 (survO.getD 24 default).1 (survO.getD 7 default).2.2 (survO.getD 24 default).2.2 C_7_24 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_7_24_valid : ValidP (survO.getD 7 default).2.2 (survO.getD 24 default).2.2 C_7_24 := by
  intro c hc
  simp only [C_7_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact V_7_24_0
  · exact V_7_24_1
  · exact V_7_24_2
  · exact V_7_24_3
  · exact V_7_24_4

end P20.E138
