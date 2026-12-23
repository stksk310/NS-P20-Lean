module

public import P20.Certificates.MidTables.MC_0
public import P20.Certificates.MidTables.MC_1
public import P20.Certificates.MidTables.MC_2
public import P20.Certificates.MidTables.MC_3
public import P20.Certificates.MidTables.MC_4
public import P20.Certificates.MidTables.MC_5
public import P20.Certificates.MidTables.MC_6
public import P20.Certificates.MidTables.MC_7
public import P20.Certificates.MidTables.MC_8
public import P20.Certificates.MidTables.MC_9
public import P20.Certificates.MidTables.MC_10
public import P20.Certificates.MidTables.MC_11
public import P20.Certificates.MidTables.MC_12
public import P20.Certificates.MidTables.MC_13
public import P20.Certificates.MidTables.MC_14
public import P20.Certificates.MidTables.MC_15
public import P20.Certificates.MidTables.MC_16
public import P20.Certificates.MidTables.MC_17
public import P20.Certificates.MidTables.MC_18
public import P20.Certificates.MidTables.MC_19
public import P20.Certificates.MidTables.MC_20
public import P20.Certificates.MidTables.MC_21
public import P20.Certificates.MidTables.MC_22
public import P20.Certificates.MidTables.MC_23

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138

def allMC : List Group :=
  MC_0 ++
  MC_1 ++
  MC_2 ++
  MC_3 ++
  MC_4 ++
  MC_5 ++
  MC_6 ++
  MC_7 ++
  MC_8 ++
  MC_9 ++
  MC_10 ++
  MC_11 ++
  MC_12 ++
  MC_13 ++
  MC_14 ++
  MC_15 ++
  MC_16 ++
  MC_17 ++
  MC_18 ++
  MC_19 ++
  MC_20 ++
  MC_21 ++
  MC_22 ++
  MC_23

theorem allMC_ok : midGroupOK allMC = true := by
  simp only [allMC, midGroupOK_append, MC_0_ok, MC_1_ok, MC_2_ok, MC_3_ok, MC_4_ok, MC_5_ok, MC_6_ok, MC_7_ok, MC_8_ok, MC_9_ok, MC_10_ok, MC_11_ok, MC_12_ok, MC_13_ok, MC_14_ok, MC_15_ok, MC_16_ok, MC_17_ok, MC_18_ok, MC_19_ok, MC_20_ok, MC_21_ok, MC_22_ok, MC_23_ok, Bool.and_self]

theorem allMC_cov : midCovB allMC = true := by decide +kernel

theorem midCov138 : MidCov := midCov_of allMC_ok allMC_cov

end P20.E138
