import P20.Certificates.MidTables.MC_0
import P20.Certificates.MidTables.MC_1
import P20.Certificates.MidTables.MC_2
import P20.Certificates.MidTables.MC_3
import P20.Certificates.MidTables.MC_4
import P20.Certificates.MidTables.MC_5
import P20.Certificates.MidTables.MC_6
import P20.Certificates.MidTables.MC_7
import P20.Certificates.MidTables.MC_8
import P20.Certificates.MidTables.MC_9
import P20.Certificates.MidTables.MC_10
import P20.Certificates.MidTables.MC_11
import P20.Certificates.MidTables.MC_12
import P20.Certificates.MidTables.MC_13
import P20.Certificates.MidTables.MC_14
import P20.Certificates.MidTables.MC_15
import P20.Certificates.MidTables.MC_16
import P20.Certificates.MidTables.MC_17
import P20.Certificates.MidTables.MC_18
import P20.Certificates.MidTables.MC_19
import P20.Certificates.MidTables.MC_20
import P20.Certificates.MidTables.MC_21
import P20.Certificates.MidTables.MC_22
import P20.Certificates.MidTables.MC_23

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
