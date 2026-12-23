module

public import P20.Certificates.Index.Keys138

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138

open P20.Chk202 P20.Builder202
def R_0_12_keys : List (Option (Nat × Nat)) := []

theorem R_0_12_tabs : (runRoot (rootOf 0 [3, 6])).map osKey = R_0_12_keys := by decide +kernel

theorem R_0_12_hit : R_0_12_keys.all (keyHit keysL) = true := by decide +kernel

theorem R_0_12 : rootOK allG survO (rootOf 0 [3, 6]) = true :=
  rootOK_of allG_cov allG_wf allG_keys R_0_12_tabs R_0_12_hit

end P20.E138
