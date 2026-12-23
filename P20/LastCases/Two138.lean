module

public import P20.LastCases.MN138
public import P20.Certificates.Index.Idx138

@[expose] public section

/-!
# E138N Two138: the single-colour certificates that need stage 2 are those of `surv2`
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138

theorem allG_two2 : two2B allG = true := by decide +kernel

end P20.E138
