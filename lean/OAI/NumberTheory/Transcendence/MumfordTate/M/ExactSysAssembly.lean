module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactModelResults
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSysPure
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory

/-!
# Measurement targets for geometric systems
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open Betti

theorem ModelResults.assemblyStep
    [SysTheory] [Geo.Mixed] [Resolution] [HodgePolar]
    [FrameRule.Reduction] [StiffGeometry] [Geo.Lowest]
    (sharp : TopAffine.Sharp) (farm : FarmMeasurement)
    (rk : ProjectiveRanks) (hl : ProjectiveLefschetz) :
    ModelResults where
  result pp _ := (conclusions pp sharp farm rk hl).1
  boundedResult pp _ := (conclusions pp sharp farm rk hl).2

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
