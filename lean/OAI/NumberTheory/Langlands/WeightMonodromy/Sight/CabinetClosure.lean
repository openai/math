module

public import OAI.NumberTheory.Langlands.Cabinet
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.ParallelPlus
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.CabinetLimit
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe.ProbePole
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Transport.ParallelMotion
import OAI.NumberTheory.Langlands.EN.UltraClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.Geometry.Langlands.SmoothingClosure
import OAI.NumberTheory.Langlands.BTProb.ProbLimitClosure
import OAI.NumberTheory.Langlands.EN.Screen.GuardLimit
import OAI.NumberTheory.Langlands.LMS.Resize.ResizeGaussian
import OAI.NumberTheory.Langlands.EN.BayFinal

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Geometry.Langlands

open EN

public theorem probeReady : ProbeAPI := by
  exact Probe.probeAPI

attribute [local instance] probeReady ultraResults BTProb.hasLimits Screen.limitTheory

attribute [local instance] FixedBayTheorem.proved

local instance : Transport.ResizeFacts where
  centered f _ x hx := (f.centered_apply x).mpr hx
  gaussian f _ x hx := f.gaussian_apply x hx

public theorem cabinetReady : CabinetAPI := by
  exact cabinetAPI smoothingAPI

public theorem parallelBaseReady : ParallelBase := by
  exact Transport.base

public theorem parallelPlusReady : ParallelPlus := by
  exact Transport.plus

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
