module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.SmoothBridge
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormResolution
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSoft
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCup
import Mathlib.Topology.EMetricSpace.Paracompact
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigCup

/-! # Deducing the de Rham theorem for smooth forms -/

public section

namespace OAI.NumberTheory.Transcendence.Analytic

theorem SmoothResolution.assemblyStep : SmoothResolution where
  soft X _ _ _ _ :=
    letI := TopologicalSpace.metrizableSpaceMetric X
    Form.soft X
  stalk X _ _ _ _ := Form.shConst_qiso X

open PlotCat Betti
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.Pairing.onCochains

theorem DrCmp.assemblyStep [SmoothResolution] : DrCmp := by
  let p := (AddMonoidHom.mul : ℂ →+ ℂ →+ ℂ)
  let F := (PlotCat.smoothTest .smooth).op
  exact DrCmp.of_cups _ _ ((Test.middleCup p).whisker F)
    (smoothInto_cup _) (smoothAugment_cup _)
    (fun x => Test.cup_toMiddle p (F.obj x))
    (fun x => Test.cup_constToMiddle p (F.obj x))

end OAI.NumberTheory.Transcendence.Analytic
