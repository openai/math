module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.InterpolationError

/-!
# Unit disk cost backing
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric MeasureTheory
open scoped NNReal

local notation "D" => closedBall (0 : ℂ) 1
local notation "A" => ball (0 : ℂ) 1

class DiskEnergyBounds.{u} : Prop where
  cost {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X]
    {B : Form X} (hB : B.Local) {f : ℂ → X} (hf : LocallyLipschitzOn D f) (b : ℝ) :
    IntegrableOn (B.cost f) A ∧ IntegrableOn (dirichlet 1 f) A ∧ IntegrableOn (B.beta f) A ∧
    rescaledCost B b f = (energy 1 f A + B.total f A) / b^2

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
