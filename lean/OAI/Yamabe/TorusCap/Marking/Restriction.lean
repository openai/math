module

public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Clutching.MarkedFilling

namespace OAI

/-!
# Marking closed monopole problem at a cap

Here D is the cap (`DiskBundle`), j its inclusion, v a marking
(see `Clutching.MarkedFillings.IsMark`).
-/

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Marking

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching.MarkedFillings
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

section
variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subgroup cut for gauges of a marked combined bundle:
require null homotopy on the cap. -/
def gaugeSubgroup {D : Type} [TopologicalSpace D] (j : D → X) (v : D → SpinGaugeGroup) :
    Set (X → SpinGaugeGroup) :=
  {g | HomotopicToOne (capGauge j v v g)}

/-- Torus cap restriction of a configuration, in the marked frame. -/
def restriction {D : Type} [TopologicalSpace D] [Space D]
    {F : Type} [Model D F] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : D → X) (B : Bundle X SpinGaugeGroup) (v : D → SpinGaugeGroup) (z : Configuration X) :
    Configuration D :=
  (B.pull j).act 1 v (Configuration.pull j z)

end

section Gauge

variable {X D : Type}

theorem capGauge_one (j : D → X) (v : D → SpinGaugeGroup) :
    capGauge j v v 1 = 1 := by
  funext d
  simp [capGauge]

theorem capGauge_mul (j : D → X) (v v' v'' : D → SpinGaugeGroup) (g h : X → SpinGaugeGroup) :
    capGauge j v v'' (g * h) = capGauge j v' v'' g * capGauge j v v' h := by
  funext d
  simp [capGauge, mul_assoc]

theorem capGauge_inv (j : D → X) (v v' : D → SpinGaugeGroup) (g : X → SpinGaugeGroup) :
    capGauge j v v' (g⁻¹) = (capGauge j v' v g)⁻¹ := by
  funext d
  simp [capGauge, mul_assoc]

end Gauge

end Yamabe.TorusCap.Marking

end

end

end OAI
