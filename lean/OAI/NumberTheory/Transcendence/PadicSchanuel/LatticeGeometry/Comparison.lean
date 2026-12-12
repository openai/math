module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.LaurentApproximations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ExpressionReflection

/-!
# Metric comparison from lattice presentations

The comparison theorem represents the transformed expressions in a space
of nonpositive curvature and compares distances after permitted maps.
-/

@[expose] public section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration ThermalPrice MetricComparison

def HasExpressionDistanceComparison : Prop :=
  ∀ [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan}
      {w : Waist j.plan} {s : ArchimedeanPhases j f w} (d : PairedEvaluations u s),
    ExpressionDistanceComparison d.permit w () s.θ

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry
