module

public import OAI.Yamabe.Surgery.ToricCorner.FormsBasic

namespace OAI

/-!
# Size and torsion bounds in toric corner coordinates

A metric balanced with respect to the angular scales `X` and `Y` has
both short angular circles and bounded radial plot derivatives when
one uses the indicated scales also to rescale the momentum coordinates
on each chart.
-/

public section

noncomputable section

namespace Yamabe.Surgery.ToricCorner

/-- Compare momentum and angular norms with model scales. -/
structure MetricCoefficients.Balanced (d : MetricCoefficients) (C X Y : ℝ) : Prop where
  x : d.matrix 0 0 * X^2 ≤ C
  y : d.matrix 1 1 * Y^2 ≤ C
  angularNormX : (d.matrix⁻¹) 0 0 ≤ C * X^2
  angularNormY : (d.matrix⁻¹) 1 1 ≤ C * Y^2

/-- The bounds we track even in regions where the torsion need not be tiny. -/
structure Bounds (f : Vec → MetricCoefficients) (p : Vec) (C X Y : ℝ) : Prop where
  good : (f p).IsPositive
  lower : C⁻¹ ≤ (f p).weight
  upper : (f p).weight ≤ C
  balanced : (f p).Balanced C X Y
  p_le : normalizedCurl f p ≤ 1/1000000
  q_le : defectNorm f p ≤ C
  grad : logWeightGradientNorm f p ≤ C

/-- A condition ensuring small torsion at this point. -/
@[expose] def SmallDefects (f : Vec → MetricCoefficients) (p : Vec) (ε : ℝ) : Prop :=
  normalizedCurl f p ≤ ε ∧ defectNorm f p ≤ ε

end Yamabe.Surgery.ToricCorner

end

end

end OAI
