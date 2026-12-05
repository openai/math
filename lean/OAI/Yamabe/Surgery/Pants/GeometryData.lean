module

public import OAI.Yamabe.Surgery.Pants.SurfaceModel
public import OAI.Yamabe.Manifolds.Alternating.Forms
public import OAI.Yamabe.Manifolds.Riemannian.Metric

namespace OAI

/-!
# Geometry of the pair of pants: definitions

`metric` is the smooth hyperbolic reference metric. Unlike the metrics used for calibration,
it has no small collars: in cuff coordinates it has a fixed waist size `Klein.C`.
The metric volume form `area` (positive on the front side regarded in the Klein model)
is used as a fixed symplectic form throughout calibration.
-/

public section
noncomputable section

open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

namespace Yamabe.Surgery.Pants

@[expose] def PanelMetric (g : Riemannian Pants) : Prop :=
  ∀ (b : Bool) x, x ∈ W → ∀ u v,
    g (panel b x) (diff (panel b) x u) (diff (panel b) x v) = Klein.g x u v

@[expose] def PanelArea (ω : Pants → Alternating (ℝ × ℝ) ℝ 2) : Prop :=
  ∀ (b : Bool) x, x ∈ W → ∀ u v,
    ω (panel b x) ![diff (panel b) x u, diff (panel b) x v] =
      (if b then -1 else 1 : ℝ) * Klein.area x u v

/-- The reference hyperbolic metric. -/
def metric : Riemannian Pants := Classical.epsilon PanelMetric

/-- The reference hyperbolic area form. -/
def area : Pants → Alternating (ℝ × ℝ) ℝ 2 := Classical.epsilon PanelArea

theorem panelMetric_of_exists : (∃ g, PanelMetric g) → PanelMetric metric :=
  Classical.epsilon_spec

theorem panelArea_of_exists : (∃ ω, PanelArea ω) → PanelArea area :=
  Classical.epsilon_spec

end Yamabe.Surgery.Pants

end

end

end OAI
