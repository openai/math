module

public import OAI.Yamabe.ExoticSphere
public import OAI.Yamabe.Invariant
import OAI.Yamabe.Conformal.EnergyBounds
import OAI.Yamabe.RoundObstruction.ScalarGap
import OAI.Yamabe.LowerBound.FillingMetrics

/-!
# Uniform bounds applied to all the fillings
-/

namespace OAI.Yamabe

open Surgery RoundObstruction

/-- A uniform positive gap, and both Yamabe bounds, on the whole sequence. -/
public theorem uniform_yamabe_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ j, Yamabe.YamabeBounds (filling j) c := by
  refine ⟨scalarGap, scalarGap_pos, ?_⟩
  intro j
  apply Conformal.yamabeBounds_of_energy scalarGap_pos
  · -- The nonzero degree gives a positive gap for every metric.
    obtain ⟨o, P, q, _, endpoint⟩ := (filling_is_calibrated_and_exotic j).2.1.exists_countedEndpoint
    intro g hg
    exact endpoint.scalarGap_sq_le_negativeScalarEnergy (filling_homeomorphic j)
      (TorusCap.fillingDegreeFormula_ne_zero j) hg
  · -- Cost ≤ 128π² + ε by construction.
    exact LowerBound.exists_metric_scalar_cost_le j

end OAI.Yamabe
