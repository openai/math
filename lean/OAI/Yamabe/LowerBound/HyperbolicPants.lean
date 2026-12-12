module

public import OAI.Yamabe.LowerBound.IdealMetric
import OAI.Yamabe.LowerBound.CuspArea
import OAI.Yamabe.LowerBound.IdealTriangle.InitialChart
import OAI.Yamabe.LowerBound.IdealTriangle.ReflectionCorrectedChart
import OAI.Yamabe.LowerBound.IdealTriangle.Injectivity
import OAI.Yamabe.LowerBound.IdealTriangle.MetricDescent

/-!
Construct the ideal metric on the fixed pair of pants with exact cusp coordinates and area at
most 2π.
-/

namespace OAI

namespace Yamabe.LowerBound

/-- Hyperbolic geometry on the core interior, with exact cusp form
near cuffs and volume at most 2π. -/
public theorem exists_idealMetric : ∃ g, IdealMetric g := by
  obtain ⟨f, hf⟩ := IdealTriangle.exists_symmetricParametrization IdealTriangle.exists_panelParametrization
  obtain ⟨m, ch, vol, cuff⟩ := IdealTriangle.idealMetric_of_symmetricParametrization cuspMetric cuspMetric_apply
    (volume_cuspMetric IdealTriangle.triangle_measurable IdealTriangle.triangle_pos) hf hf.toPanelParametrization.injOn
  exact ⟨m, ch, vol, cuff⟩

end Yamabe.LowerBound

end OAI
