module

public import OAI.Yamabe.Manifolds.Boundary

namespace OAI

/-! Local half-space chart condition. -/

@[expose] public section

namespace Yamabe.Manifolds

open Set

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞}

/-- HasBoundaryCharts-space chart at `x`. -/
def BoundaryChartAt (n : ℕ∞) (x : X) : Prop :=
  ∃ (f : X → TangentFiber X) (g : E → X) (L : E →L[ℝ] ℝ), LocalInverseWithin n f g univ {z | 0 ≤ L z} x

lemma HasBoundaryCharts.halfAt (n : ℕ∞) [h : HasBoundaryCharts X n] (x : X) :
    BoundaryChartAt n x := h.chart _

lemma half_iff : HasBoundaryCharts X n ↔ ∀ x : X, BoundaryChartAt n x :=
  ⟨fun _ => HasBoundaryCharts.halfAt n, fun h => ⟨h⟩⟩

end Yamabe.Manifolds

end

end OAI
