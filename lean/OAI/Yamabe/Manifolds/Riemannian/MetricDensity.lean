module

public import OAI.Yamabe.Manifolds.Density.Integral
public import OAI.Yamabe.Manifolds.Gram.GramVolume
public import OAI.Yamabe.Manifolds.Riemannian.Metric

namespace OAI

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

namespace Riemannian

variable {X E : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]

def density (g : Riemannian X) (n : ℕ) : Density X n ℝ := fun x => Gram.density (g x)

/-- Relative density `g/h`. -/
def relativeDensity (g h : Riemannian X) : X → ℝ := fun x => Gram.relativeDensity (g x) (h x)

/-- Volume measure of a Riemannian metric. -/
def volumeMeasure [MeasurableSpace X] (g : Riemannian X) : Measure X :=
  (g.density (Module.finrank ℝ E)).volume

end Riemannian

end Yamabe.Manifolds

end

end

end OAI
