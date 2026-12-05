module

public import OAI.Yamabe.Manifolds.Density.FrameEvaluation
public import OAI.Yamabe.Manifolds.Gram.Forms

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds

namespace Gram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gramMatrix {n : ℕ} (g : Gram E) (e : (Fin n → ℝ) →L[ℝ] E) :
    Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => g (Density.col e i) (Density.col e j)

/-- Metric density evaluated on frame. -/
def density {n : ℕ} (g : Gram E) (e : (Fin n → ℝ) →L[ℝ] E) : ℝ :=
  Real.sqrt (g.gramMatrix e).det

/-- Relative density of two metrics on one tangent space. -/
def relativeDensity (g h : Gram E) : ℝ :=
  let e := Density.someFrame E (Module.finrank ℝ E)
  g.density e / h.density e

end Gram

end Yamabe.Manifolds

end

end

end OAI
