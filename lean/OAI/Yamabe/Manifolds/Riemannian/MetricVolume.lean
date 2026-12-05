module

public import OAI.Yamabe.Manifolds.Gram.OrientationGram
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity

namespace OAI

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

open Yamabe.Fredholm

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Riemannian

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X E]

/-- Oriented metric volume n-form. -/
def volumeForm (g : Riemannian X) (o : Orientation X) (n : ℕ) : Form X ℝ n :=
  fun x => Gram.volForm (g x) (o x) n

/-- Ratio by the oriented metric volume form. -/
def ratio (g : Riemannian X) (o : Orientation X) {n : ℕ} (ω : Form X V n) : X → V :=
  fun x => Gram.ratio (g x) (o x) (ω x)

end Riemannian

end Yamabe.Manifolds

end

end

end OAI
