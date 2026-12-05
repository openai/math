module

public import OAI.Yamabe.Fredholm.ManifoldOrientation
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
public import OAI.Yamabe.Manifolds.Density.Integral

namespace OAI

/-!
# Integration of top forms: definitions

Convert top forms to densities by multiplying by the orientation.
-/

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Orientation

variable {X E : Type*}
  [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ}

/-- The density represented by a top form. -/
def density (o : Orientation X) (ω : Form X V n) : Density X n V :=
  fun x e => (o x).sgn e • ω x (Density.col e)

variable [MeasurableSpace X]

/-- Integrate an n-form over a subset in an oriented n-manifold. -/
def integralForm (o : Orientation X) (s : Set X) (ω : Form X V n) : V :=
  Density.integral (o.density ω) s

/-- Integrability of an n-form on a subset. -/
def IntegrableForm (o : Orientation X) (s : Set X) (ω : Form X V n) : Prop :=
  Density.Integrable (o.density ω) s

end Yamabe.Manifolds.Orientation

end

end

end OAI
