module

public import OAI.Yamabe.Manifolds.Riemannian.Metric
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.Alternating.Forms

namespace OAI

/-!
# Forms in a solder field

Given a solder field with values in standard Euclidean space, we can evaluate forms in
the solder gauge. This gives the norm of a form, and the scalar coefficient of a top form
with respect to the induced volume form.
-/

@[expose] public section

noncomputable section
namespace Yamabe.Manifolds
open Filter Set Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {d p : ℕ}

namespace Solder

variable (θ : Solder X (Rn d))

/-- The orthonormal frame induced by the solder field. -/
def frame (x : X) (i : Fin d) : TangentFiber X :=
  (θ x).inverse (Rn.basis d i)

/-- A form expressed in the solder field. -/
def unsolder (ω : X → Alternating (TangentFiber X) V p) (x : X) : Alternating (Rn d) V p :=
  Alternating.pull (θ x).inverse (ω x)

/-- The coefficient of a top form in the solder field. -/
def topScalar (ω : X → Alternating (TangentFiber X) V d) (x : X) : V :=
  ω x (θ.frame x)

/-- The operator norm of a form in the solder field. -/
def altNorm (ω : X → Alternating (TangentFiber X) V p) (x : X) : ℝ :=
  ‖θ.unsolder ω x‖

end Solder
end Yamabe.Manifolds

end

end

end OAI
