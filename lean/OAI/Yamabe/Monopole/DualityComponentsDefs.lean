module

public import OAI.Yamabe.Manifolds.Riemannian.Metric
public import OAI.Yamabe.Monopole.SpinFormsDef

namespace OAI

/-!
# Self-dual components via a coframe / solder
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe

open Manifolds Monopole
open scoped Yamabe.NormedInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Monopole.DualityComponents

/-- Self-dual components of a two-form in a coframe. -/
def plusVia (c : E →L[ℝ] E4) : Alternating E V 2 →L[ℝ] DualityComponents V :=
  plus ∘L Alternating.pullL c.inverse

/-- Anti-self-dual components of a two-form in a coframe. -/
def minusVia (c : E →L[ℝ] E4) : Alternating E V 2 →L[ℝ] DualityComponents V :=
  minus ∘L Alternating.pullL c.inverse

theorem plusVia_apply (c : E →L[ℝ] E4) (ω : Alternating E V 2) :
    plusVia c ω = plus (Alternating.pull c.inverse ω) := rfl

theorem minusVia_apply (c : E →L[ℝ] E4) (ω : Alternating E V 2) :
    minusVia c ω = minus (Alternating.pull c.inverse ω) := rfl

end Monopole.DualityComponents

namespace Manifolds.Solder

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E]

/-- Self-dual components of a two-form in a solder frame. -/
def sd (θ : Solder X E4) (ω : X → Alternating (TangentFiber X) V 2) : X → DualityComponents V :=
  fun x => DualityComponents.plusVia (θ x) (ω x)

/-- Anti-self-dual components of a two-form in a solder frame. -/
def asd (θ : Solder X E4) (ω : X → Alternating (TangentFiber X) V 2) : X → DualityComponents V :=
  fun x => DualityComponents.minusVia (θ x) (ω x)

/-- Norm square of a two-form (for an inner-product-space coefficient). -/
def twoNormSq (θ : Solder X E4) (ω : X → Alternating (TangentFiber X) V 2) : X → ℝ :=
  fun x => (‖θ.sd ω x‖ ^ 2 + ‖θ.asd ω x‖ ^ 2) / 2

end Manifolds.Solder

end Yamabe

end

end

end OAI
