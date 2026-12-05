module

public import OAI.Yamabe.Fredholm.Orientation
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Equiv

namespace OAI

/-!
# Oriented local models for trace

This interface between the analytic finite-dimensional approximation and
Alexander–Spanier duality intentionally uses first-order germs only.
Different charts may have different (finite-dimensional) targets; varying
the target will be convenient on moduli spaces presented via kernels of
stabilized operators.
-/

@[expose] public section

namespace Yamabe.Cohomology.AlexanderSpanier

open Yamabe.Fredholm Filter Topology Asymptotics

/-- `f` restricts to an open embedding on some neighborhood of `x`. -/
def LocalChart {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] (f : X → E) (x : X) :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsOpenEmbedding (U.domRestrict f)

/-- Topological manifold hypothesis used for vanishing above dimension. -/
def LocalDimension (d : ℤ) (X : Type*) [TopologicalSpace X] :=
  ∀ x : X, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E), (Module.finrank ℝ E : ℤ) = d ∧ ∃ f : X → E, LocalChart f x

/-- First-order oriented atlas. A chart at `x` is a function `f : X → E`
with `positive o f x`, where `o` is a choice of orientation on the
model space `E`. We do not require a maximal atlas. -/
structure TraceAtlas (d : ℤ) (X : Type*) [TopologicalSpace X] where
  positive : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    LinearOrientation E → (X → E) → X → Prop
  chart : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {o : LinearOrientation E} {f : X → E} {x}, positive o f x → LocalChart f x
  dim : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {o : LinearOrientation E} {f : X → E} {x}, positive o f x → (Module.finrank ℝ E : ℤ) = d
  persist : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {o : LinearOrientation E} {f : X → E} {x}, positive o f x → ∀ᶠ z in 𝓝 x, positive o f z
  cover : ∀ x, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (o : LinearOrientation E) (f : X → E), positive o f x
  compare : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {o : LinearOrientation E} {f : X → E} {p : LinearOrientation F} {g : X → F} {x},
    positive o f x → positive p g x →
    ∃ e : E ≃L[ℝ] F, LinearOrientation.map e.toLinearEquiv o = p ∧
      (fun z => g z - g x - e (f z - f x)) =o[𝓝 x] fun z => f z - f x

namespace TraceAtlas

variable {d d' : ℤ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem locDim (t : TraceAtlas d X) : LocalDimension d X := by
  intro x
  obtain ⟨E, g, v, k, _, f, h⟩ := t.cover x
  exact ⟨E, g, v, k, t.dim h, f, t.chart h⟩

/-- Local compatibility of an embedding `i` onto an open subset of the zero fiber
of `g`, for trace naturality. Tangent before normal. Does not assert global injectivity. -/
def ProductCharts (t : TraceAtlas d X) (u : TraceAtlas d' Y) (i : X → Y)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (g : Y → E) (o : LinearOrientation E) :=
  ∀ x : X, ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (p : LinearOrientation F) (a : X → F) (b : Y → F × E),
    t.positive p a x ∧ u.positive (LinearOrientation.prod p o) b (i x) ∧
      (∀ᶠ z in 𝓝 x, b (i z) = (a z, 0)) ∧ ∀ᶠ y in 𝓝 (i x), (b y).2 = g y

end TraceAtlas
end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
