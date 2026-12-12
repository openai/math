module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitCosts

/-!
# Germ version of the orbit theorem

A local orbit chart with a local multiplication.
A map tests against it if, after an isometry preserving the form,
it is given by the orbit chart in differentiable coordinates through
its center.

Solution assembly interface for C.27 and §G.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [MetricSpace X]

/-- Local multiplication and equivariance witnessing orbit status. -/
structure Wheel (B : Form X) (a : E) (f : E → X) where
  lip : ∃ K, ∃ s ∈ 𝓝 a, LipschitzOnWith K f s
  join : E × E → E
  smooth : ContDiffAt ℝ 1 join (a, a)
  unit : ∀ᶠ u in 𝓝 a, join (a, u) = u ∧ join (u, a) = u
  move : E → X → X
  iso : ∀ᶠ u in 𝓝 a, Isometry (move u) ∧ B.MapsTo B (move u)
  acts : ∀ᶠ p in 𝓝 (a, a), f (join p) = move p.1 (f p.2)

structure Wheel.Reads (B : Form X) (a : E) (f : E → X) (D : Dial E) : Prop where
  metric : HasQAt f (fun v => D.p v v) a
  speed (c : ℝ → E) (v : E) (h : HasDerivAt c v 0) (h0 : c 0 = a) :
    Tendsto (fun t => dist (f (c t)) (f a) ^ 2 / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (D.p v v))
  test {s : Set ℂ} (hs : IsOpen s) (g : ℂ → X) (L : ℂ → ℂ →L[ℝ] E)
      (h : ∀ z ∈ s, ∃ (i : X → X) (c : ℂ → E), Isometry i ∧ B.MapsTo B i ∧
        c z = a ∧ HasStrictFDerivAt c (L z) z ∧ i ∘ g =ᶠ[𝓝 z] f ∘ c) :
    LocallyLipschitzOn s g ∧ ∀ᵐ z ∂volume.restrict s, D.At B g z (L z)

class Engine.{u,v} : Prop where
  dial
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type v} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
      [PureSpace X]
    {B : Form X} (hB : B.Valid) {a : E} {f : E → X} (W : Wheel B a f) :
    ∃ D, Wheel.Reads B a f D

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
