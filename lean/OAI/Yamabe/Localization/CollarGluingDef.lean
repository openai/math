module

public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
public import OAI.Yamabe.Uhlenbeck.ConcentrationThreshold
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.OrdinaryEquation
public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity

namespace OAI

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Localization.Seam.Patch

open Manifolds Monopole Set MeasureTheory Filter

/-- A universal tiny-energy threshold. -/
def curvatureThreshold : ℝ := Yamabe.Uhlenbeck.Compactness.threshold / 2

venues X E
variable {I : Type}

/-- A smooth solution with bounded spinor and tiny ASD energy. -/
structure CurvatureControlled (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : Configuration X) (L : ℝ) : Prop where
  smooth : B.SmoothConfig ⊤ z
  solves : q.operator B z = 0
  spin : ∀ x, ‖z.v x‖ ≤ L
  small : ∀ K : Set X, IsCompact K →
    (∫ x in K, ‖q.Fminus B z.A x‖ ^ 2 ∂q.metric.volumeMeasure) ≤ curvatureThreshold

/-- On the open set W: smooth convergence after gauge to a limiting solution. -/
structure SmoothGaugeLimit (l : Filter I) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : I → Configuration X) (u : I → X → SpinGaugeGroup) (z₀ : Configuration X) (W : Set X) : Prop where
  gauge : ∀ᶠ i in l, B.GaugeOn B ⊤ (u i) W
  conv : B.ConfigConvergesOn l ⊤ (fun i => B.act B (u i) (z i)) z₀ W
  smooth : ∀ x ∈ W, B.SmoothConfigAt ⊤ z₀ x
  solves : EqOn (q.operator B z₀) 0 W

/-- On a neighborhood of each compact set: convergence after Dirichlet gauges. -/
def DirichletCompactOn (l : Filter I) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : I → Configuration X) : Prop :=
  ∀ K : Set X, IsCompact K →
    ∃ W, IsOpen W ∧ K ⊆ W ∧ ∃ u z₀,
      SmoothGaugeLimit l q B z u z₀ W ∧
      ∀ᶠ i in l, ∀ x ∈ W, ¬Inside x → u i x = 1

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem DirichletCompactOn.whole [CompactSpace X]
    {l : Filter I} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : I → Configuration X}
    (h : DirichletCompactOn l q B z) :
    ∃ u z₀,
      SmoothGaugeLimit l q B z u z₀ univ ∧
      ∀ᶠ i in l, ∀ x ∈ univ, ¬Inside x → u i x = 1 := by
  obtain ⟨W, -, hW, h'⟩ := h univ isCompact_univ
  have : W = univ := Subset.antisymm (subset_univ W) hW
  subst W
  exact h'

end Yamabe.Localization.Seam.Patch

end

end

end OAI
