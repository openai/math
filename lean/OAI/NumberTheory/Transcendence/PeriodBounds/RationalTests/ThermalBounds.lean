module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Envelope

/-!
## Thermal price backing

See Clay and Glass (including for credits).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

section
variable {K : Type} [Field K]

open scoped Matrix.Norms.L2Operator

/-- Some individual rules from A.1. -/
structure FilteredBounds (B : ConicProfile K) (σ : K →+* ℂ) (t : ℝ) (q : Slip ℂ) : Prop where
  dense : DenseRange σ
  tpos : 0 < t
  nn {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x) : 0 ≤ q.ρ L x
  pos {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) {x} : x ≠ 0 → 0 < q.ρ L x
  zero {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) : q.ρ L 0 = 0
  smul {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x) (c : ℂ) :
    q.ρ L (c • x) = ‖c‖ ^ t * q.ρ L x
  cont {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) : Continuous (q.ρ L)
  prod {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (x) :
    q.ρ (Layout.pi L) (tpi x) = ∏ i, q.ρ (L i) (x i)
  kernel {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (L : Layout Plane X) (N : Layout Plane Y) (M : Matrix X Y K) (y : Y → ℂ) :
    q.ρ L (M.map σ *ᵥ y) ≤ B.ρ (L.prod N) (vec M) * ‖M.map σ‖ ^ t * q.ρ N y
  direct {X : Type} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] {x : I → X → ℂ} (hx : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition s L x)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    q.ρ L (∑ i, x i) ^ (width s + t/2)⁻¹ = ∑ i, q.ρ L (x i) ^ (width s + t/2)⁻¹

variable [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K]

/-- A few individual rules from A.1, needed only on K itself. -/
structure ThermalConstraints (B : ConicProfile K) (t : ℝ) (q : Slip K) : Prop where
  tpos : 0 < t
  nn {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x) : 0 ≤ q.ρ L x
  zero {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) : q.ρ L 0 = 0
  prod {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (x) :
    q.ρ (Layout.pi L) (tpi x) = ∏ i, q.ρ (L i) (x i)
  kernel {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (L : Layout Plane X) (N : Layout Plane Y) (M : Matrix X Y K) (y) :
    q.ρ L (M *ᵥ y) ≤ B.ρ (L.prod N) (vec M) * OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm M ^ t * q.ρ N y
  direct {X : Type} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] {x : I → X → K} (hx : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition s L x)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hw : 0 < width s) :
    q.ρ L (∑ i, x i) ^ (width s)⁻¹ = ∑ i, q.ρ L (x i) ^ (width s)⁻¹
  peak {X : Type} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] [Nonempty I] {x : I → X → K} (hx : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition s L x)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hw : width s = 0) :
    ∃ j, q.ρ L (∑ i, x i) = q.ρ L (x j)

end

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue in
structure VesselActs : Prop where
  clay_apply {K : Type} [Field K] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K] {D : Type} [NormedField D] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue D] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.IsNorm D]
      (σ : K →+* D) (dense : DenseRange σ) (iso : ∀ x, ν (σ x) = ν x) (t : ℝ) :
      ∃ e : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice D t ≃ₜ OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t, ∀ {X : Type} [Finite X] [Nonempty X]
        (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice D t) (L : Layout Plane X) x,
          (e P).ρ L x = P.ρ L (σ ∘ x)
  knead {K : Type} [Field K] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K] {B : ConicProfile K} {t : ℝ} {q : Slip K} (h : ThermalConstraints B t q) :
      ∃ P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t, ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) x,
        P.ρ L x = q.ρ L x
  glaze {K : Type} [Field K] {B : ConicProfile K} {σ : K →+* ℂ} {t : ℝ} {q : Slip ℂ}
      (F : FilteredBounds B σ t q) :
      ∃ P : Thermal t, ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) x,
        P.ρ L x = q.ρ L x

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
