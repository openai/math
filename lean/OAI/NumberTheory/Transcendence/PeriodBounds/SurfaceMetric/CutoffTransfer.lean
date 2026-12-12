module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DeckModels
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts

/-!
# Cutoff transfers to closed surface costs

Assembly interfaces. See especially L7635–47 of *Arithmetic estimates*.
`Nets`: use `find` to approximate on a finite cover and `land`
for cost convergence. `Beach` for exact Lipschitz transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped ENNReal

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped NNReal

universe u

section

variable {S U : Type}
  [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace U] [ChartedSpace ℂ U]
  {p : U → S}

/-- Lipschitz approximations on the compactified finite cover. Their
pullbacks have a common local Lipschitz bound computed with the metric
on the *base S*. Equality holds eventually over any compact.
No equivariance of `F` required. -/
structure Roof.Approx (r : Roof p) (g : ConformalMetric S) {X : Type u} [PseudoMetricSpace X]
    (f : U → X) (F : ℕ → r.cap.X → X) : Prop where
  lip (n : ℕ) : Lip (F n)
  span : ∃ d : Depth S, ∀ n, d.Span g p (F n ∘ r.cap.ι ∘ r.q)
  eq (K : Set S) (hc : IsCompact K) :
    ∀ᶠ n in atTop, ∀ x, p x ∈ K → F n (r.cap.ι (r.q x)) = f x

variable {X : Type u} [MetricSpace X]

/-- Cost convergence on this approximation, in both the extended
and ordinary reals form. -/
structure Roof.Land [WSpace X] [Space X] [MeasurableSpace S]
    (r : Roof p) (B : Form X) (f : U → X) (F : ℕ → r.cap.X → X) : Prop where
  lt_top (n : ℕ) : cost (F n) < ∞
  tendsto : Tendsto (fun n => cost (F n)) atTop
    (𝓝 ((Nat.card (deck r.b) : ℝ≥0∞) * B.bill p f univ))
  real : Tendsto (fun n => (cost (F n)).toReal) atTop
    (𝓝 ((Nat.card (deck r.b) : ℝ) * B.J p f))

structure Roof.Find [Space X]
    (r : Roof p) (g : ConformalMetric S) (f : U → X) : Prop where
  simple : ∃ F, r.Approx g f F
  inside (K : Set X) (hc : ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ t, chord x y t ∈ K)
      (h : ∀ x, f x ∈ K) :
    ∃ F, r.Approx g f F ∧ ∀ n y, F n y ∈ K

end

class Nets : Prop where
  find
    {S U : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
    {p : U → S} {g : ConformalMetric S}
    {X : Type u} [MetricSpace X] [Space X]
    {ρ : deck p →* (X ≃ᵢ X)} {f : U → X}
    (hc : Coast g p) (hf : Admissible g ρ f) (r : Roof p)
    (hk : r.ψ.ker ≤ ρ.ker) :
    r.Find g f
  land
    {S U : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
    {p : U → S} {g : ConformalMetric S} {r : Roof p}
    {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
    {ρ : deck p →* (X ≃ᵢ X)} {B : Form X} {f : U → X}
    (hc : Coast g p)
    (hB : B.Valid) (h : ∀ γ, B.MapsTo B (ρ γ))
    (hf : Admissible g ρ f)
    {F : ℕ → r.cap.X → X} (ha : r.Approx g f F) :
    r.Land B f F

/-- A Lipschitz extension on the compactification already
certifies admissibility and the total cost. -/
class Beach : Prop where
  reaches
    {S U : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
    {p : U → S} {g : ConformalMetric S}
    {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
    {ρ : deck p →* (X ≃ᵢ X)} {B : Form X} {f : U → X}
    (hc : Coast g p)
    (hB : B.Valid) (h : ∀ γ, B.MapsTo B (ρ γ))
    (hf : Equivariant ρ f)
    (r : Roof p) (F : r.cap.X → X) (hF : Lip F)
    (he : ∀ x, F (r.cap.ι (r.q x)) = f x) :
    Admissible g ρ f ∧ cost F = Nat.card (deck r.b) * B.bill p f univ

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
