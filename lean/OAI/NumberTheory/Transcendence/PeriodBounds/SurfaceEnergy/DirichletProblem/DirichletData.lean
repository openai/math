module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.FlatEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.WeakFields

/-!
# Ordinary Dirichlet principle

*Arithmetic estimates* §§C.6 and C.8. Supplement to FlatEnergy. Even for Hilbert flats,
the cost is the Dirichlet minimum; smooth regularity at boundary;
even ambient competitors. Interior Lipschitz convention; also
a weak convention using finite projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DirichletProblem
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

universe u v

open WeakCalculus WeakCalculus.Fleck

section Notions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {Y : Type*} [MetricSpace Y] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Classical competitor, continuous up to boundary; locally Lipschitz
in the interior. -/
structure Cut (P : ι → SurfaceEnergy.Port S) (a : ι → Y) (f : S → Y) : Prop where
  cont : ContinuousOn f (sea P)
  eq (i) : EqOn f (fun _ => a i) ((P i).disk \ (P i).core)
  lip (c : Tile S) : LocallyLipschitzOn (part (ocean P) c) (f ∘ c)

variable [MeasurableSpace S]

/-- Dirichlet integral via the metric differential; total energy measure. -/
def Spectrum (P : ι → SurfaceEnergy.Port S) (f : S → Y) (μ : Measure S) : Prop :=
  ∀ (c : Tile S) (K : Set ℂ), MeasurableSet K → K ⊆ c.source →
    μ (c '' K) = ∫⁻ z in K ∩ part (ocean P) c, ENNReal.ofReal (dirichlet 1 (f ∘ c) z)

def integral (P : ι → SurfaceEnergy.Port S) (f : S → Y) : ℝ≥0∞ :=
  (Classical.epsilon (Spectrum P f)) univ

/-- Sobolev convention: competitors with weak partials and boundary
trace tested on every finite projection; Dirichlet integral
defined as the supremum of finite projection energies.
Here we use finite linear contractions for "projection".
Explicit epigraph formulation. No identification of arbitrary
competitors with any other Sobolev theory needed. -/
def Test (P : ι → SurfaceEnergy.Port S) (a : ι → H) (f : S → H) (t : ℝ≥0∞) : Prop :=
  ∀ (d : Type) [Fintype d] (p : H →L[ℝ] EuclideanSpace ℝ d),
    ‖p‖ ≤ 1 →
    ∃ (q : d → Fleck.Fields S) (μ : d → Measure S),
      (∀ j, WeakOn (ocean P) (fun x => p (f x) j) (q j)) ∧
      (∀ j, traces P (fun i => p (a i) j) (fun x => p (f x) j)) ∧
      (∀ j, Fleck.Tracks (ocean P) (q j) (μ j)) ∧
      ∑ j, μ j univ ≤ t

structure Perfect (P : ι → SurfaceEnergy.Port S) (a : ι → H) (f : S → H) (cost : ℝ)
    : Prop extends Cut P a f where
  analytic (c : Tile S) (z) (hz : z ∈ c.source) (he : c z ∈ sea P) :
    ∃ g, AnalyticAt ℝ g z ∧ f ∘ c =ᶠ[𝓝[c ⁻¹' sea P] z] g
  harmonic (c : Tile S) :
    InnerProductSpace.HarmonicOnNhd (f ∘ c) (part (ocean P) c)
  smooth (c : Tile S) :
    ContDiffOn ℝ 1 (f ∘ c) (part (ocean P) c)
  bulk : Lip f
  nonneg : 0 ≤ cost
  exactCost : integral P f = ENNReal.ofReal cost
  least {g t} : Test P a g t → ENNReal.ofReal cost ≤ t

end Notions

structure Witness {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
    {ι : Type} (P : ι → SurfaceEnergy.Port S) : Prop where
  energy
      {Y : Type u} [MetricSpace Y] [Space Y] {a : ι → Y} {f : S → Y}
      (hf : Cut P a f) :
    (∃ μ, Spectrum P f μ ∧ μ (ocean P)ᶜ = 0 ∧ integral P f = μ univ) ∧
    (∀ g μ ν, EqOn f g (ocean P) → Spectrum P f μ → Spectrum P g ν → μ = ν) ∧
    ∀ c : Tile S, AEStronglyMeasurable (dirichlet 1 (f ∘ c))
      (volume.restrict (part (ocean P) c))
  classic
      {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (a : ι → H) (f : S → H)
      (hc : ContinuousOn f (sea P))
      (he : ∀ i, EqOn f (fun _ => a i) ((P i).disk \ (P i).core))
      (hs : ∀ c : Tile S, ContDiffOn ℝ 1 (f ∘ c) (part (ocean P) c)) :
    Cut P a f ∧
    ∀ (c : Tile S) (z), z ∈ part (ocean P) c →
      DifferentiableAt ℝ (f ∘ c) z ∧
      dirichlet 1 (f ∘ c) z =
        (‖fderiv ℝ (f ∘ c) z 1‖^2 + ‖fderiv ℝ (f ∘ c) z Complex.I‖^2) / 2
  space {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Nonempty (Space H)
  test
      {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {a : ι → H} {f : S → H}
      (hf : Cut P a f) :
    Test P a f (integral P f)
  price
      {d : Type} [Fintype d] (b : ι → EuclideanSpace ℝ d) :
    Perfect P b (FlatEnergy.stone P b) (FlatEnergy.price P b)
  flat
      {X : Type v} [MetricSpace X] [Space X] [CompleteSpace X]
      [WSpace X] [DiskSpace X] [PureSpace X]
      {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {e : H → X} (he : Isometry e) (a : ι → H) :
    ∃ f, Perfect P a f (fee P (e ∘ a)) ∧
      Filled P (e ∘ a) (e ∘ f) ∧
      Cut P (e ∘ a) (e ∘ f) ∧
      Lip (e ∘ f) ∧
      integral P (e ∘ f) = integral P f ∧
      ∀ g, Cut P (e ∘ a) g → integral P f ≤ integral P g

def Claim : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S] [IsSurface S]
    [BorelSpace S] [CompactSpace S] {ι : Type} [Finite ι] {P : ι → SurfaceEnergy.Port S},
    Legal P → Witness.{u,v} P

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DirichletProblem
