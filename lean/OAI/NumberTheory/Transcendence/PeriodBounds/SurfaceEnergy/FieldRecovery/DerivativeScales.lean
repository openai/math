module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ConformalScales
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts

/-!
# On "normalized at scale h": derivative version

An addendum on §C.7 (*Arithmetic estimates*). Even a chart disk
on which we have only a derivative normalization
relative to another scale-h chart works. And on smooth
surfaces this includes an ordinary derivative normalization
relative to a smooth conformal metric.

Also a chart comparison for use in the gluing estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

/-- Literal scale-h coordinates: unit closed disk (r being unit
of length in the coordinate) sandwiched between reference
balls of radii comparable to h; hole radius comparable to c.
The `min 1 c` in `Net` just imposes c > 0 instead of c ∈ (0,1]. -/
structure Ground {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
    {ι : Type} (A h c : ℝ) (P : ι → Port S) : Prop extends Net A h (min 1 c) P where
  size (i : ι) :
    ∃ r, Stencil A h (P i).tile r ∧ (P i).radius ∈ Icc (c / A * r) (A * c * r)

/-- Size comparison used at scale h: a chart of the reference
size and comparability of the relative derivative-radius to c. -/
structure DerivativeScales {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
    {ι : Type} (A h c : ℝ) (P : ι → Port S) : Prop extends Net A h (min 1 c) P where
  size (i : ι) :
    ∃ (t : Tile S) (r : ℝ), Stencil A h t r ∧ t 0 = (P i).center ∧
      ‖deriv (t.symm ∘ (P i).tile) 0‖ * (P i).radius ∈
        Icc (c / A * r) (A * c * r)

/-- Relative size inclusion in a planar region. -/
class Kernel : Prop where
  interior (A : ℝ) (hA : 1 ≤ A) :
    ∃ δ ∈ Ioc (0 : ℝ) 1,
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      (p : Port S) (_ : p.sound)
      (t : Tile S) (r : ℝ) (_ : 0 < r) (_ : closedBall 0 r ⊆ t.source) (_ : t 0 = p.center)
      (_ : r ≤ A * ‖deriv (t.symm ∘ p.tile) 0‖ * p.radius)
      (u : Tile S) (s : ℝ) (_ : 0 < s) (_ : closedBall 0 s ⊆ u.source) (_ : u 0 = p.center)
      (_ : u '' closedBall 0 s ⊆ t '' closedBall 0 r)
      (v : Tile S) (_ : p.disk ∪ u '' closedBall 0 s ⊆ v.target),
      u '' closedBall 0 (δ*s) ⊆ p.disk

structure Finish : Prop where
  etch {S : Type} [MetricSpace S] [ChartedSpace ℂ S] {ι : Type}
      {A h c : ℝ} {P : ι → Port S} (n : Etch A h c P) :
    Ground A h c P
  ground {S : Type} [MetricSpace S] [ChartedSpace ℂ S] {ι : Type}
      {A h c : ℝ} {P : ι → Port S} (n : Ground A h c P) :
    DerivativeScales A h c P
  legal {S : Type} [MetricSpace S] [ChartedSpace ℂ S] {ι : Type}
      {A h c : ℝ} {P : ι → Port S} (n : DerivativeScales A h c P) :
    Legal P ∧ ∀ i, (puff P (Real.log 16) i).radius = 16 * (P i).radius

  smooth {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (ht : Tame S) (g : ConformalMetric S) (A : ℝ) (ha : 1 ≤ A) :
    ∃ B : ℝ, A ≤ B ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (ι : Type) (c : ℝ) (P : ι → Port S),
        let hit (D : ℝ) := ∀ i, g.stretch (P i).tile 0 * (P i).radius ∈ Icc (c / D * h) (D * c * h)
        (DerivativeScales A h c P → hit B) ∧ (Net A h (min 1 c) P → hit A → DerivativeScales B h c P)

/-- Claims of Sampling, in uniform form. -/
structure NormalizedSampling (S : Type) [MetricSpace S] [ChartedSpace ℂ S]
    (X : Type u) [MetricSpace X] [WSpace X] [Space X] : Prop where
  /-- Arbitrary choice of sampling at (h, tiny h). -/
  limit {C α : ℝ≥0} (pos : 0 < α) {f : S → X} (hf : HolderWith C α f)
    (A : ℝ) (hA : 1 ≤ A) (W : Set ℝ≥0∞) (hW : W ∈ 𝓝 (cost f)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (ι : Type) (_ : Finite ι) (P : ι → Port S),
      DerivativeScales A h (tiny h) P →
        ENNReal.ofReal (fee P (sample P f)) ∈ W

  /-- The liminf and limsup formulas explicitly (J h c the sampled cost). -/
  formula {C : ℝ≥0} {f : S → X} (hf : LipschitzWith C f)
    (A : ℝ) (hA : 1 ≤ A) (J : ℝ → ℝ → ℝ≥0∞)
    (hJ : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), DerivativeScales A h c P ∧
        J h c = ENNReal.ofReal (fee P (sample P f))) :
    Tendsto (fun c => liminf (J · c) (𝓝[>] 0)) (𝓝[>] 0) (𝓝 (cost f)) ∧
    Tendsto (fun c => limsup (J · c) (𝓝[>] 0)) (𝓝[>] 0) (𝓝 (cost f))

  /-- Liminf bound: every strict lower test wins uniformly. -/
  lower {f : S → X} (hf : Continuous f)
    {r : ℝ≥0∞} (hr : r < cost f) (A B : ℝ) (hA : 1 ≤ A) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (h c : ℝ), h < δ → |Real.log c| ≤ B / √h →
      ∀ (ι : Type) (_ : Finite ι) (P : ι → Port S), DerivativeScales A h c P →
      ∀ a : ι → X, (∀ i, dist (a i) (sample P f i) ≤ δ) →
      r < ENNReal.ofReal (fee P a)

  /-- Approximation of u in a lower comparison. -/
  mist {f : S → X} (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) (A B : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ c, |Real.log c| ≤ B / √h →
      ∀ {ι : Type} [Finite ι] {P : ι → Port S}, DerivativeScales A h c P →
      ∀ {a}, (∀ i, dist (a i) (sample P f i) ≤ ε / 12) →
      ∀ {u}, Filled P a u → ∀ x, dist (u x) (f x) < ε

structure DerivativeSampling : Prop where
  exists_ground {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (ht : Tape S) :
    ∃ A c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ c ∈ Ioc 0 c₀,
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), Ground A h c P

  lsc {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] :
    LowerSemicontinuous fun f : C(S, X) => cost (f : S → X)

  claims {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      (ht : Tape S) : NormalizedSampling S X

  upper {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (ht : Tape S) (A : ℝ) (hA : 1 ≤ A) :
    ∃ K α c₀ : ℝ, 0 < α ∧ 0 < c₀ ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ c, c ≤ c₀ →
      ∀ {ι : Type} [Finite ι] {P : ι → Port S}, DerivativeScales A h c P →
      ∀ {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {L : ℝ≥0} {f : S → X}, (∀ x y, dist x y < 1 → dist (f x) (f y) ≤ L * dist x y) →
        ENNReal.ofReal (fee P (sample P f)) ≤
          cost f + ENNReal.ofReal (K * (L * c ^ α)^2)

universe v

/-- Gauge rule, even if testing for any one family of samplings
in the derivative sense. `Ω` selects a family, with arbitrarily
small-spacing samplings (thus can be the set of configurations
from any one sampling sequence). -/
def NormalizedGauge : Prop :=
  ∀ {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]
    {f f' : S → X} {g g' : S → Y}
    (_ : Tame S)
    (Ω : (ι : Type) → [Finite ι] → (ι → Port S) → Prop)
    (_ : Notes Ω f f' g g')
    (A : ℝ),
    (∃ᶠ h in 𝓝[>] (0 : ℝ),
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), DerivativeScales A h (tiny h) P ∧ Ω ι P) →
    cost g' + cost f = cost g + cost f' ∧
    ∀ d : ℕ, cost g' / d + cost f / d = cost g / d + cost f' / d

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
