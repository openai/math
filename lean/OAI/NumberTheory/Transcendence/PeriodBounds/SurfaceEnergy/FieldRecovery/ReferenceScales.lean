module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.GaugeTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.DerivativeScales

/-!
# Reading the Sampling lemma

*Arithmetic estimates* §C.7; see `DerivativeSampling`, `Course`, `Presentation` for main statements.
Here we add the fixed-hole assertions of §§C.7 & C.9 and some
comparisons for the sampling conventions, e.g. even if allowing
extended distances (disconnected surfaces).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

/-- Agreement up to truncation at distance 1. -/
def Close {S : Type} [MetricSpace S] (d : S → S → ℝ≥0∞) : Prop :=
  ∀ x y, min 1 (edist x y) = min 1 (d x y)

/-- Length distance for any length relation. -/
def unspool {S : Type} (p : S → S → ℝ → Prop) (x y : S) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : p x y r), ENNReal.ofReal r

/-- Backing for conventions. -/
structure Traces : Prop where
  /-- From chain comparisons to length distances. -/
  lengths {S : Type} [MetricSpace S]
      (p : S → S → ℝ → Prop)
      (hp : ∀ x y r, r ≤ 1 → (dist x y < r ↔ ∃ t, p x y t ∧ t < r)) :
    Close (unspool p) ∧
      ∀ x y, ((∀ t, p x y t → 0 ≤ t) ∧
        (dist x y < 1 → unspool p x y = edist x y))

  /-- Smooth metric case. -/
  tame {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S] (ht : Tame S) :
    Tape S ∧ ∀ {X : Type u} [MetricSpace X] (f : S → X),
      (Hold f ↔ ∃ C α, 0 < α ∧ HolderWith C α f) ∧
      (Lip f ↔ ∃ C, LipschitzWith C f)

  holders {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] (f : S → X) :
    (Lip f → Hold f) ∧
    (Hold f → Continuous f ∧
      ∀ {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
        {p : T → S}, Hol p → Hold (f ∘ p))

  /-- Change between truncated distance and extended readings in all the
  scale-h hypotheses; separation and covering radius comparable on both sides. -/
  transfer {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (d : S → S → ℝ≥0∞) (hd : Close d)
      (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h/A ∈ Icc (0:ℝ) (A*h) ∧
      (∀ r ∈ Icc (0:ℝ) (A*h), ∀ x y,
        (d x y ≤ ENNReal.ofReal r ↔ dist x y ≤ r) ∧
        (ENNReal.ofReal r ≤ d x y ↔ r ≤ dist x y)) ∧
      ∀ (c : ℝ) (ι : Type) (P : ι → Port S), Net A h c P → Nonempty S →
        (∃ i j : ι, i ≠ j ∧ d (P i).center (P j).center ≤ ENNReal.ofReal (4*A*h)) ∧
        (∃ x, ∀ i : ι, ENNReal.ofReal (h/A/2) ≤ d x (P i).center)

  tiny : Tendsto tiny (𝓝[>] 0) (𝓝[>] 0)

  uncapped {S : Type} [MetricSpace S] [CompactSpace S]
      (d : S → S → ℝ≥0∞) (hd : Close d)
      {X : Type u} [MetricSpace X] (f : S → X) :
    ((∃ C α : ℝ≥0, 0 < α ∧ HolderWith C α f) ↔
      ∃ C α : ℝ≥0, 0 < α ∧ ∀ x y, edist (f x) (f y) ≤ C * d x y ^ (α:ℝ)) ∧
    ((∃ C, LipschitzWith C f) ↔
      ∃ C : ℝ≥0, ∀ x y, edist (f x) (f y) ≤ C * d x y)

/-- Quadratic scaling of closed cost. -/
def RelativeScaleLimit : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      (s : ℝ) [Fact (0 < s)],
    Nonempty (Zoom s X) ∧ CompleteSpace (Zoom s X) ∧ DiskSpace (Zoom s X) ∧
    PureSpace (Zoom s X) ∧
    ∀ f : S → X, Hold f →
      let g := (Zoom.mk : X → Zoom s X) ∘ f
      Hold g ∧ cost g = ENNReal.ofReal (s ^ 2) * cost f

/-- Fixed holes. -/
def Records : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {ι : Type} [Finite ι] {P : ι → Port S} (_ : Legal P)
      (a : ι → X),

    -- If f constant with the prescribed values on the disks, a lower bound on its cost.
    (∀ f, Hold f → (∀ i, EqOn f (fun _ => a i) (P i).disk) →
      ENNReal.ofReal (fee P a) ≤ cost f) ∧

    -- Filled solution realizes equality.
    (∀ u, Filled P a u → Lip u ∧ cost u = ENNReal.ofReal (fee P a)) ∧

    -- Replacing holes by holes inside with inherited data.
    (∀ {κ : Type} [Finite κ] {Q : κ → Port S}, Legal Q →
      ∀ k : κ → ι, (∀ j, (Q j).disk ⊆ (P (k j)).disk) →
        fee Q (a ∘ k) ≤ fee P a)

universe v

/-- Gauge difference rule (generalizing `Gauge` to possibly different targets).
Only test along any one sampling sequence (allowing even the derivative
convention), locally eventually: in particular along a strict book,
with equivariant sampling as in `ModelSequence`. -/
def CrossGauge : Prop :=
  ∀ {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]
    (_ : Tame S) (A : ℝ)
    (h : ℕ → ℝ) (_ : Tendsto h atTop (𝓝[>] 0))
    (ι : ℕ → Type) (_ : ∀ n, Finite (ι n)) (P : ∀ n, ι n → Port S)
    (_ : ∀ n, DerivativeScales A (h n) (tiny (h n)) (P n))
    {f f' : S → X} {g g' : S → Y}
    (_ : Hold f) (_ : Hold f') (_ : Hold g) (_ : Hold g')
    (K : Set S) (_ : IsCompact K) (_ : EqOn f f' Kᶜ) (_ : EqOn g g' Kᶜ),
    (∀ x ∈ K, ∃ (V : Set S) (G : S → X → Y)
      (c : Tile S) (D α : ℝ≥0), IsOpen V ∧ x ∈ V ∧ V ⊆ c.target ∧ 0 < α ∧
      (∀ z ∈ V, Isometry (G z) ∧ WMap (G z) ∧ G z (f z) = g z ∧ G z (f' z) = g' z) ∧
      (∀ a ∈ f '' V ∪ f' '' V,
        HolderOnWith D α (fun z => G (c z) a) (c.source ∩ c ⁻¹' V)) ∧
      (∀ᶠ n in atTop, ∀ t : I,
        let u := fill (P n) (sample (P n) (fun z => chord (f z) (f' z) t))
        WeakHarmonic (fun z => G z (u z)) (V ∩ ocean (P n)))) →
    cost g' + cost f = cost g + cost f' ∧
    ∀ d : ℕ, cost g' / d + cost f / d = cost g / d + cost f' / d

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
