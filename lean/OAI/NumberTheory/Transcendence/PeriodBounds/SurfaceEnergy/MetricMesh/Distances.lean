module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Calibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceMetrics

/-!
# Two distances (§C.7)

Local bi-Hölder equivalence for smooth-surface and reference-triangle distances.

Also calibration package: geometry of the scales and regularity hypotheses
used in sampling. We cap triangle lengths at one unit and compare metrics
directly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology SurfaceMetric
open scoped NNReal

variable {ι S : Type}

/-- Comparison with unit-capped right-triangle distances. -/
structure Gauge (p : ι → ℂ → S) (d : S → S → ℝ) (B : ℝ) : Prop where
  one_le : 1 ≤ B
  upper (x y) : d x y ≤ B * tread p 1 x y
  lower (x y) : tread p 1 x y ≤ B * d x y

/-- Reference distance from simplex lengths, capped at 1. -/
def capped (p : ι → ℂ → S) (a : Shapes ι) (x y : S) : ℝ :=
  sInf (insert 1 {d | Pace p a x y d})

def BiPower (d d' : S → S → ℝ) : Prop :=
  (∃ C α : ℝ≥0, 0 < α ∧ ∀ x y, d x y ≤ C * d' x y ^ (α : ℝ)) ∧
  (∃ C α : ℝ≥0, 0 < α ∧ ∀ x y, d' x y ≤ C * d x y ^ (α : ℝ))

universe u

structure Harness [MetricSpace S] [ChartedSpace ℂ S]
    (p : ι → ℂ → S) : Prop where
  tape : FieldRecovery.Tape S
  holder {X : Type u} [PseudoMetricSpace X] (f : S → X) :
    Hold f ↔ ∃ C α : ℝ≥0, 0 < α ∧ HolderWith C α f
  projected {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {X : Type u} [PseudoMetricSpace X] {q : U → S} (hq : Hol q)
      (hq' : IsLocalHomeomorph q) (f : U → X) :
    Hold f ↔ ∀ x : U, ∃ C α : ℝ≥0, 0 < α ∧ ∃ D ∈ 𝓝 x, ∀ y ∈ D, ∀ z ∈ D,
      dist (f y) (f z) ≤ C * dist (q y) (q z) ^ (α : ℝ)
  lip {X : Type u} [PseudoMetricSpace X] (f : S → X) :
    (∃ L, FaceLip L (fun i => f ∘ p i)) ↔ ∃ L, LipschitzWith L f
  holds {X : Type u} [PseudoMetricSpace X] (f : S → X)
      {L} (hf : FaceLip L (fun i => f ∘ p i)) : Hold f
  chain {X : Type u} [PseudoMetricSpace X] (f : S → X)
      {a} (hd : dist = capped p a) :
    Hold f ↔ ∃ C α : ℝ≥0, 0 < α ∧
      ∀ x y d, Pace p a x y d → dist (f x) (f y) ≤ C * d ^ (α : ℝ)

/-- Two distances and sampling calibration. -/
class DigitBand : Prop where
  two {ι S : Type} [Finite ι] [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι} (hp : M.Realizes g p)
      (ht : Tame S)
      {d B} (hd : Gauge p d B) :
    BiPower d dist
  round (n : ℕ) {K B : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ {ι S : Type}
      [Finite ι] [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι},
      M.Realizes g p → M.Bounded n → Cloth.Bounded g K →
      Gauge p dist B → FieldRecovery.Round S A h
  harness {ι S : Type} [Finite ι] [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι} (hp : M.Realizes g p)
      {B} (hd : Gauge p dist B) :
    Harness.{u} p
  lengths {ι S : Type} [Finite ι] [t : TopologicalSpace S] [T2Space S]
      {M : Mesh ι} {p : ι → ℂ → S} (hp : M.Presents p)
      {a A} (ha : Aspect a A) :
    Gauge p (capped p a) A ∧
    (∃ m : MetricSpace S,
      m.dist = capped p a ∧ m.toUniformSpace.toTopologicalSpace = t) ∧
    (∀ x y s, s ≤ 1 → (capped p a x y < s ↔ ∃ d, Pace p a x y d ∧ d < s))
  right {ι S : Type} (p : ι → ℂ → S) :
    Aspect (fun _ : ι => 1) 1 ∧ capped p (fun _ => 1) = tread p 1

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
