module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ReferenceScales
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Distances

/-!
# Mixed sampling

Hedge for "same J" between smooth and triangle geometries (§C.7):
even the iterated formula can be used across geometries.
Centers and normalized coordinates taken with respect to
one and the same reference metric; field can be Lipschitz
in *another*. (No assertion like measuring the radius
scale in a different geometry than spacing.)
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

/-- Distance eligible for measuring Lipschitz: compatible metric,
Tape, with a packing strengthening. -/
def Second {S : Type} [t : TopologicalSpace S] [ChartedSpace ℂ S]
    (d : S → S → ℝ) : Prop :=
  ∃ (m : MetricSpace S) (e : t = m.toUniformSpace.toTopologicalSpace), d = m.dist ∧
    @Tape S (m.replaceTopology e) _ ∧
    ∃ C : ℝ, ∀ {ι : Type} [Finite ι] (x : ι → S) (r : ι → ℝ),
      (∀ i, r i ∈ Icc 0 1) →
      Pairwise (fun i j => r i ≤ d (x i) (x j)) →
      ∑' i, (r i)^2 ≤ C

open MetricMesh in
structure Cup : Prop where
  tame
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S] (ht : Tame S) :
    Second (dist : S → S → ℝ)

  triangle
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S] {ι : Type} [Finite ι]
      {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι}
      (hp : M.Realizes g p) {B} (hd : MetricMesh.Gauge p dist B) :
    Second (dist : S → S → ℝ)

  formula {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (ht : Tape S) {d : S → S → ℝ} (hd : Second d)
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {L : ℝ≥0} {f : S → X}
      (hf : ∀ x y, d x y < 1 → dist (f x) (f y) ≤ L * d x y)
      (k : ℕ) (hk : 0 < k)
      (A : ℝ) (hA : 1 ≤ A) (J : ℝ → ℝ → ℝ≥0∞)
      (hJ : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), DerivativeScales A h c P ∧
          J h c = ENNReal.ofReal (fee P (sample P f)) / k) :
      Tendsto (fun c => liminf (J · c) (𝓝[>] 0)) (𝓝[>] 0) (𝓝 (cost f / k)) ∧
      Tendsto (fun c => limsup (J · c) (𝓝[>] 0)) (𝓝[>] 0) (𝓝 (cost f / k))

  upper {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (ht : Tape S) {d : S → S → ℝ} (hd : Second d)
      (A : ℝ) (hA : 1 ≤ A) :
    ∃ K α c₀ : ℝ, 0 < α ∧ 0 < c₀ ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ c, c ≤ c₀ →
      ∀ {ι : Type} [Finite ι] {P : ι → Port S}, DerivativeScales A h c P →
      ∀ {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {L : ℝ≥0} {f : S → X}, (∀ x y, d x y < 1 → dist (f x) (f y) ≤ L * d x y) →
        ENNReal.ofReal (fee P (sample P f)) ≤
          cost f + ENNReal.ofReal (K * (L * c ^ α)^2)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
