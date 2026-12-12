module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts

/-!
# Additional backing

* Conformality in terms of lengths.
* Scalar Dirichlet energy minimum even for a Sobolev convention.
  We include continuous competitors on the surface with boundary with
  weak derivatives in the interior; and Sobolev competitors with the
  prescribed boundary values understood via averaged trace.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology

open MetricMesh SurfaceMetric Metric
open scoped ContDiff

/-- `Mesh.Realizes`, metric version. -/
def WeakFields : Prop :=
  ∀ {ι S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (M : Mesh ι) (g : Cloth ι) (p : ι → ℂ → S),
    M.Realizes g p ↔ M.Presents p ∧ M.Closed ∧ Cloth.Smooth g ∧
      ∀ i (c : Tile S), ∀ z ∈ interior patch, p i z ∈ c.target →
        ContDiffAt ℝ ∞ (c.symm ∘ p i) z ∧
        0 < M.sign i * (fderiv ℝ (c.symm ∘ p i) z).det ∧
        ∃ a > 0, ∀ w, ‖fderiv ℝ (c.symm ∘ p i) z w‖ = a * ‖g i z w‖

namespace Fleck

abbrev Dual := ℂ →L[ℝ] ℝ

/-- Weak differential (no L² requirement). For open U. -/
structure Weak (U : Set ℂ) (f : ℂ → ℝ) (p : ℂ → Dual) : Prop where
  func : LocallyIntegrableOn f U
  covector : LocallyIntegrableOn p U
  integral (φ : ℂ → ℝ) (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
      (hs : tsupport φ ⊆ U) (a : ℂ) :
    (∫ z in U, p z a * φ z) = - ∫ z in U, f z * fderiv ℝ φ z a

abbrev Fields (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] :=
  Tile S → ℂ → Dual

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

def part (Ω : Set S) (c : Tile S) := c.source ∩ c ⁻¹' Ω

/-- In the interior, in surface charts. -/
def WeakOn (Ω : Set S) (u : S → ℝ) (p : Fields S) : Prop :=
  ∀ c : Tile S, Weak (part Ω c) (u ∘ c) (p c)

def classic (u : S → ℝ) : Fields S := fun c => fderiv ℝ (u ∘ c)

/-- Scalar Dirichlet energy measure over Ω. -/
def Tracks [MeasurableSpace S] (Ω : Set S) (p : Fields S) (μ : Measure S) : Prop :=
  ∀ (c : Tile S) (K : Set ℂ), MeasurableSet K → K ⊆ c.source →
    μ (c '' K) = ∫⁻ z in K ∩ part Ω c, ENNReal.ofReal (‖p c z‖ ^ 2 / 2)

def ringSet (r t : ℝ) : Set ℂ := closedBall 0 (r+t) \ closedBall 0 r

/-- Boundary value in averaged trace. -/
def traces (P : ι → SurfaceEnergy.Port S) (a : ι → ℝ) (u : S → ℝ) : Prop :=
  ∀ i,
    (∀ᶠ t in 𝓝[>] (0 : ℝ), IntegrableOn (u ∘ (P i).tile) (ringSet (P i).radius t)) ∧
    Tendsto (fun t => (∫ z in ringSet (P i).radius t, |u ((P i).tile z) - a i|) / t)
      (𝓝[>] 0) (𝓝 0)

/-- Classical boundary values. -/
def limits (P : ι → SurfaceEnergy.Port S) (a : ι → ℝ) (u : S → ℝ) : Prop :=
  ∀ i, ∀ z ∈ sphere 0 (P i).radius,
    Tendsto u (𝓝[ocean P] ((P i).tile z)) (𝓝 (a i))

/-- Backing for "minimum of the ordinary Dirichlet integral". -/
structure Witness [MeasurableSpace S] (P : ι → SurfaceEnergy.Port S) : Prop where
  interior : IsOpen (ocean P)
  collar (i) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ringSet (P i).radius t ⊆ part (ocean P) (P i).tile
  tests {U : Set ℂ} (hs : IsOpen U) {f : ℂ → ℝ} {p : ℂ → Dual} (h : Weak U f p) :
    AEStronglyMeasurable p (volume.restrict U) ∧
    ∀ (φ : ℂ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ a : ℂ,
      IntegrableOn (fun z => p z a * φ z) U ∧
      IntegrableOn (fun z => f z * fderiv ℝ φ z a) U
  lipschitz {u : S → ℝ}
      (hu : ∀ c : Tile S, LocallyLipschitzOn (part (ocean P) c) (u ∘ c)) :
    WeakOn (ocean P) u (classic u) ∧ ContinuousOn u (ocean P) ∧
      ∀ c : Tile S, ∀ᵐ z ∂volume.restrict (part (ocean P) c), DifferentiableAt ℝ (u ∘ c) z
  trace_of_limits {a : ι → ℝ} {u : S → ℝ}
      (hu : ContinuousOn u (ocean P)) (h : limits P a u) : traces P a u
  exists_measure {u : S → ℝ} {p : Fields S} (h : WeakOn (ocean P) u p) :
    ∃ μ, Tracks (ocean P) p μ ∧ μ (ocean P)ᶜ = 0
  unique {u v : S → ℝ} {p q : Fields S} {μ ν : Measure S}
      (hu : WeakOn (ocean P) u p) (hv : WeakOn (ocean P) v q)
      (hp : Tracks (ocean P) p μ) (hq : Tracks (ocean P) q ν)
      (h : EqOn u v (ocean P)) :
    (∀ c, p c =ᵐ[volume.restrict (part (ocean P) c)] q c) ∧ μ = ν
  solution {a : ι → ℝ} {u : S → ℝ} (h : Solution P a u) :
    Continuous u ∧
    (∀ c, LocallyLipschitzOn (part (ocean P) c) (u ∘ c)) ∧
    limits P a u ∧
    0 ≤ total u ∧
    (∃ μ, Tracks (ocean P) (classic u) μ ∧ μ univ = ENNReal.ofReal (total u)) ∧
    ∀ (v : S → ℝ) (p : Fields S) (ν : Measure S),
      WeakOn (ocean P) v p → traces P a v → Tracks (ocean P) p ν →
        ENNReal.ofReal (total u) ≤ ν univ

def Mark : Prop :=
  ∀ {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [Finite ι] {P : ι → SurfaceEnergy.Port S}, Legal P → Witness P

end Fleck

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
