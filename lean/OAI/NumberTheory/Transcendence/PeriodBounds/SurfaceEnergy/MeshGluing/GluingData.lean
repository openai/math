module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ScaleBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Calibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceMetrics

/-!
# Gluing, *Arithmetic estimates* C.14

Before and after changing pairings. Keep each hole profile
`r` in the standard right triangle (including its disk coordinates
and a collar there). Arbitrary conformal realizations.
The geometry assumption is:

* hole size and center margin bounded below by ρ,
* **and** (width ≥ σ for all holes,
  **or** holes buffered inside faces by σ).

In particular we can use sampling with fixed hole-size convention
of §C.7, and even if reading "with its collar" as only requiring
some positive width for each, we still have the estimate as long
as the holes have that inner size and lie in the middle (buffer).
As with the geometry constants (including the vertex valence),
ρ and σ may inform the constant in the conclusion.

`GluingData` is the theorem. `HolePlacement` extra pins.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

/-- Disk profile stays away from the edges. -/
def Buffered (σ : ℝ) (r : ℂ → ℂ) : Prop :=
  ∀ z ∈ r '' closedBall 0 1, closedBall z σ ⊆ interior patch

/-- Gluing estimate C.14. Here:

* `M.Realizes` and `N.Realizes`: before re-pairing and after,
  kept every face orientation and coframe.
* Geometry constants n to bound vertex valence and number of edges
  changing twin, K for reference aspect bounds (either direction),
  uniform ellipticity on faces and distance hypothesis on changed edges.
* h is mesh scale; L is Lipschitz constant at actual scale; so Lh
  in normalized placement coordinates. Take standard placement
  or any (here the normalized placement is `R`, translations ignored).
* `r` gives the unchanged hole profile through a collar of positive
  width w.
-/
def GluingData : Prop :=
  ∀ (n : ℕ) (K : ℝ≥0) (ρ σ : ℝ), 1 ≤ K → 0 < ρ → 0 < σ →
    ∃ C > (0:ℝ), ∀
      {ι : Type} [Finite ι]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {M N : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} {q : ι → ℂ → T}
      {r : ι → ℂ → ℂ} {P : ι → Port S} {Q : ι → Port T} {w : ℝ}
      {R : Shapes ι} {L h : ℝ≥0} {f : ι → ℂ → X} {a : X},
      M.Realizes g p → N.Realizes g q → M.neg = N.neg →
      M.Bounded n → N.Bounded n → Cloth.Bounded g K →
      {e | M.twin e ≠ N.twin e}.ncard ≤ n →
      0 < w →
      (∀ i, Sits w (r i) (p i) (P i)) →
      (∀ i, Sits w (r i) (q i) (Q i)) →
      (∀ i, RadiusCriterion ρ (r i)) → (σ ≤ w ∨ ∀ i, Buffered σ (r i)) →
      Aspect R K → ShapeLip R (L*h) f → M.Fits f → N.Fits f →
      (∀ e, M.twin e ≠ N.twin e →
        ∀ t ∈ Icc (0:ℝ) 1, dist (f e.1 (edge e.2 t)) a ≤ K * (L:ℝ) * h) →
      let b := fun i => f i (r i 0)
      |fee P b - fee Q b| ≤ C * (L:ℝ)^2 * h^2

/-- Pins on conventions. Also see `FixedHoles` (can transport)
and `CenterData` (examples like §C.7). -/
class HolePlacement : Prop where
  sits
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      {w : ℝ} {p : ℂ → S} {P : Port S} :
    (∃ r, Sits w r p P) ↔ (P.add w).sound ∧ (P.add w).disk ⊆ p '' interior patch
  profile
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      {w : ℝ} {p : ℂ → S} {P : Port S} {r : ℂ → ℂ}
      (hp : Sits w r p P) (hw : 0 ≤ w) :
    P.center = p (r 0) ∧ r 0 ∈ patch ∧ P.disk = p '' (r '' closedBall 0 1)
  peel
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι}
      {p : ι → ℂ → S} {P : ι → Port S}
      (hp : M.Realizes g p)
      (hP : ∀ i, (P i).sound ∧ (P i).disk ⊆ p i '' interior patch) :
    ∃ w > 0, ∃ (r : ι → ℂ → ℂ), ∀ i, Sits w (r i) (p i) (P i)
  narrow
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      {ι : Type} [Finite ι] {p : ι → ℂ → S} {P : ι → Port S}
      {r : ι → ℂ → ℂ} {w : ι → ℝ}
      (hw : ∀ i, 0 < w i)
      (hP : ∀ i, Sits (w i) (r i) (p i) (P i)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, Sits s (r i) (p i) (P i)
  /-- Fee independent of presentation of the fixed closed surface. -/
  fixed
      {ι : Type} [Finite ι]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} {q : ι → ℂ → T}
      {r : ι → ℂ → ℂ} {P : ι → Port S} {Q : ι → Port T} {w : ℝ}
      (hp : M.Realizes g p) (hq : M.Realizes g q) (hw : 0 < w)
      (hP : ∀ i, Sits w (r i) (p i) (P i))
      (hQ : ∀ i, Sits w (r i) (q i) (Q i))
      (b : ι → X) :
    fee P b = fee Q b
  /-- Can measure size in placement coordinates too. -/
  placed {ι : Type} {R : Shapes ι} (i : ι)
      {K : ℝ≥0} (ha : Aspect R K) {d : ℝ} (r : ℂ → ℂ) :
    ({z | dist (R i z) (R i (r 0)) ≤ d} ⊆ r '' closedBall 0 1 →
      InnerRadiusBound (d / K) r) ∧
    ((∀ x ∈ r '' closedBall 0 1, {z | dist (R i z) (R i x) ≤ d} ⊆ interior patch) →
      Buffered (d / K) r)
  /-- In the hole-size convention of sampling (`Lens`, mesh scale one).
  The inner bound doesn't require that c be small. -/
  lens_inner (A c : ℝ) (hA : 1 ≤ A) (hc : 0 < c) :
    ∃ ρ > 0, ∀
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
      {ι : Type} {M : Mesh ι} {p : ι → ℂ → S} {i : ι}
      {w b : ℝ} {r : ℂ → ℂ} {P : Port S},
      M.Presents p → dist = tread p 1 →
      0 ≤ w → Sits w r (p i) P →
      FieldRecovery.Lens A 1 P.tile b → c / A * b ≤ P.radius →
      InnerRadiusBound ρ r
  lens_buffer (A δ : ℝ) (hA : 1 ≤ A) (hd : 0 < δ) :
    ∃ σ > 0, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
      {ι : Type} {M : Mesh ι} {p : ι → ℂ → S} {i : ι}
      {w b : ℝ} {r : ℂ → ℂ} {P : Port S},
      M.Presents p → dist = tread p 1 →
      0 ≤ w → Sits w r (p i) P →
      FieldRecovery.Lens A 1 P.tile b → P.radius ≤ A * c * b →
      closedBall (r 0) δ ⊆ interior patch →
      Buffered σ r

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
