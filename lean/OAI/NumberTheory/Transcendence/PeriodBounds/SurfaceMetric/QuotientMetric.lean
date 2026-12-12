module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces

/-!
# Metric geometry of the model and its quotients

Infrastructure for analytic estimates, especially *Arithmetic estimates* §§C.10, F.

* `Keel`: descended metrics; deck isometries; distances,
  including fiber-min realization. Also model-plane geometry.
* `CompatibleLocalPrices`: the finite-type case; area moments; domination at infinity.
* `QuotientMetricLaws`: further model-plane geometry (isometries, areas, multiplicities).
* `Cross`: square torus example.

Assembly nodes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Set Filter MeasureTheory Metric
open scoped Topology UpperHalfPlane ENNReal MatrixGroups

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {k : Kind}

/-- Quotient metric characterization. -/
structure SurfaceLength (p : k.Plane → S) (g : ConformalMetric S) : Prop where
  d_le (x y) : g.d (p x) (p y) ≤ dist x y
  local_eq (x) : ∀ᶠ z : k.Plane × k.Plane in 𝓝 (x,x), g.d (p z.1) (p z.2) = dist z.1 z.2
  lift (x : k.Plane) (y : S) : ∃ w, p w = y ∧ g.d (p x) y = dist x w
  deck_lift (x y) : ∃ γ : deck p, g.d (p x) (p y) = dist x (γ.val y)
  compact (x : S) (R : ℝ) : IsCompact {y | g.d y x ≤ R}

end

class Keel : Prop where
  proper (k : Kind) : ProperSpace k.Plane
  axial (x y : ℍ) : ∃ g : SL(2, ℝ), g • x = UpperHalfPlane.I ∧
    ((g • y : ℍ) : ℂ) = (Real.exp (dist x y) : ℂ) * Complex.I
  line {k : Kind} (x y : k.Plane) : ∃ f : ℝ → k.Plane, Isometry f ∧ f 0 = x ∧ f (dist x y) = y
  plane_gown (k : Kind) : ∃ g, Fits k id g
  stretch {k : Kind} {g} : Fits k id g → ∀ (c : Tile k.Plane) {z}, z ∈ c.source →
    g.stretch c z = k.factor (c z) * ‖deriv (k.coord ∘ c) z‖
  d_eq {k : Kind} {g} : Fits k id g → ∀ x y, g.d x y = dist x y
  isom_pull {k : Kind} {f : k.Plane → k.Plane} {g} :
    Fits k id g → Hol f → Isometry f → g.Pull g f
  pull {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S} {h} : Fits k p g → Fits k id h → h.Pull g p
  deck_iso {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {k : Kind} {p : k.Plane → S} : Model k p → ∀ γ : deck p, Isometry γ.val
  gown {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {k : Kind} {p : k.Plane → S} : Model k p → ∃ g, Fits k p g
  mile {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {k : Kind} {p : k.Plane → S} {g} : Model k p → Fits k p g → SurfaceLength p g
  fits_comp {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {k : Kind} {p : k.Plane → S} {q : k.Plane → T} {g : ConformalMetric S} {h} {f : S → T} :
    Model k p → Fits k p g → Fits k q h → Hol f → f ∘ p = q → g.Pull h f

class CompatibleLocalPrices : Prop where
  finite {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S] {k : Kind} {p : k.Plane → S} {g} :
    Fleet k p → Fits k p g → IsFiniteMeasure g.area
  moment {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S] {k : Kind} {p : k.Plane → S} {g} :
    Fleet k p → Fits k p g → ∀ (x : S) (m : ℝ),
      Integrable (fun y => (1 + g.d x y) ^ m) g.area
  dominates {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {k : Kind} {p : k.Plane → S} {g} :
    Fleet k p → Fits k p g → ∀ (c : Cap S) (h : ConformalMetric c.X),
      ∃ C : ℝ, 0 < C ∧ ∀ x y, h.d (c.ι x) (c.ι y) ≤ C * g.d x y

class QuotientMetricLaws : Prop where
  coord (k : Kind) : ∃ c : Tile k.Plane, c.target = univ ∧ ∀ x, c.symm x = k.coord x
  disk {k : Kind} (x : k.Plane) {r : ℝ} : 0 < r →
    ∃ c : Tile k.Plane, closedBall 0 1 ⊆ c.source ∧ c 0 = x ∧
      c '' closedBall 0 1 = closedBall x r ∧ c '' sphere 0 1 = sphere x r
  move : ∃ a : ℝ, 0 < a ∧ ∀ {k : Kind} (x y : k.Plane),
    ∃ φ, Hol φ ∧ Function.Surjective φ ∧ Isometry φ ∧ φ x = y ∧
      ∀ z, dist z (φ z) ≤ a * Real.exp (a * dist x z) * dist x y
  volume {k : Kind} {g} : Fits k id g → ∃ a b : ℝ, ∀ x R, 0 ≤ R →
    g.area (closedBall x R) ≤ ENNReal.ofReal (Real.exp (a * R + b))
  map_le {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S} {h} :
    Model k p → Fits k p g → Fits k id h → ∀ x, ∃ a b : ℝ, ∀ R, 0 ≤ R →
      (h.area.restrict (closedBall x R)).map p ≤ ENNReal.ofReal (Real.exp (a * R + b)) • g.area
  aperture :
    let f : ℂ → ℂ := fun z => (Complex.I - z) / (Complex.I + z)
    BijOn f {z | 0 < z.im} (ball 0 1) ∧
    ∀ {z : ℂ}, 0 < z.im → AnalyticAt ℂ f z ∧
      2 * ‖deriv f z‖ / (1 - ‖f z‖^2) = z.im⁻¹

structure CrossCharts where
  S : Type
  [top : TopologicalSpace S]
  [charts : ChartedSpace ℂ S]
  [surf : IsSurface S]
  [compact : CompactSpace S]
  [connected : ConnectedSpace S]
  [meas : MeasurableSpace S]
  [borel : BorelSpace S]
  p : ℂ → S
  fleet : Fleet .flat p
  periods (γ : deck p) : ∃ a b : ℤ, ∀ z : ℂ, γ.val z = z + a + b * Complex.I
  periodic (a b : ℤ) (z : ℂ) : p (z + a + b * Complex.I) = p z

attribute [instance] CrossCharts.top CrossCharts.charts CrossCharts.surf CrossCharts.compact
  CrossCharts.connected CrossCharts.meas CrossCharts.borel

class Cross : Prop where
  torus : Nonempty CrossCharts

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
