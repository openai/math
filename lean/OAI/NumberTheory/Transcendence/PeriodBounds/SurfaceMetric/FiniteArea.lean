module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspArea
public import Mathlib.Analysis.Complex.Periodic

/-!
# Finite area and exact cusps

Backing for *Arithmetic estimates*, e.g. §C.10. `CuspAreaBounds`:

* Hyperbolic surface, finite area ⇒ finite type.
* Moreover on any compactification as here, each puncture
  is modeled exactly by a horodisk modulo translations.
* In using `SurfaceHeight`, log growth scale is unchanged up to
  constants (near the puncture) for any positive affine
  renormalization of the cusp height.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Metric Set Topology Filter MeasureTheory Function.Periodic
open scoped UpperHalfPlane Real

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

def wave (H : ℝ) (z : ℍ) : ℂ :=
  qParam 1 z / Real.exp (-2 * π * H)

structure CuspParametrization (a : Cap S) (t : a.X) (c : Tile S) (H : ℝ) (f : ℍ → S)
    : Prop extends CuspChartData a t c where
  pos : 0 < H
  model : Model .hyp f
  image : wave H '' {z : ℍ | H < z.im} = c.source
  height : ∀ z : ℍ, z.im = H + (2 * π)⁻¹ * (-Real.log ‖wave H z‖)
  projects : ∀ z : ℍ, H < z.im → c (wave H z) = f z
  fibers : ∀ z w : ℍ, H < z.im → H < w.im →
    (f z = f w ↔ ∃ n : ℤ, z = (n : ℝ) +ᵥ w)

end

class CuspAreaBounds : Prop where
  cusp
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {p : ℍ → S} {g : ConformalMetric S} (hp : Model .hyp p) (hg : Fits .hyp p g)
    [IsFiniteMeasure g.area] :
    Fleet .hyp p ∧
      ∀ (a : Cap S) (t : a.X), t ∉ range a.ι → ∃ c H f, CuspParametrization a t c H f
  scale (H B : ℝ) (hb : 0 < B) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0,
      let x := -Real.log ‖z‖
      let y := H + B * x
      Real.log x ≤ 2 * Real.log y ∧ Real.log y ≤ 2 * Real.log x

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
