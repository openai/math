module

public import OAI.Yamabe.LowerBound.CuspMetric
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.Yamabe.Manifolds.Density.MetricMeasure

/-!
The cusp metric has unit area density in radial and angular coordinates.
-/

namespace OAI

namespace Yamabe.LowerBound

open Manifolds MeasureTheory
open scoped Yamabe.NormedInstances

private lemma density_cuspMetric {x : ℝ × ℝ} (hx : 0 < x.1) :
    (cuspMetric x).density (Density.cons Density.realFrame) = 1 := by
  have col : Density.col (Density.cons Density.realFrame) 1 = (0, 1) :=
    (Density.col_cons_succ _ 0).trans (by rw [Density.col_realFrame])
  rw [Gram.density, Matrix.det_fin_two]
  simp [Gram.gramMatrix, Density.col_cons_zero, col, cuspMetric_apply, hx.ne']

/-- The density in these coordinates is Lebesgue. -/
public lemma volume_cuspMetric {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hp : s ⊆ {x | 0 < x.1}) :
    cuspMetric.volumeMeasure s = volume s := by
  have he : Density.UnitFrame volume (Density.cons Density.realFrame) := Density.UnitFrame.real.cons
  rw [Riemannian.volumeMeasure_apply_unitFrame he _ hs]
  calc _
    _ = ∫⁻ _x in s, 1 := setLIntegral_congr_fun hs fun _ h => by
      rw [density_cuspMetric (hp h), ENNReal.ofReal_one]
    _ = volume s := by simp

end Yamabe.LowerBound

end OAI
