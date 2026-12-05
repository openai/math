module

public import OAI.Yamabe.Manifolds.Orientation.VolumeForm
public import OAI.Yamabe.Manifolds.Orientation.Integral
import OAI.Yamabe.Manifolds.Density.MetricMeasure

namespace OAI

/-!
# Integration against the metric volume measure
-/

public section

set_option maxSynthPendingDepth 8

open Function Filter Set Topology
open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

open MeasureTheory

namespace Orientation

universe u v

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem density_volForm
    {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (o : Orientation X) (g : Riemannian X) (hx : Module.finrank ℝ E = n) :
    o.density (g.volumeForm o n) = g.density n := by
  funext x e
  exact Gram.sgn_mul_volForm_col (g x) (o x) hx e

private theorem ratio_eqOn
    {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set X} {g : Riemannian X}
    (o : Orientation X) (hx : Module.finrank ℝ E = n) (hg : g.SmoothMetricOn 0 s) (ω : Form X V n) :
    EqOn ((o.density ω).ratio (g.density n)) (g.ratio o ω) s := by
  intro x hxs
  have h : IsGram (g x) := (mem_nhdsWithin_insert.mp (hg x hxs).2).1
  have he := Density.someFrame_bijective hx
  change ((g x).density (Density.someFrame E n))⁻¹ • ((o x).sgn _ • ω x _) = _
  rw [← Gram.density_smul_ratio _ hx h, inv_smul_smul₀ (h.density_pos he.1).ne']; rfl

venues.{u,v} X E (n := 1)

variable {s : Set X} {g : Riemannian X}

theorem integrableForm_iff (o : Orientation X) (hx : Module.finrank ℝ E = n)
    (hg : g.SmoothMetricOn 0 s) (hm : MeasurableSet s) (ω : Form X V n) :
    o.IntegrableForm s ω ↔ IntegrableOn (g.ratio o ω) s g.volumeMeasure := by
  unfold IntegrableForm
  rw [(hg.density_goodPosOn n).integrable_iff hx hm, Riemannian.volume_density hx]
  exact integrableOn_congr_fun (ratio_eqOn o hx hg ω) hm

theorem integralForm_eq_integral_ratio (o : Orientation X) (hx : Module.finrank ℝ E = n)
    (hg : g.SmoothMetricOn 0 s) (hm : MeasurableSet s) (ω : Form X V n) :
    o.integralForm s ω = ∫ x in s, g.ratio o ω x ∂(g.volumeMeasure) := by
  unfold integralForm
  rw [(hg.density_goodPosOn n).integral_eq hx hm, Riemannian.volume_density hx]
  exact setIntegral_congr_fun hm (ratio_eqOn o hx hg ω)

theorem integralForm_smul_volForm (o : Orientation X) (hx : Module.finrank ℝ E = n)
    (hg : g.SmoothMetricOn 0 s) (hm : MeasurableSet s) (f : X → ℝ) :
    o.integralForm s (fun x => f x • g.volumeForm o n x) = ∫ x in s, f x ∂(g.volumeMeasure) := by
  rw [integralForm_eq_integral_ratio o hx hg hm]
  apply setIntegral_congr_fun hm
  intro x hxs
  have h : IsGram (g x) := (mem_nhdsWithin_insert.mp (hg x hxs).2).1
  change Gram.ratio (g x) (o x) (f x • Gram.volForm (g x) (o x) n) = _
  rw [Gram.ratio_smul _ hx h, Gram.ratio_volForm _ hx h, smul_eq_mul, mul_one]

theorem integralForm_volForm (o : Orientation X) (hx : Module.finrank ℝ E = n)
    (hg : g.SmoothMetricOn 0 s) (hm : MeasurableSet s) :
    o.integralForm s (g.volumeForm o n) = g.volumeMeasure.real s := by
  simpa only [one_smul, setIntegral_one_eq_measureReal] using
    integralForm_smul_volForm o hx hg hm (fun _ => 1)

end Orientation

end Yamabe.Manifolds

end
end OAI

namespace OAI

/-!
# Integrating forms with the metric measure
-/

public section

set_option maxSynthPendingDepth 8

open Function Filter Set Topology
open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

open MeasureTheory

namespace Orientation

universe u v

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

venues.{u,v} X E (n := 1)

variable {s : Set X} {g : Riemannian X}

end Orientation

end Yamabe.Manifolds

end

end OAI
