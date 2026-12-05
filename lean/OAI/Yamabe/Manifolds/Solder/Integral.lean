module

public import OAI.Yamabe.Manifolds.Solder.Forms
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.Bundle.OrthogonalAction
public import OAI.Yamabe.Manifolds.Orientation.TopForms
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.MeasuredManifold
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.Yamabe.Manifolds.Solder.Volume
import OAI.Yamabe.Manifolds.Orientation.MetricIntegral
import OAI.Yamabe.Manifolds.Orientation.IntegralLinearity
import OAI.Yamabe.Manifolds.Solder.Frame
import OAI.Yamabe.Manifolds.Riemannian.Regularity

namespace OAI

/-! Integrating top forms in a solder field. -/

public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Solder

open Set Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances

universe u v
venues.{u,v} X E (n := 1)
variable {d : ℕ} {n : ℕ∞} {s : Set X}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [OrthogonalAction G (Rn d)]

lemma integral_topScalar (θ : Solder X (Rn d)) (hs : MeasurableSet s)
    (hm : θ.metric.SmoothMetricOn 0 s) (hi : ∀ x ∈ s, (θ x).IsInvertible)
    (ω : Form X V d) :
    ∫ x in s, θ.topScalar ω x ∂θ.metric.volumeMeasure = θ.orient.integralForm s ω := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [setIntegral_empty, Orientation.integralForm_empty]
  have hr := θ.finrank (hi x hx)
  rw [Orientation.integralForm_eq_integral_ratio _ hr hm hs]
  exact setIntegral_congr_fun hs (fun x hx => (θ.ratio_eq_topScalar ω (hi x hx)).symm)

variable {θ : Solder X (Rn d)} {P : Bundle X G}

lemma RegularOn.integral_topScalar_one (hθ : θ.RegularOn 1 n s)
    (hs : MeasurableSet s) (ω : Form X V d) :
    ∫ x in s, θ.topScalar ω x ∂θ.metric.volumeMeasure = θ.orient.integralForm s ω :=
  θ.integral_topScalar hs (fun x hx => ((hθ x hx).of_le zero_le).metric_one)
    (fun x hx => (hθ x hx).isInvertible) ω

lemma Regular.integral_topScalar_one (hθ : θ.Regular 1 n)
    (ω : Form X V d) :
    ∫ x, θ.topScalar ω x ∂θ.metric.volumeMeasure = θ.orient.integralForm univ ω := by
  have h : θ.RegularOn 1 n univ := fun x _ => hθ x
  simpa only [setIntegral_univ] using h.integral_topScalar_one MeasurableSet.univ ω

lemma RegularOn.integral_topScalar (hθ : P.SmoothSolderOn n θ s)
    (hs : MeasurableSet s) (ω : Form X V d) :
    ∫ x in s, θ.topScalar ω x ∂θ.metric.volumeMeasure = θ.orient.integralForm s ω :=
  θ.integral_topScalar hs (fun x hx => ((hθ x hx).of_le zero_le).metric)
    (fun x hx => (hθ x hx).isInvertible) ω

lemma Regular.integral_topScalar (hθ : P.SmoothSolder n θ)
    (ω : Form X V d) :
    ∫ x, θ.topScalar ω x ∂θ.metric.volumeMeasure = θ.orient.integralForm univ ω := by
  have h : P.SmoothSolderOn n θ univ := fun x _ => hθ x
  simpa only [setIntegral_univ] using h.integral_topScalar MeasurableSet.univ ω

end Yamabe.Manifolds.Solder

end

end

end OAI
