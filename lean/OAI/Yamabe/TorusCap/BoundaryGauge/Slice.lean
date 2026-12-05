module
public import OAI.Yamabe.TorusCap.BoundaryGauge.Equivariance
public import OAI.Yamabe.TorusCap.TraceDecomposition
import OAI.Yamabe.TorusCap.BoundaryGauge.Gap
import OAI.Yamabe.TorusCap.BoundaryGauge.Estimates
import OAI.Yamabe.TorusCap.BoundaryGauge.GaugeTraces
import OAI.Yamabe.TorusCap.BoundaryGauge.Functional
import OAI.Yamabe.TorusCap.Boundary.GaugeOnAction
import OAI.Yamabe.TorusCap.BoundaryFieldSliceCalculus
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Monopole.GaugeGroupAd
import OAI.Yamabe.Gauge.Slice

namespace OAI

/-!
# The boundary gauge slice

Uniqueness and infinitesimal kernel via the matrix gap, then transversality
by compact perturbation and gauge fixing by implicit function theorem.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge.Slice

open Yamabe Manifolds Monopole Gauge Boundary.Collar
open Filter Topology

/-! ## Radius -/

private def M (i : Fin 3) : TangentialFiber →L[ℝ] Mat :=
  Spinor.act ∘L TangentialFiber.connectionComponent i

private theorem M_apply (i : Fin 3) (v : TangentialFiber) :
    M i v = Spinor.act (v.connection i) := by simp [M]

private def c (t : TorusAngles) (i : Fin 3) : Mat :=
  M i (flatReference t)

private def IsSliceRadius (t : TorusAngles) (r : ℝ) : Prop :=
  0 < r ∧ ∃ δ, Matrix.Gap (c t) δ ∧ ∀ (i) (v : TangentialFiber), ‖v‖ < r → ‖M i v‖ ≤ δ/2

private theorem radius_exists (t : TorusAngles) : ∃ r, IsSliceRadius t r := by
  obtain ⟨δ, hδ, hgap⟩ := Matrix.gap (c t) (by
    intro i
    rw [c, M_apply]
    exact Spinor.real_inner_act _)
  have he : ∀ᶠ v : TangentialFiber in 𝓝 0, ∀ i, ‖M i v‖ < δ/2 := by
    apply eventually_all.mpr
    intro i
    exact (M i).continuous.norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hδ))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨r, hr, δ, hgap, fun i v hv => (h (by simpa using hv) i).le⟩

public def sliceRadius (t : TorusAngles) : ℝ :=
  (radius_exists t).choose

private theorem radius_ok (t : TorusAngles) : IsSliceRadius t (sliceRadius t) :=
  (radius_exists t).choose_spec

public theorem sliceRadius_pos (t : TorusAngles) : 0 < sliceRadius t :=
  (radius_ok t).1

@[expose] public def smallTrace (t : TorusAngles) (u : TangentialTrace) : Prop :=
  (∀ y, ‖u y - referenceTrace t y‖ < sliceRadius t) ∧ TangentialTrace.longitudinalProjection t (u - referenceTrace t) = 0

public theorem smallTrace_referenceTrace (t : TorusAngles) : smallTrace t (referenceTrace t) := by
  simp [smallTrace, sliceRadius_pos]

variable {t : TorusAngles} {u : TangentialTrace}

public theorem smallTrace.star (hu : smallTrace t u) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    smallTrace t ((1 - s) • referenceTrace t + s • u) := by
  have he : (1 - s) • referenceTrace t + s • u - referenceTrace t = s • (u - referenceTrace t) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  constructor
  · intro y
    rw [← TangentialTrace.sub_apply, he, TangentialTrace.smul_apply, TangentialTrace.sub_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (hu.1 y)
  · rw [he, map_smul, hu.2, smul_zero]

public theorem smallTrace.eventually (hu : smallTrace t u) :
    ∀ᶠ v in 𝓝 u, TangentialTrace.longitudinalProjection t (v - referenceTrace t) = 0 → smallTrace t v := by
  let f v := ‖TangentialTrace.toContinuous (v - referenceTrace t)‖
  have hf (v) : f v < sliceRadius t ↔ ∀ y, ‖v y - referenceTrace t y‖ < sliceRadius t := by
    simp only [f, ContinuousMap.norm_lt_iff_of_nonempty,
      TangentialTrace.toContinuous_apply, TangentialTrace.sub_apply]
  have hc : ContinuousAt f u := by unfold f; fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds ((hf u).mpr hu.1))] with v hv
  exact fun hl => ⟨(hf v).mp hv, hl⟩

/-! ## Matrix divergence -/

private def mat (u : TangentialTrace) (i : Fin 3) (y : Tor3) : Mat := M i (u y)

private theorem smooth (u : TangentialTrace) : Smooth 1 u := by
  rw [← TangentialTrace.eval_coeTrace]
  have h : 1+2 < gaugeOrder+1 := by norm_num [gaugeOrder, baseOrder_eq]
  simpa using! (Boundary.Trace.smooth_eval_joint (E := TangentialFiber) h).comp
    ((smooth_const (y := TangentialTrace.coeTrace u)).prodMk (smooth_id (X := Tor3)))

private theorem smooth_mat (u : TangentialTrace) (i) : Smooth 1 (mat u i) := (smooth u).clm (M i)

private theorem div_mat (t : TorusAngles) (w : TangentialTrace) (y : Tor3) :
    Matrix.div (c t) (mat w) y = Spinor.act (boundaryDiv t w y) := by
  unfold Matrix.div boundaryDiv
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Matrix.D mat c nablaTangentialFiber
  rw [sliceDerivative_clm (smooth w), M_apply, M_apply, M_apply]
  rw [TangentialFiber.a_add, Pi.add_apply, TangentialFiber.a_adjoint, ← GaugeGroup.lie_ad, map_add, act_ad]

private theorem l_iff (t : TorusAngles) (w : TangentialTrace) :
    TangentialTrace.longitudinalProjection t w = 0 ↔ ∀ y, Matrix.div (c t) (mat w) y = 0 := by
  rw [← TangentialTrace.coulomb_iff]
  exact forall_congr' fun y => by rw [div_mat, ← map_zero Spinor.act, act_injective.eq_iff]

private theorem key {u v : TangentialTrace} (hu : smallTrace t u) (hv : smallTrace t v)
    (w : TangentialTrace) {Q : Tor3 → Mat} (hQ : Smooth 1 Q)
    (h : ∀ i y, sliceDerivative i Q y = Q y * mat u i y - mat v i y * Q y - mat w i y) :
    TangentialTrace.longitudinalProjection t w = 0 ↔ ∀ i y, Matrix.D (c t) i Q y = 0 := by
  obtain ⟨δ, hgap, hδ⟩ := (radius_ok t).2
  have hb {z} (hz : smallTrace t z) i y : ‖mat (z - referenceTrace t) i y‖ ≤ δ/2 :=
    hδ i _ (by rw [TangentialTrace.sub_apply]; exact hz.1 y)
  rw [l_iff]
  refine Matrix.div_iff (c t) hgap _ _ _
    (smooth_mat _) (smooth_mat _) (smooth_mat _)
    ((l_iff _ _).mp hu.2) ((l_iff _ _).mp hv.2)
    (hb hu) (hb hv) hQ (fun i y => ?_)
  rw [Matrix.D, h]
  simp only [mat, TangentialTrace.sub_apply, referenceTrace_apply, map_sub, c, sub_mul, mul_sub]
  abel

/-! ## Uniqueness -/

private theorem gauge_formula (u : TangentialTrace) (g : BoundaryGauges) (i) (y) :
    sliceDerivative i (rep ∘ g) y =
      rep (g y) * mat u i y - mat (traceGaugeAction.act g u) i y * rep (g y) := by
  rw [mat, mat, M_apply, M_apply, traceGaugeAction_act_eq_onGauge,
    mat_connection (smooth_gauge g), sub_sub_cancel]

public theorem smallTrace.unique (hu : smallTrace t u) (g : BoundaryGauges)
    (hv : smallTrace t (traceGaugeAction.act g u)) :
    traceGaugeAction.act g (referenceTrace t) = referenceTrace t := by
  have hD := (key hu hv 0 ((smooth_rep.of_le le_top).comp (smooth_gauge g))
    (by
      intro i y
      rw [gauge_formula u g, Function.comp_apply,
        show mat 0 i y = 0 by simp [mat], sub_zero])).mp (map_zero _)
  apply TangentialTrace.ext
  intro y
  apply TangentialFiber.ext
  · intro i
    apply act_injective
    apply rep_cancel (g y)
    have h := hD i y
    rw [Matrix.D, gauge_formula (referenceTrace t) g, Function.comp_apply] at h
    simp only [mat, c, referenceTrace_apply, M_apply] at h ⊢
    rw [add_comm, sub_add_sub_cancel, sub_eq_zero] at h
    exact h.symm
  · rw [act_v, referenceTrace_apply, v_center, map_zero]

/-! ## Transversality -/

private theorem velocity_formula (u : TangentialTrace) (ξ : GaugeOrderTrace GaugeAlgebra) (i) (y) :
    sliceDerivative i (Spinor.act ∘ ξ.eval) y =
      Spinor.act (ξ.eval y) * mat u i y - mat u i y * Spinor.act (ξ.eval y) -
        mat (traceGaugeAction.velocity u ξ) i y := by
  unfold mat
  simp only [Function.comp_def, M_apply]
  rw [velocity_a, map_neg, map_add, act_ad, sliceDerivative_clm (smooth_hi ξ)]
  abel

private theorem D_velocity_reference (t : TorusAngles) (ξ : GaugeOrderTrace GaugeAlgebra) (i) (y) :
    Matrix.D (c t) i (Spinor.act ∘ ξ.eval) y =
      -mat (traceGaugeAction.velocity (referenceTrace t) ξ) i y := by
  rw [Matrix.D, velocity_formula (referenceTrace t)]
  simp only [mat, referenceTrace_apply, c, Function.comp_apply]
  abel

private theorem ker_velocity (hu : smallTrace t u) (ξ : GaugeOrderTrace GaugeAlgebra) :
    TangentialTrace.longitudinalProjection t (traceGaugeAction.velocity u ξ) = 0 ↔ traceGaugeAction.velocity (referenceTrace t) ξ = 0 := by
  have hQ : Smooth 1 (Spinor.act ∘ ξ.eval) := (smooth_hi ξ).clm Spinor.act
  rw [key hu hu _ hQ (velocity_formula u ξ)]
  simp_rw [D_velocity_reference]
  constructor
  · intro h
    apply TangentialTrace.ext
    intro y
    rw [TangentialTrace.zero_apply]
    apply TangentialFiber.ext
    · intro i
      apply act_injective
      simpa [mat, M_apply] using h i y
    · rw [velocity_v, referenceTrace_apply, v_center, map_zero]
      simp
  · intro h
    simp [h, mat]

private theorem surjective_reference (t : TorusAngles) :
    Function.Surjective (TangentialTrace.longitudinalProjection t ∘L traceGaugeAction.velocity (referenceTrace t)) := by
  intro y
  -- gradient onto longitudinal
  obtain ⟨ξ, hξ⟩ := (TangentialTrace.projection_longitudinal_eq_self_iff t (TangentialTrace.ofL t y)).mp
    (TangentialTrace.projection_coe_self t .longitudinal y)
  refine ⟨-ξ, ?_⟩
  rw [ContinuousLinearMap.comp_apply, map_neg, velocity_referenceTrace, hξ, neg_neg, TangentialTrace.l_ofL]

public theorem smallTrace.transverse (hu : smallTrace t u) :
    Function.Surjective (TangentialTrace.longitudinalProjection t ∘L traceGaugeAction.velocity u) ∧
    ∀ ξ, TangentialTrace.longitudinalProjection t (traceGaugeAction.velocity u ξ) = 0 ↔ traceGaugeAction.velocity (referenceTrace t) ξ = 0 := by
  refine ⟨surjective_perturb (surjective_reference t) ?_ ?_, ker_velocity hu⟩
  · rw [← ContinuousLinearMap.comp_sub]
    exact (traceGaugeAction.compact_velocity_sub traceGaugeAction_good _ _).clm_comp _
  · intro ξ h
    rw [ContinuousLinearMap.comp_apply, (ker_velocity hu ξ).mp h, map_zero]

public theorem smallTrace.fixGauge (hu : smallTrace t u) :
    ∃ f : TangentialTrace → BoundaryGauges, ContinuousAt f u ∧ f u = 1 ∧
      ∀ᶠ v in 𝓝 u, smallTrace t (traceGaugeAction.act (f v) v) := by
  obtain ⟨s, hs⟩ := split hu.transverse.1
  obtain ⟨f, hf, hf1, he⟩ := traceGaugeAction.exists_gauge u (TangentialTrace.longitudinalProjection t) s
    (ContinuousLinearMap.ext hs)
  refine ⟨f, hf.continuousAt, hf1, ?_⟩
  have ht : Tendsto (fun v => traceGaugeAction.act (f v) v) (𝓝 u) (𝓝 u) := by
    simpa [hf1] using! (traceGaugeAction.continuous_act.tendsto (f u, u)).comp
      (hf.continuousAt.prodMk_nhds tendsto_id)
  filter_upwards [he, ht.eventually hu.eventually] with v hv ha
  apply ha
  rw [← sub_add_sub_cancel _ u, map_add, hv, hu.2, add_zero]

end Yamabe.TorusCap.BoundaryGauge.Slice

end
end OAI

namespace OAI

/-! Small Coulomb slice at fixed axial center, for the closed/transmission comparison. -/

set_option autoImplicit false

public noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge Filter Topology

def sliceRadius (t : TorusAngles) : ℝ := BoundaryGauge.Slice.sliceRadius t

theorem sliceRadius_pos (t : TorusAngles) : 0 < sliceRadius t :=
  BoundaryGauge.Slice.sliceRadius_pos t

/-- The small Coulomb slice. -/
@[expose] def smallTrace (t : TorusAngles) (u : TangentialTrace) : Prop :=
  (∀ y, ‖u y - referenceTrace t y‖ < sliceRadius t) ∧ TangentialTrace.longitudinalProjection t (u - referenceTrace t) = 0

theorem smallTrace_referenceTrace (t : TorusAngles) : smallTrace t (referenceTrace t) :=
  BoundaryGauge.Slice.smallTrace_referenceTrace t

namespace smallTrace

variable {t : TorusAngles} {u : TangentialTrace}

theorem star (hu : smallTrace t u) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    smallTrace t ((1 - s) • referenceTrace t + s • u) :=
  BoundaryGauge.Slice.smallTrace.star hu hs

theorem eventually (hu : smallTrace t u) :
    ∀ᶠ v in 𝓝 u, TangentialTrace.longitudinalProjection t (v - referenceTrace t) = 0 → smallTrace t v :=
  BoundaryGauge.Slice.smallTrace.eventually hu

/-- The small Coulomb slice determines gauge uniquely up to the
parallel stabilizer of the reference. -/
theorem unique (hu : smallTrace t u) (g : BoundaryGauges)
    (hv : smallTrace t (traceGaugeAction.act g u)) :
    traceGaugeAction.act g (referenceTrace t) = referenceTrace t :=
  BoundaryGauge.Slice.smallTrace.unique hu g hv

/-- Transversality of the slice to gauge orbits, with precise kernel. -/
theorem transverse (hu : smallTrace t u) :
    Function.Surjective (TangentialTrace.longitudinalProjection t ∘L traceGaugeAction.velocity u) ∧
    ∀ ξ, TangentialTrace.longitudinalProjection t (traceGaugeAction.velocity u ξ) = 0 ↔ traceGaugeAction.velocity (referenceTrace t) ξ = 0 :=
  BoundaryGauge.Slice.smallTrace.transverse hu

theorem fixGauge (hu : smallTrace t u) :
    ∃ f : TangentialTrace → BoundaryGauges, ContinuousAt f u ∧ f u = 1 ∧
      ∀ᶠ v in 𝓝 u, smallTrace t (traceGaugeAction.act (f v) v) :=
  BoundaryGauge.Slice.smallTrace.fixGauge hu

end smallTrace

end Yamabe.TorusCap

end

end OAI
