module

public import OAI.Yamabe.TorusCap.TraceInterface
public import OAI.Yamabe.TorusCap.Flux.BoundaryIntegrals
import OAI.Yamabe.TorusCap.Flux.Total
import OAI.Yamabe.TorusCap.TangentialDerivative
import OAI.Yamabe.Monopole.GaugeBracket
import OAI.Yamabe.Sobolev.TorusDerivatives

namespace OAI

/-!
# Extracting the sector estimates by reweighting

Deduction of the individual flux estimates (at end of file) from the main
comparison argument in `Total`.
-/

noncomputable section

namespace Yamabe.TorusCap.Flux.SpectralBounds

open Manifolds Monopole MeasureTheory
open scoped RealInnerProductSpace Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

/-!
## Sector reweighting

The boundary Hessian splits into gauge nodes and spinor sector. Two useful
reweightings on *centered* traces:

* amplify the spinor by a fixed scalar, keeping gauge nodes as is;
* isolate a single gauge node, killing spinors.

This file develops the linear operators and the corresponding affine maps
on full traces, and proves compatibility with the spectral projectors.
-/

section Weight

open Boundary
open Yamabe.Gauge (gaugeOrder)

inductive Reweight
  | amp (ρ : ℝ)
  | isolate (i : Node)

namespace Reweight

def scalar : Reweight → ℝ
  | amp ρ => ρ
  | isolate _ => 0

def gauge : Reweight → GaugeAlgebra →L[ℝ] GaugeAlgebra
  | amp _ => .id ℝ _
  | isolate i => GaugeAlgebra.node i

variable (W : Reweight)

def fiber : TangentialFiber →L[ℝ] TangentialFiber :=
  TangentialFiber.diag W.gauge (W.scalar • .id ℝ _)

@[simp] theorem a_fiber (x : TangentialFiber) (i) :
    (W.fiber x).connection i = W.gauge (x.connection i) := by simp [fiber]

@[simp] theorem v_fiber (x : TangentialFiber) :
    (W.fiber x).spinor = W.scalar • x.spinor := by simp [fiber]

def map : TangentialTrace →L[ℝ] TangentialTrace := TangentialTrace.map W.fiber

@[simp] theorem map_apply (u : TangentialTrace) (y : Tor3) : W.map u y = W.fiber (u y) :=
  TangentialTrace.map_apply ..

def around (t : TorusAngles) (u : TangentialTrace) : TangentialTrace :=
  referenceTrace t + W.map (u - referenceTrace t)

theorem around_sub (t : TorusAngles) (u : TangentialTrace) :
    W.around t u - referenceTrace t = W.map (u - referenceTrace t) := by simp [around]

@[simp] theorem around_referenceTrace (t : TorusAngles) : W.around t (referenceTrace t) = referenceTrace t := by simp [around]

theorem around_sub_center (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    W.around t u y - flatReference t = W.fiber (u y - flatReference t) := by simp [around]

@[simp] theorem v_around (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    (W.around t u y).spinor = W.scalar • (u y).spinor := by simp [around]

@[simp] theorem a_amp (ρ : ℝ) (t : TorusAngles) (u : TangentialTrace) (y : Tor3) (i) :
    ((amp ρ).around t u y).connection i = (u y).connection i := by simp [around, gauge]

theorem fiber_sym (i) (x : TangentialFiber) : W.fiber
    (TangentialFiber.sym i x) = TangentialFiber.sym i (W.fiber x) := by
  exact TangentialFiber.diag_sym _ _ _ (by simp) x

theorem gauge_bracket (a b : GaugeAlgebra) : W.gauge
    (GaugeAlgebra.bracket a b) = GaugeAlgebra.bracket a (W.gauge b) := by
  cases W with
  | amp => rfl
  | isolate => exact (GaugeAlgebra.bracket_node _ _ _).symm

theorem fiber_ad (a : GaugeAlgebra) (x : TangentialFiber) :
    W.fiber (TangentialFiber.adjoint a x) = TangentialFiber.adjoint a (W.fiber x) := by
  refine TangentialFiber.ext ?_ ?_ <;> simp [gauge_bracket]

theorem nabla_map (t : TorusAngles) (i) (u : TangentialTrace) (y : Tor3) :
    nablaTangentialFiber t i (W.map u) y = W.fiber (nablaTangentialFiber t i u y) := by
  have h : ⇑(W.map u) = fun z => W.fiber (u z) := funext (map_apply W u)
  rw [h]
  simp only [nablaTangentialFiber, sliceDerivative_clm u.smooth, map_add, fiber_ad]

theorem boundaryHessian_map (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    boundaryHessian t (W.map u) y = W.fiber (boundaryHessian t u y) := by
  simp only [boundaryHessian, nabla_map, map_sum, fiber_sym]

theorem boundaryHessian_around (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    boundaryHessian 0 (W.around t u) y = W.fiber (boundaryHessian 0 u y) := by
  rw [around, TangentialTrace.b_add, boundaryHessian_map, TangentialTrace.b_sub, boundaryHessian_zero_referenceTrace, zero_add, sub_zero]

open Sobolev

theorem map_grad (t : TorusAngles) (ξ : Trace (gaugeOrder + 2) GaugeAlgebra) :
    W.map (TangentialTrace.grad t ξ) = TangentialTrace.grad t (Modes.map W.gauge ξ) := by
  have hs : Smooth 1 ξ.eval := ξ.smooth_eval (k := 1) (by norm_num [gaugeOrder, Yamabe.Gauge.baseOrder_eq])
  have h : (Modes.map W.gauge ξ).eval = fun y => W.gauge (ξ.eval y) :=
    Modes.eval_map (by norm_num [gaugeOrder, Yamabe.Gauge.baseOrder_eq]) _ _
  refine TangentialTrace.ext fun y => ?_
  rw [map_apply]
  refine TangentialFiber.ext ?_ ?_
  · intro i
    rw [a_fiber, TangentialTrace.grad_a, TangentialTrace.grad_a, h, sliceDerivative_clm hs, map_add,
      gauge_bracket]
  · simp [TangentialTrace.grad_v]

theorem proj_map (t : TorusAngles) (s) (u : TangentialTrace) :
    TangentialTrace.projection t s (W.map u) = W.map (TangentialTrace.projection t s u) := by
  refine TangentialTrace.projection_intertwine W.map ?_ ?_ ?_ s u
  · intro v μ hv y
    rw [boundaryHessian_map, hv, map_smul, map_apply]
  · intro v hv i y
    rw [nabla_map, hv, map_zero]
  · intro ξ
    exact ⟨_, map_grad W _ _⟩

end Reweight

end Weight

/-! Reweighting preserves the boundary predicates. -/

section Preserve

namespace Reweight

open TangentialTrace

variable (W : Reweight)

theorem coe_p_map (t : TorusAngles) (u : TangentialTrace) :
    (positiveProjection t (W.map u) : TangentialTrace) = W.map (positiveProjection t u) := by
  rw [coe_p, proj_map, coe_p]

theorem coe_n_map (t : TorusAngles) (u : TangentialTrace) :
    (negativeProjection t (W.map u) : TangentialTrace) = W.map (negativeProjection t u) := by
  rw [coe_n, proj_map, coe_n]

theorem coe_l_map (t : TorusAngles) (u : TangentialTrace) :
    (longitudinalProjection t (W.map u) : TangentialTrace) = W.map (longitudinalProjection t u) := by
  rw [coe_l, proj_map, coe_l]

theorem coe_x_map (t : TorusAngles) (u : TangentialTrace) :
    (axialProjection t (W.map u) : GaugeAlgebra) = W.gauge (axialProjection t u) := by
  rw [coe_axialProjection, proj_map, map_apply, a_fiber, coe_axialProjection]

theorem coe_w_map (t : TorusAngles) (u : TangentialTrace) :
    (spinorProjection t (W.map u) : Spinor) = W.scalar • (spinorProjection t u : Spinor) := by
  rw [coe_spinorProjection, proj_map, map_apply, v_fiber, coe_spinorProjection]

theorem re_z_map (t : TorusAngles) (u : TangentialTrace) :
    ComplexAdjoint.re (transverseProjection t (W.map u)) = W.gauge (ComplexAdjoint.re (transverseProjection t u)) := by
  simp [coe_transverseProjection, proj_map]

theorem im_z_map (t : TorusAngles) (u : TangentialTrace) :
    ComplexAdjoint.im (transverseProjection t (W.map u)) = W.gauge (ComplexAdjoint.im (transverseProjection t u)) := by
  simp [coe_transverseProjection, proj_map]

theorem z_amp (ρ : ℝ) (t : TorusAngles) (u : TangentialTrace) :
    transverseProjection t ((amp ρ).map u) = transverseProjection t u := by
  refine Subtype.ext (ComplexAdjoint.ext_re_im ?_ ?_)
  · exact re_z_map (amp ρ) _ _
  · exact im_z_map (amp ρ) _ _

theorem lowModeCubic_map (t : TorusAngles) (u : TangentialTrace) :
    lowModeCubic (transverseProjection t (W.map u)) (spinorProjection t (W.map u)) =
      W.scalar ^ 2 * lowModeCubic (transverseProjection t u) (spinorProjection t u) := by
  rw [coe_w_map]
  cases W with
  | isolate => simp [scalar]
  | amp ρ =>
    rw [z_amp, scalar, lowModeCubic, lowModeCubic, ← Complex.coe_smul]
    simp [sq, mul_assoc]

theorem supported {t : TorusAngles} {u : TangentialTrace} (hu : Supported t u) :
    Supported t (W.around t u) := by
  constructor
  · ext1; simp [-map_sub, around_sub, coe_n_map, hu.n_zero]
  · ext1; simp [-map_sub, around_sub, coe_l_map, hu.l_zero]
  · ext1; simp [-map_sub, around_sub, coe_x_map, hu.x_zero]
  · rw [around_sub, lowModeCubic_map]
    exact mul_nonneg (sq_nonneg _) hu.cubic

theorem transmission {t : TorusAngles} {h : ℝ} {u v : TangentialTrace} (H : Transmission t h u v) :
    Transmission t h (W.around t u) (W.around t v) := by
  constructor
  · ext1; simp [-map_sub, around_sub, coe_l_map, H.l_zero]
  · ext1; simp [-map_sub, around_sub, coe_l_map, H.cap_l_zero]
  · ext1; simp [-map_sub, around_sub, coe_p_map, H.p]
  · ext1; simp [-map_sub, around_sub, coe_n_map, H.n]
  · refine Subtype.ext (ComplexAdjoint.ext_re_im ?_ ?_)
    · simp [-map_sub, around_sub, re_z_map, H.z]
    · simp [-map_sub, around_sub, im_z_map, H.z]
  · ext1; simp [-map_sub, around_sub, coe_x_map, H.x]

end Reweight

end Preserve

/-!
## Individual flux inequalities from total-flux inequalities

For a target loss parameter, it suffices to apply the total-flux estimate
to finitely many fixed reweightings: amplification of the spinor gives
the spin inequality with adjusted factor, and projections give the
individual node inequalities.
-/

section Extract

namespace Reweight

section Scaling

private theorem bracket_node_both (i : Node) (x y : GaugeAlgebra) :
    GaugeAlgebra.node i (GaugeAlgebra.bracket x y) = GaugeAlgebra.bracket (GaugeAlgebra.node i x) (GaugeAlgebra.node i y) := by
  rw [GaugeAlgebra.bracket_node, GaugeAlgebra.bracket_skew (GaugeAlgebra.node i x), GaugeAlgebra.bracket_node,
    map_neg, GaugeAlgebra.node_node, ite_eq_left rfl, GaugeAlgebra.bracket_skew x y, map_neg]

private theorem charge_congr {u v : TangentialTrace} {i : Node}
    (ha : ∀ y j, GaugeAlgebra.node i ((u y).connection j) = GaugeAlgebra.node i ((v y).connection j))
    (hb : ∀ y j, GaugeAlgebra.node i ((boundaryHessian 0 u y).connection j) =
      GaugeAlgebra.node i ((boundaryHessian 0 v y).connection j)) :
    charge u i = charge v i := by
  simp_rw [charge, chargeD, bracket_node_both, ha, hb]

theorem charge_amp (ρ : ℝ) (t : TorusAngles) (u : TangentialTrace) (i : Node) :
    charge ((amp ρ).around t u) i = charge u i :=
  charge_congr (by simp) (by simp [boundaryHessian_around, gauge])

theorem dirac_amp (ρ : ℝ) (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    dirac ((amp ρ).around t u) y = ρ • dirac u y := by
  simp [dirac_eq, boundaryHessian_around, nonlin_matter, scalar, smul_add, Finset.smul_sum]

theorem spin_amp (ρ : ℝ) (t : TorusAngles) (u : TangentialTrace) :
    spin ((amp ρ).around t u) = ρ ^ 2 * spin u := by
  simp only [spin, dirac_amp, v_around, scalar, real_inner_smul_left, real_inner_smul_right,
    integral_const_mul, sq, mul_assoc]

theorem total_amp (ρ : ℝ) (t : TorusAngles) (u : TangentialTrace) :
    total ((amp ρ).around t u) = (∑ i, charge u i) / 2 + ρ ^ 2 * spin u := by
  simp [total, charge_amp, spin_amp]

theorem charge_isolate (i : Node) (t : TorusAngles) (u : TangentialTrace) (k : Node) :
    charge ((isolate i).around t u) k = if k = i then charge u k else 0 := by
  split
  · subst k
    refine charge_congr ?_ ?_
    · simp [around, gauge]
    · simp [boundaryHessian_around, gauge]
  · rename_i h
    rw [← charge_referenceTrace t k]
    refine charge_congr ?_ ?_
    · simp [around, gauge, h]
    · simp [boundaryHessian_around, gauge, h, boundaryHessian_zero_referenceTrace]

theorem total_isolate (i : Node) (t : TorusAngles) (u : TangentialTrace) :
    total ((isolate i).around t u) = charge u i / 2 := by
  simp [total, charge_isolate, spin, scalar]

end Scaling

end Reweight

open Reweight Filter Topology

/-- Uniform extraction from comparisons, required only on inputs
reweighted into a given small ball. -/
private theorem extract {η d : ℝ} (hη : 0 < η) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : TorusAngles, ∀ u v : TangentialTrace,
      (∀ y, ‖u y - flatReference t‖ ≤ δ) →
      (∀ y, ‖v y - flatReference t‖ ≤ δ) →
      (∀ W : Reweight,
        (∀ y, ‖W.around t u y - flatReference t‖ ≤ d) →
        (∀ y, ‖W.around t v y - flatReference t‖ ≤ d) →
        total (W.around t v) ≤ total (W.around t u)) →
      EnergyBoundsAt η u v := by
  let ρ := Real.sqrt ((2 * η)⁻¹)
  have hw (W : Reweight) : ∀ᶠ x in 𝓝 (0 : TangentialFiber), ‖W.fiber x‖ ≤ d :=
    W.fiber.continuous.norm.continuousAt.eventually (eventually_le_nhds (by simpa using hd))
  have hs : ∀ᶠ x in 𝓝 (0 : TangentialFiber), ‖x.spinor‖ ≤ 1 := by
    simp_rw [← TangentialFiber.vL_apply]
    exact TangentialFiber.vL.continuous.norm.continuousAt.eventually (eventually_le_nhds (by simp))
  have hi : ∀ᶠ x in 𝓝 (0 : TangentialFiber), ∀ i, ‖(isolate i).fiber x‖ ≤ d :=
    eventually_all.mpr fun i => hw _
  obtain ⟨δ, hδ, hsmall⟩ :=
    Metric.nhds_basis_closedBall.eventually_iff.mp (hs.and ((hw (amp ρ)).and hi))
  refine ⟨δ, hδ, ?_⟩
  intro t u v hu hv ht
  simp_rw [around_sub_center] at ht
  simp only [Metric.mem_closedBall, dist_zero_right] at hsmall
  constructor
  · intro i
    have h := ht (isolate i)
      (fun y => (hsmall (hu y)).2.2 i)
      (fun y => (hsmall (hv y)).2.2 i)
    rw [total_isolate, total_isolate] at h
    linarith
  · have h := ht (amp ρ)
      (fun y => (hsmall (hu y)).2.1)
      (fun y => (hsmall (hv y)).2.1)
    have hρ : ρ ^ 2 = (2 * η)⁻¹ := Real.sq_sqrt (by positivity)
    rw [total_amp, total_amp, hρ] at h
    field_simp at h
    rw [Finset.sum_sub_distrib]
    linarith
  · intro y
    simpa using (hsmall (hu y)).1
  · intro y
    simpa using (hsmall (hv y)).1

end Extract

end Yamabe.TorusCap.Flux.SpectralBounds

namespace Yamabe.TorusCap.Flux.EnergyBounds

open Monopole SpectralBounds

public theorem good_supported {η : ℝ} (hη : 0 < η) {K : Set TorusAngles} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, ∀ u : TangentialTrace,
      Supported t u → (∀ y, ‖u y - flatReference t‖ ≤ δ) → EnergyBoundsAt η u 0 := by
  obtain ⟨d, hd, ht⟩ := total_supported hK
  obtain ⟨δ, hδ, hx⟩ := extract hη hd
  refine ⟨δ, hδ, ?_⟩
  intro t htk u H hu
  have h : EnergyBoundsAt η u (referenceTrace t) := by
    refine hx t u _ hu (by simpa using hδ.le) ?_
    intro W hw _
    rw [Reweight.around_referenceTrace, total_referenceTrace]
    exact ht t htk _ (W.supported H) hw
  exact {
    charge_le := by simpa using h.charge_le
    spin_le := by simpa using h.spin_le
    small := h.small
    small_cap := by simp }

public theorem good_transmission {η : ℝ} (hη : 0 < η) {t : TorusAngles} (ht : t.res = ∅) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ u v : TangentialTrace,
      Transmission t h u v →
      (∀ y, ‖u y - flatReference t‖ ≤ δ) → (∀ y, ‖v y - flatReference t‖ ≤ δ) → EnergyBoundsAt η u v := by
  obtain ⟨d, hd, hcmp⟩ := total_transmission ht
  obtain ⟨δ, hδ, hx⟩ := extract hη hd
  refine ⟨δ, hδ, ?_⟩
  intro h hh u v H hu hv
  exact hx t u v hu hv (fun W => hcmp h hh _ _ (W.transmission H))

end Yamabe.TorusCap.Flux.EnergyBounds

end
end OAI

namespace OAI

/-! Flux estimates for exterior tests and transmission on the hexagonal torus. -/

namespace Yamabe.TorusCap.Flux
open Monopole

/-- Exterior flux control near the axial reference,
uniform on compact sets through soft dimension jumps. -/
public theorem good_supported {η : ℝ} (hη : 0 < η) {K : Set TorusAngles} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, ∀ u : TangentialTrace,
      Supported t u → (∀ y, ‖u y - flatReference t‖ ≤ δ) → EnergyBoundsAt η u 0 :=
  EnergyBounds.good_supported hη hK

/-- Flux control near a nonresonant axial reference,
uniform through the full transmission homotopy. -/
public theorem good_transmission {η : ℝ} (hη : 0 < η) {t : TorusAngles} (ht : t.res = ∅) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ u v : TangentialTrace,
      Transmission t h u v →
      (∀ y, ‖u y - flatReference t‖ ≤ δ) → (∀ y, ‖v y - flatReference t‖ ≤ δ) → EnergyBoundsAt η u v :=
  EnergyBounds.good_transmission hη ht

end Yamabe.TorusCap.Flux

end OAI
