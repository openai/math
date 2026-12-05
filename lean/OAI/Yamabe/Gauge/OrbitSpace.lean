module

public import OAI.Yamabe.Gauge.ActionDifferential
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

namespace OAI

/-!
# Metrizability of the gauge orbit quotient

We embed it using distance-to-orbit functions with uniform convergence on bounded sets.
-/

noncomputable section

open Yamabe.Manifolds Set Filter Topology
open Metric BoundedContinuousFunction

namespace Yamabe.Gauge.AffineAction

variable {G E : Type*} [Group G] [TopologicalSpace G] [Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (a : AffineAction G E)

public theorem isQuotientMap_q : IsQuotientMap a.orbitProjection :=
  isQuotientMap_quotient_mk'

theorem t1Space_aux {a : AffineAction G E} (hp : a.SequentiallyProper)
    (hc : ∀ x, Continuous (fun g => a.act g x)) :
    T1Space a.OrbitSpace := by
  constructor
  rintro qx
  obtain ⟨x, rfl⟩ := a.surjective_q qx
  constructor
  change IsOpen ((a.orbitProjection ⁻¹' {a.orbitProjection x})ᶜ)
  rw [isOpen_compl_iff]
  apply IsSeqClosed.isClosed
  intro y z h hy
  change ∀ n, a.orbitProjection (y n) = a.orbitProjection x at h
  choose g hg using fun n => a.q_eq_q.mp (h n).symm
  have hy' : Tendsto (fun n => a.act (g n) x) atTop (𝓝 z) := by simpa only [hg]
  obtain ⟨φ,h,hφ,hg⟩ := hp tendsto_const_nhds hy'
  change a.orbitProjection z = a.orbitProjection x
  refine (a.q_eq_q.mpr ⟨h, tendsto_nhds_unique ?_ (hy'.comp hφ.tendsto_atTop)⟩).symm
  exact ((hc x).tendsto h).comp hg

/-- Distance profiles of an orbit, restricted to bounded balls for uniform convergence. -/
private def profile (qx : a.OrbitSpace) (n : ℕ) : {x : E // ‖x‖ ≤ n} →ᵇ ℝ where
  toFun z := infDist z.val (a.orbitProjection ⁻¹' {qx})
  continuous_toFun := (continuous_infDist_pt _).comp continuous_subtype_val
  map_bounded' := by
    refine ⟨n + (n : ℝ), fun x y => ?_⟩
    apply ((lipschitz_infDist_pt _).dist_le_mul x.val y.val).trans
    rw [NNReal.coe_one, one_mul]
    exact (dist_le_norm_add_norm ..).trans (add_le_add x.property y.property)

private theorem profile_lip {a : AffineAction G E} (h : a.BoundedSlope) (n : ℕ) (R : ℝ) :
    ∃ C : NNReal, LipschitzOnWith C (fun x => a.profile (a.orbitProjection x) n) {x | ‖x‖ ≤ R} := by
  obtain ⟨C,hC⟩ := h (R + n + n)
  let D := C.toNNReal
  have h₁ (x y : E) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (z : {x : E // ‖x‖ ≤ n}) :
      a.profile (a.orbitProjection x) n z - a.profile (a.orbitProjection y) n z ≤ (D : ℝ) * dist x y := by
    change infDist z.val _ - infDist z.val _ ≤ _
    rw [sub_le_comm]
    refine (le_infDist (s:=a.orbitProjection ⁻¹' {a.orbitProjection y}) ⟨y,rfl⟩).mpr ?_
    intro w hw
    obtain ⟨g,rfl⟩ := a.q_eq_q.mp (show a.orbitProjection w = a.orbitProjection y from hw).symm
    have hz := z.property
    by_cases hy' : ‖a.act g y‖ ≤ R + n + n
    · have hD := (hC g y (by linarith [norm_nonneg z.val]) hy').trans (Real.le_coe_toNNReal C)
      rw [sub_le_iff_le_add]
      calc
        _ ≤ dist z.val (a.act g x) := infDist_le_dist_of_mem (s:=a.orbitProjection ⁻¹' {a.orbitProjection x}) (a.q_act g x)
        _ ≤ dist z.val (a.act g y) + dist (a.act g y) (a.act g x) := dist_triangle ..
        _ ≤ _ := by
          apply add_le_add le_rfl
          rw [act, act, dist_add_right, dist_comm, dist_eq_norm, ← map_sub, dist_eq_norm]
          exact ContinuousLinearMap.le_of_opNorm_le_of_le _ hD le_rfl
    · apply le_trans (sub_le_self _ (mul_nonneg D.coe_nonneg dist_nonneg))
      refine le_trans (infDist_le_dist_of_mem (s:=a.orbitProjection ⁻¹' {a.orbitProjection x}) (y:=x) rfl) ?_
      apply (dist_le_norm_add_norm ..).trans
      have t := dist_triangle (0 : E) z.val (a.act g y)
      rw [dist_zero_left, dist_zero_left] at t
      linarith
  refine ⟨D, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  refine (dist_le (mul_nonneg D.coe_nonneg dist_nonneg)).mpr fun z => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h₁ x y hx hy z, dist_comm y x ▸ (h₁ y x hy hx z)⟩

private theorem inducing_profile {a : AffineAction G E} (h : a.BoundedSlope) :
    IsInducing a.profile := by
  have hc : Continuous a.profile := by
    apply a.isQuotientMap_q.continuous_iff.mpr
    refine continuous_pi fun n => ?_
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨R,hR⟩ := exists_gt ‖x‖
    exact (profile_lip h n R).choose_spec.continuousOn.continuousAt
      ((continuous_norm.tendsto x) (Iic_mem_nhds hR))
  apply isInducing_iff_nhds.mpr
  intro qx
  obtain ⟨x,rfl⟩ := a.surjective_q qx
  refine le_antisymm (map_le_iff_le_comap.mp (hc.tendsto _)) ?_
  intro s hs
  obtain ⟨ε,hε,b⟩ := Metric.mem_nhds_iff.mp ((a.continuous_q.tendsto x) hs)
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  refine ⟨{f | f n ⟨x,hn.le⟩ < ε}, ?_, ?_⟩
  · apply (isOpen_lt _ continuous_const).mem_nhds
    · change infDist x (a.orbitProjection ⁻¹' {a.orbitProjection x}) < ε
      rwa [infDist_zero_of_mem (by rfl)]
    · exact (continuous_apply n).eval continuous_const
  · rintro y (hy : infDist x (a.orbitProjection ⁻¹' {y}) < ε)
    obtain ⟨z,hz,d⟩ := (infDist_lt_iff (a.surjective_q y)).mp hy
    have hmem : a.orbitProjection z ∈ s := b (mem_ball'.mpr d)
    rwa [show a.orbitProjection z = y from hz] at hmem

public theorem metrizableSpace_q {a : AffineAction G E} (hp : a.SequentiallyProper)
    (hs : a.BoundedSlope) :
    TopologicalSpace.MetrizableSpace a.OrbitSpace := by
  let := t1Space_aux hp (fun x => a.continuous_act.comp (continuous_id.prodMk continuous_const))
  exact (inducing_profile hs).isEmbedding.metrizableSpace

public theorem Regular.metrizableSpace {a : AffineAction G E} [LieGroup G] (ha : a.Regular) :
    TopologicalSpace.MetrizableSpace a.OrbitSpace :=
  metrizableSpace_q ha.proper ha.bounded_slope

end Yamabe.Gauge.AffineAction

end

end OAI
