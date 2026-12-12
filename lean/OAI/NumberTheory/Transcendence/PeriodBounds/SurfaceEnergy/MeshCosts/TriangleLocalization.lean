module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PlanarExtension
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Localization within a triangle

Two densities (operations on all triangle maps), satisfying minimal
local conditions on the triangle, agree a.e. if they agree as to totals.
Test inside a ball, by clamping the field to where we wish to compare.

For clamping we use the `Schanuel.CAT` projection lemma.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Filter Metric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open scoped Topology

local instance : Space ℂ where
  segment a b t := by
    refine ⟨(1 - (t : ℝ)) • a + (t : ℝ) • b, fun z => le_of_eq ?_⟩
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring

universe u

namespace Drop

variable {X : Type u} [PseudoMetricSpace X] [Dry.{u}]

lemma zero {x : ℂ} {r : ℝ} (hr : 0 < r) (f : ℂ → X) {z}
    (hz : z ∉ closedBall x r) :
    mapJac (f ∘ project (closedBall x r)) z = 0 := by
  let P := project (closedBall x r)
  have proj := (Geoconvex.closedBall x r).projects
    isClosed_closedBall.isComplete ⟨x, mem_closedBall_self hr.le⟩
  have ne : P z ≠ z := fun e => hz (e ▸ (proj z).mem)
  apply Dry.zero _ _ (P z - z) (sub_ne_zero.mpr ne)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by simp)] with t ht
  let w := z + t • (P z - z)
  refine congrArg f ((proj z).unique (proj w).mem ?_)
  calc
    dist z (P w) ≤ dist z w + dist w (P w) := dist_triangle ..
    _ ≤ dist z w + dist w (P z) := by gcongr; exact (proj w).dist_le (proj z).mem
    _ = dist z (P z) := by
      rw [dist_comm z w, dist_comm w (P z), dist_comm z (P z), dist_eq_norm, dist_eq_norm, dist_eq_norm]
      unfold w
      rw [add_sub_cancel_left, norm_smul,
        show P z - (z + t • (P z - z)) = (1 - t) • (P z - z) by rw [sub_smul, one_smul]; abel,
        norm_smul, Real.norm_of_nonneg ht.1.le,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
      ring

omit [Dry.{u}] in
lemma thick_project {x : ℂ} {r : ℝ} (hr : 0 < r) (hx : closedBall x r ⊆ interior patch)
    {f : ℂ → X} (hf : Thick f) :
    Thick (f ∘ project (closedBall x r)) := by
  have hg := Geoconvex.closedBall x r
  have hc := (isClosed_closedBall (x := x) (ε := r)).isComplete
  have hn : (closedBall x r).Nonempty := ⟨x, mem_closedBall_self hr.le⟩
  exact hf.comp ⟨_, (hg.lipschitz_project hc hn).lipschitzOnWith⟩
    fun _ _ => interior_subset (hx (hg.projects hc hn _).mem)

lemma localize {B : Form X} (h : Drop B)
    {x : ℂ} {r : ℝ} (hr : 0 < r) (hx : closedBall x r ⊆ interior patch)
    {f : ℂ → X} (hf : Thick f) :
    (∫ z in closedBall x r, B.beta f z ∂(volume.restrict patch)) =
      B.total (f ∘ project (closedBall x r)) patch := by
  have hg := thick_project hr hx hf
  let s := closedBall x r
  have hsg : EqOn f (f ∘ project s) (interior s) := fun z hz => by
    rw [Function.comp_apply, project_self (interior_subset hz)]
  have ae : interior s =ᵐ[volume] s :=
    interior_ae_eq_of_null_frontier ((convex_closedBall _ _).addHaar_frontier _)
  have eq := h.germ hf hg isOpen_interior (interior_subset.trans hx) hsg
  rw [Measure.restrict_congr_set ae] at eq
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  have hs : MeasurableSet s := measurableSet_closedBall
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' hs).mp eq), h.le hg] with z hz le
  by_cases he : z ∈ s
  · exact (indicator_of_mem he _).trans (hz he)
  · rw [indicator_of_notMem he]
    exact (abs_nonpos_iff.mp (le.trans_eq (zero hr f he))).symm

end Drop

public theorem Drops.of_prerequisites [Dry.{u}] : Drops.{u} where
  unique h h' ht _ hf := by
    let v := Besicovitch.vitaliFamily (volume.restrict patch)
    have he : ∀ᵐ x ∂volume.restrict patch, x ∈ interior patch := by
      rw [← Measure.restrict_congr_set interior_ae_patch]
      exact ae_restrict_mem isOpen_interior.measurableSet
    filter_upwards [he,
      v.ae_tendsto_average (h.integrable hf).locallyIntegrable,
      v.ae_tendsto_average (h'.integrable hf).locallyIntegrable] with x hx hp hq
    apply tendsto_nhds_unique_of_eventuallyEq
      (hp.comp (Besicovitch.tendsto_filterAt _ x))
      (hq.comp (Besicovitch.tendsto_filterAt _ x))
    obtain ⟨r,hr,hx⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
    filter_upwards [Ioo_mem_nhdsGT hr] with t htt
    have sub := (closedBall_subset_closedBall htt.2.le).trans hx
    rw [Function.comp_apply, Function.comp_apply, average_eq, average_eq,
      h.localize htt.1 sub hf, h'.localize htt.1 sub hf, ht (Drop.thick_project htt.1 sub hf)]

/-- Every locally Lipschitz field is locally represented by triangles.
Again use projection onto a ball. -/
public lemma Chapel.cover
    {X : Type*} [PseudoMetricSpace X] {f : ℂ → X} {s : Set ℂ}
    (hs : IsOpen s) (hf : LocallyLipschitzOn s f) {z} (hz : z ∈ s) :
    ∃ p : Chapel f, z ∈ p.s := by
  obtain ⟨L,t,ht,lip⟩ := hf hz
  rw [hs.nhdsWithin_eq hz] at ht
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  have hg := Geoconvex.closedBall z r
  have hc : IsComplete (closedBall z r) := isClosed_closedBall.isComplete
  have hn : (closedBall z r).Nonempty := ⟨_, mem_closedBall_self hr.le⟩
  let a := core - z
  let p x := project (closedBall z r) (x - a)
  have hp : Thick (f ∘ p) := by
    have hi : Isometry (· - a) := Isometry.of_dist_eq fun _ _ => dist_sub_right _ _ _
    have hl : LipschitzWith (1*1) p :=
      (hg.lipschitz_project hc hn).comp hi.lipschitzWith
    exact ⟨_, lip.comp hl.lipschitzOnWith fun _ _ => h (hg.projects hc hn _).mem⟩
  refine ⟨⟨ball z r ∩ (· + a) ⁻¹' interior patch,
    isOpen_ball.inter (isOpen_interior.preimage (continuous_add_const a)),
    a, fun _ hx => hx.2, _, hp, ?_⟩,
    mem_ball_self hr, ?_⟩
  · intro x hx
    change f x = f (project _ ((x + a) - a))
    rw [add_sub_cancel_right,
      project_self (ball_subset_closedBall hx.1)]
  · change z + (core - z) ∈ interior patch
    simpa using core_mem_interior

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
