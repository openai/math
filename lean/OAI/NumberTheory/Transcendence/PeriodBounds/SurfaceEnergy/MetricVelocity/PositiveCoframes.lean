module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DifferentialData
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PullbackTensor
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter
import OAI.NumberTheory.Transcendence.Shared.Cholesky
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Matrix.Order

/-!
# Positive coframes; metric differentiation assembly

Every smooth metric tensor can be represented by a smooth positive
coframe on the region of interest, via smooth Cholesky factorization
(with an orientation check). We finish the proof of Foundations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open Filter Set MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace Op

variable {g : Op}

@[expose] public section

def SPD (G : Op) : Prop :=
  G.IsSymmetric ∧ ∀ v : ℂ, v ≠ 0 → 0 < quad G v

theorem SPD.isPositive (h : SPD g) : g.IsPositive := by
  refine ⟨h.1, fun v => ?_⟩
  by_cases hv : v = 0
  · change 0 ≤ quad g v
    simp [hv, quad]
  · exact (h.2 v hv).le

theorem SPD.det_pos (h : SPD g) : 0 < g.det := by
  refine lt_of_le_of_ne (det_nonneg h.isPositive) (Ne.symm ?_)
  rw [det_ne_zero_iff_injective]
  change Function.Injective g.toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  change g v = 0 at hv
  by_contra hv'
  exact (h.2 v hv').ne' (by rw [quad, hv, inner_zero_left])

theorem spd_of_pos (hp : g.IsPositive) (hg : g.det ≠ 0) : SPD g :=
  ⟨hp.isSymmetric, fun v hv =>
    lt_of_le_of_ne (quad_nonneg hp v) (fun h => hg (det_eq_zero hp hv h.symm))⟩

theorem spd_gram (hg : g.det ≠ 0) : SPD (g.adjoint * g) :=
  spd_of_pos (isPositive_gram g) ((det_gram g).symm ▸ pow_ne_zero _ hg)

end

-- Flip to positive orientation locally (cf. MeshCosts.Axle, constant-sign case)
private def C : Op :=
  Complex.conjLIE.toContinuousLinearEquiv

private def orient (g : Op) : Op :=
  if g.det < 0 then C * g else g

private theorem gram_orient (g : Op) :
    (orient g).adjoint * orient g = g.adjoint * g := by
  unfold orient
  split
  · refine gram_eq fun x => ?_
    exact Complex.conjLIE.norm_map (g x)
  · rfl

private theorem det_orient (hg : g.det ≠ 0) : 0 < (orient g).det := by
  unfold orient
  split
  · rename_i h
    have hc : C.det = -1 := Complex.det_conjLIE
    rw [det_mul, hc, neg_one_mul]
    exact neg_pos.mpr h
  · rename_i h
    exact lt_of_le_of_ne (not_lt.mp h) hg.symm

private theorem cd_orient (hg : g.det ≠ 0) : ContDiffAt ℝ ∞ orient g := by
  rcases hg.lt_or_gt with h|h
  · apply (contDiffAt_const (c := C) |>.mul contDiffAt_id).congr_of_eventuallyEq
    filter_upwards [(continuous_det.tendsto g).eventually (gt_mem_nhds h)] with x hx
    exact ite_eq_left hx
  · apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(continuous_det.tendsto g).eventually (lt_mem_nhds h)] with x hx
    exact ite_eq_right (not_lt_of_gt hx)

open scoped Matrix Matrix.Norms.Elementwise

local notation "b" => Complex.orthonormalBasisOneI
local notation "B" => Complex.orthonormalBasisOneI.toBasis

private def mat : Op ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (LinearMap.toContinuousLinearMap.symm.trans
    (LinearMap.toMatrix B B)).toContinuousLinearEquiv

private theorem posDef_mat (hg : SPD g) : (mat g).PosDef := by
  have hs := (LinearMap.posSemidef_toMatrix_iff b).mpr hg.isPositive.toLinearMap
  apply hs.posDef_iff_det_ne_zero.mpr
  rw [LinearMap.det_toMatrix]
  exact hg.det_pos.ne'

private theorem mat_gram (g : Op) :
    mat (g.adjoint * g) = (mat g)ᵀ * mat g := by
  change LinearMap.toMatrix B B (g.adjoint.toLinearMap.comp g.toLinearMap) = _
  rw [LinearMap.toMatrix_comp B B B, ← adjoint_toLinearMap, LinearMap.toMatrix_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Smooth factorization on the positive definite cone. -/
public theorem factor :
    ∃ F : Op → Op, ∀ G, SPD G → ContDiffAt ℝ ∞ F G ∧
      0 < (F G).det ∧ (F G).adjoint * F G = G := by
  let F := mat.symm ∘ cholesky ∘ mat
  refine ⟨orient ∘ F, fun G hG => ?_⟩
  have hp := posDef_mat hG
  have hd : ContDiffAt ℝ ∞ F G :=
    mat.symm.contDiff.contDiffAt.comp G ((contDiffAt_cholesky hp).comp G mat.contDiff.contDiffAt)
  have h : (F G).adjoint * F G = G := by
    apply mat.injective
    rw [mat_gram]
    simp only [F, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact cholesky_gram hp
  have hdet : (F G).det ≠ 0 := by
    have hG' := hG.det_pos
    rw [← h, det_gram, sq_pos_iff] at hG'
    exact hG'
  exact ⟨(cd_orient hdet).comp G hd, det_orient hdet, (gram_orient _).trans h⟩

end Op

namespace MetricVelocity

public section

variable {s : Set ℂ} {G g : ℂ → Op}

theorem Tensor.frame (h : Tensor G s) : ∃ g, Frame g s ∧ ∀ z ∈ s, G z = (g z).adjoint * g z := by
  obtain ⟨F, hF⟩ := Op.factor
  have p (z) (hz : z ∈ s) := hF (G z) (h.pos z hz)
  exact ⟨F ∘ G, ⟨fun z hz => (p z hz).1.comp_contDiffWithinAt z (h.smooth z hz),
    fun z hz => (p z hz).2.1⟩, fun z hz => (p z hz).2.2.symm⟩

theorem Frame.tensor (h : Frame g s) : Tensor (fun z => (g z).adjoint * g z) s where
  smooth := by
    simpa only [Function.comp_apply, starL'_apply, star_eq_adjoint] using
      ((starL' ℝ : Op ≃L[ℝ] Op).contDiff.comp_contDiffOn h.smooth).mul h.smooth
  pos z hz := Op.spd_gram (h.pos z hz).ne'

theorem tensor_iff_frame :
    Tensor G s ↔ ∃ g, Frame g s ∧ ∀ z ∈ s, G z = (g z).adjoint * g z := by
  refine ⟨Tensor.frame, ?_⟩
  rintro ⟨g, hg, hG⟩
  refine ⟨hg.tensor.smooth.congr hG, fun z hz => ?_⟩
  rw [hG z hz]
  exact hg.tensor.pos z hz

theorem frame_one (s : Set ℂ) : Frame 1 s where
  smooth := contDiffOn_const
  pos _ _ := by simp [Op.det_one]

theorem Frame.det_ne (h : Frame g s) : ∀ z ∈ s, (g z).det ≠ 0 :=
  fun z hz => (h.pos z hz).ne'

theorem Frame.continuousOn (h : Frame g s) : ContinuousOn g s :=
  h.smooth.continuousOn

open OAI.NumberTheory.Transcendence.Schanuel CAT

theorem Frame.integrable {X : Type*} [MetricSpace X] [Space X]
    (h : Frame g s) (hs : IsCompact s) (hs' : s =ᵐ[volume] interior s)
    {f : ℂ → X} (hf : LocallyLipschitzOn s f) :
    IntegrableOn (dirichlet g f) s :=
  integrableOn_dirichlet hs hs' hf h.continuousOn h.det_ne

theorem Frame.locallyIntegrable {X : Type*} [MetricSpace X] [Space X]
    (h : Frame g s) (hs : IsOpen s)
    {f : ℂ → X} (hf : LocallyLipschitzOn s f) :
    LocallyIntegrableOn (dirichlet g f) s :=
  locallyIntegrableOn_dirichlet_open hs hf h.continuousOn h.det_ne

-- Basic one-liner, as e.g. in OAI.NumberTheory.PadicHodge.Lip.Int.FirstJet
theorem locally_of_lipschitzOnWith {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {s : Set α} {f : α → β} {K : NNReal} (hf : LipschitzOnWith K f s) :
    LocallyLipschitzOn s f :=
  fun _ _ => ⟨K, s, self_mem_nhdsWithin, hf⟩

universe u v

theorem foundations : Foundations.{u,v} where
  locallyUniform h _ hK := h.tendstoUniformlyOn hK
  ae hs hf := ae_exists_hasMDAt (EventuallyEq.of_eq hs.interior_eq.symm) hf
  germ h := ⟨fun w => w.congr h.symm, fun w => w.congr h⟩
  unique_speed h v := h.speed_iff v
  quadrilateral h := ⟨h.quadrilateral, h.parallelogram⟩
  quadratic h := h.quadratic
  coframe _ _ := tensor_iff_frame
  gram := quad_gram
  inverse h := ⟨Op.inverse_mul_self h.ne', Op.mul_inverse_self h.ne'⟩
  distortion h := Op.distortion h
  ellipticity h _ hK := Op.ellipticity h hK
  almost_everywhere hs _ hf :=
    (ae_hasQAt_qField hs hf).mono fun _ hz => ⟨qField_pos _ _, hz⟩
  unique hq h := h.qField_eq hq
  formula h := ⟨Op.det_gram _, dens_gram _ _,
    Op.sqrt_det_gram h.ne' (qField_pos _ _)⟩
  comparison h := ⟨mapJac_nonneg _ _, mapJac_le_dirichlet h.ne'⟩
  real hf _ h := by rw [dirichlet_real hf, abs_of_pos h]
  standard := frame_one
  real_space := inferInstance
  standard_real hs hf :=
    (ae_differentiableAt hs hf).mono fun _ hz => ⟨hz, dirichlet_real_one hz⟩
  local_density _ h := ⟨dirichlet_scale h, mapJac_scale h⟩
  natural hg _ he _ ha h :=
    have hd := Op.det_ne_zero_of_conformal ha hg.ne' h
    ⟨dirichlet_comp he hd ha h, mapJac_comp he hd⟩
  integrable hs hs' _ hg _ _ hf :=
    have hf' := locally_of_lipschitzOnWith hf
    ⟨hg.integrable hs hs' hf', integrableOn_mapJac hs hs' hf'⟩
  integrable_compact hs hk hks _ hg _ hf :=
    ⟨(hg.locallyIntegrable hs hf).integrableOn_compact_subset hks hk,
      (locallyIntegrableOn_mapJac_open hs hf).integrableOn_compact_subset hks hk⟩
  extension hs h := ⟨energy_congr_dist hs h, mapArea_congr_dist hs h⟩

theorem Foundations.of_prerequisites : Foundations.{u,v} := foundations

end
end MetricVelocity
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
