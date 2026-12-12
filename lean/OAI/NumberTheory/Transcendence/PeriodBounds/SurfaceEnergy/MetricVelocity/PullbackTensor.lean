/-
Includes modified adaptation: see `realize` (SeparationQuotient setup);
credit also OAI/LinearAlgebra/SpectralBooks/SectorQuadratic.lean
(`seminorm_sq_of_quotient_rigidity`). For OAI sources distributed in this repo
see LICENSE and the original notices.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.MetricDifferential
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The pullback tensor

For nonpositively curved targets, metric differentials are quadratic
(after squaring); a direct consequence of quadrilateral comparison for
two different parallelograms, and Jordan-von Neumann. We also prove
measurability and integrability results about the densities on the plane.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology NNReal InnerProductSpace

variable {X : Type*} [MetricSpace X] [Space X]
universe u

namespace HasMDAt

private theorem realize {V : Type u} [AddCommGroup V] [Module ℝ V]
    (p : Seminorm ℝ V)
    (hp : ∀ a b : V, p (a + b) ^ 2 + p (a - b) ^ 2 = 2 * (p a ^ 2 + p b ^ 2)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (L : V →ₗ[ℝ] H),
      Function.Surjective L ∧ ∀ v, p v = ‖L v‖ := by
  -- Separation quotient trick as in OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison
  -- (`sector_N`; first lines here adapted).
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ V := ⟨fun c v => (map_smul_eq_mul p c v).le⟩
  let L := (SeparationQuotient.mkCLM ℝ V).toLinearMap
  have hL : Function.Surjective L := SeparationQuotient.surjective_mk
  have hN (v) : p v = ‖L v‖ := rfl
  let : InnerProductSpace ℝ (SeparationQuotient V) := InnerProductSpace.ofNorm ℝ (by
    intro x y
    obtain ⟨a, rfl⟩ := hL x
    obtain ⟨b, rfl⟩ := hL y
    simpa only [hN, map_add, map_sub, sq] using hp a b)
  exact ⟨_, inferInstance, inferInstance, L, hL, hN⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → X} {p : E → ℝ} {x : E}

theorem quadrilateral (h : HasMDAt f p x) (a b c d : E) :
    p (a - c) ^ 2 + p (b - d) ^ 2 ≤
      p (a - b) ^ 2 + p (b - c) ^ 2 + p (c - d) ^ 2 + p (d - a) ^ 2 := by
  have t (u v) := (h.fixed u v).pow 2
  refine le_of_tendsto_of_tendsto ((t a c).add (t b d))
    ((((t a b).add (t b c)).add (t c d)).add (t d a)) ?_
  refine .of_forall fun r => ?_
  simp only [div_pow, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  let A u := f (x + r • u)
  have hcross := cross_le (A a) (A b) (A d) (A c)
  rw [cross, dist_comm (A a) (A d), dist_comm (A d) (A c)] at hcross
  linarith only [hcross, sq_nonneg (dist (A a) (A b) - dist (A c) (A d))]

theorem parallelogram (h : HasMDAt f p x) (a b : E) :
    p (a + b) ^ 2 + p (a - b) ^ 2 = 2 * (p a ^ 2 + p b ^ 2) := by
  -- For similar arguments see OAI.NumberTheory.Transcendence.IteratedPeriods.Tall.CLT.OrbitEnergy,
  -- OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Rigidity.
  apply le_antisymm
  · have h1 := h.quadrilateral 0 a (a + b) b
    rw [zero_sub, h.neg, zero_sub, h.neg, show a - (a + b) = -b by abel, h.neg,
      add_sub_cancel_right, sub_zero] at h1
    linarith only [h1]
  · have h2 := h.quadrilateral a b (-a) (-b)
    rw [sub_neg_eq_add, sub_neg_eq_add, ← two_smul ℝ, ← two_smul ℝ, h.smul, h.smul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show -a - -b = -(a - b) by abel, h.neg,
      show -b - a = -(a + b) by abel, h.neg,
      sub_neg_eq_add b a, add_comm b a] at h2
    linarith only [h2]

theorem representation (h : HasMDAt f p x) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (L : E →ₗ[ℝ] H),
      Function.Surjective L ∧ ∀ v, p v = ‖L v‖ :=
  realize h.seminorm h.parallelogram

theorem quadratic (h : HasMDAt f p x) :
    ∃ q : QuadraticForm ℝ E, ∀ v, p v ^ 2 = q v := by
  obtain ⟨H, _, _, L, -, he⟩ := h.representation
  refine ⟨(LinearMap.BilinMap.toQuadraticMap (innerₗ H)).comp L, fun v => ?_⟩
  rw [he]
  exact (real_inner_self_eq_norm_sq _).symm

end HasMDAt

variable {f : ℂ → X} {s : Set ℂ} {g : ℂ → Op}

theorem HasMDAt.hasQAt_qField {p : ℂ → ℝ} {z : ℂ} (h : HasMDAt f p z) :
    HasQAt f (quad (qField f z)) z := by
  obtain ⟨H, _, _, L, hL, he⟩ := h.representation
  have := FiniteDimensional.of_surjective L hL
  let B := L.toContinuousLinearMap
  exact (h.hasQAt.congr_q (fun v =>
    (congrArg (· ^ 2) (he v)).trans (quad_adjoint_comp_self B v).symm)).hasQAt_qField
      B.isPositive_adjoint_comp_self

theorem HasMDAt.speed_sq_eq {p : ℂ → ℝ} {z : ℂ} (h : HasMDAt f p z) (u : ℂ) :
    p u ^ 2 = quad (qField f z) u :=
  congrFun (h.hasQAt.unique h.hasQAt_qField) u

theorem ae_hasQAt_qField (hs : s =ᵐ[volume] interior s) (hf : LocallyLipschitzOn s f) :
    ∀ᵐ z ∂volume.restrict s, HasQAt f (quad (qField f z)) z := by
  filter_upwards [ae_exists_hasMDAt hs hf] with z hz
  obtain ⟨p, hp⟩ := hz
  exact hp.hasQAt_qField

open TopologicalSpace in
theorem Op.aemeasurable_of_quad {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : α → Op} (hq : ∀ x, (q x).IsSymmetric)
    (hm : ∀ u, AEMeasurable (fun x => quad (q x) u) μ) :
    AEMeasurable q μ := by
  let t := {Q : Op | Q.IsSymmetric}
  have ht : MeasurableSet t := by
    simp only [t, ← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have h : Continuous (fun x : Op => x.adjoint) := ContinuousLinearMap.adjoint.continuous
    exact (isClosed_eq h continuous_id).measurableSet
  let P (Q : Op) (n : ℕ) := quad Q (denseSeq ℂ n)
  have hc : Continuous P := continuous_pi fun n =>
    continuous_quad.comp (continuous_id.prodMk continuous_const)
  have he : MeasurableEmbedding (t.domRestrict P) := by
    refine hc.continuousOn.measurableEmbedding ht ?_
    intro Q hQ R hR h
    refine Op.ext hQ hR ?_
    exact fun u => (denseRange_denseSeq ℂ).induction_on u (isClosed_eq
      (continuous_quad.comp (continuous_const.prodMk continuous_id))
      (continuous_quad.comp (continuous_const.prodMk continuous_id))) (congrFun h)
  have hq' : AEMeasurable (fun x => (⟨q x, hq x⟩ : t)) μ :=
    he.aemeasurable_comp_iff.mp (AEMeasurable.of_eval (fun n => hm (denseSeq ℂ n)))
  exact measurable_subtype_coe.comp_aemeasurable hq'

theorem aemeasurable_qField (hs : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f) :
    AEMeasurable (qField f) (volume.restrict s) := by
  refine Op.aemeasurable_of_quad (fun z => (qField_pos f z).isSymmetric) ?_
  intro u
  classical
  let t (r : ℝ) := (fun z => z + r • u) ⁻¹' interior s ∩ interior s
  let D (r : ℝ) (z : ℂ) := (dist (f (z + r • u)) (f z) / r) ^ 2
  refine aemeasurable_of_tendsto_metrizable_ae (f := fun r => (t r).piecewise (D r) (fun _ => 0))
    (𝓝[>] (0 : ℝ)) ?_ ?_
  · intro r
    have hd : ContinuousOn (fun z => z + r • u) (t r) := by fun_prop
    have hf' : ContinuousOn f (t r) :=
      hf.continuousOn.mono (fun _ hz => interior_subset hz.2)
    have hf'' : ContinuousOn (fun z => f (z + r • u)) (t r) :=
      hf.continuousOn.comp hd (fun _ hz => interior_subset hz.1)
    have hc : ContinuousOn (D r) (t r) := fun z hz =>
      (((hf'' z hz).tendsto.dist (hf' z hz)).div_const r).pow 2
    have ht : IsOpen (t r) :=
      (isOpen_interior.preimage (continuous_id'.add_const _)).inter isOpen_interior
    exact (hc.measurable_piecewise continuousOn_const ht.measurableSet).aemeasurable
  · have ha : ∀ᵐ z ∂volume.restrict s, z ∈ interior s := by
      rw [Measure.restrict_congr_set hs]
      exact ae_restrict_mem isOpen_interior.measurableSet
    filter_upwards [ha, ae_hasQAt_qField hs hf] with z hz hq
    refine (hq.speed_sq u).congr' ?_
    have hlim : Tendsto (fun r : ℝ => z + r • u) (𝓝[>] 0) (𝓝 z) := by
      have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [zero_smul, add_zero] using (hr.smul_const u).const_add z
    filter_upwards [hlim.eventually_mem (isOpen_interior.mem_nhds hz)] with r hr
    exact (Set.piecewise_eq_of_mem _ (D r) (fun _ => 0) (show z ∈ t r from ⟨hr, hz⟩)).symm

theorem aemeasurable_mapJac (hs : s =ᵐ[volume] interior s) (hf : LocallyLipschitzOn s f) :
    AEMeasurable (mapJac f) (volume.restrict s) :=
  (ContinuousLinearMap.continuous_det.sqrt).measurable.comp_aemeasurable
    (aemeasurable_qField hs hf)

theorem Op.measurable_inverse : Measurable (ContinuousLinearMap.inverse : Op → Op) := by
  let t := {Q : Op | Q.det ≠ 0}
  have hc : ContinuousOn (ContinuousLinearMap.inverse : Op → Op) t :=
    fun _ hx => (Op.continuousAt_inverse hx).continuousWithinAt
  have hc' : ContinuousOn (ContinuousLinearMap.inverse : Op → Op) tᶜ :=
    continuousOn_const.congr (fun _ hx => Op.inverse_eq_zero (not_ne_iff.mp hx))
  classical
  have ht : MeasurableSet t :=
    (isOpen_ne_fun ContinuousLinearMap.continuous_det continuous_const).measurableSet
  simpa using hc.measurable_piecewise hc' ht

theorem measurable_dens : Measurable (fun p : Op × Op => dens p.1 p.2) := by
  have hi (v : ℂ) : Measurable (fun p : Op × Op => quad p.2 (p.1.inverse v)) :=
    continuous_quad.measurable.comp (measurable_snd.prodMk
      ((ContinuousLinearMap.apply ℝ ℂ v).continuous.measurable.comp
        (Op.measurable_inverse.comp measurable_fst)))
  exact (((hi _).add (hi _)).div_const _).mul
    (ContinuousLinearMap.continuous_det.abs.measurable.comp measurable_fst)

theorem aemeasurable_dirichlet (hs : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f) (hg : AEMeasurable g (volume.restrict s)) :
    AEMeasurable (dirichlet g f) (volume.restrict s) := by
  unfold dirichlet
  simpa only [Function.comp_def] using
    measurable_dens.comp_aemeasurable (hg.prodMk (aemeasurable_qField hs hf))

omit [Space X] in
private theorem locallyIntegrableOn_of_qField_bound
    {E : Type*} [NormedAddCommGroup E]
    (hs : s =ᵐ[volume] interior s) (hf : LocallyLipschitzOn s f)
    {F : ℂ → E} {G : ℂ → ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict s)) (hG : LocallyIntegrableOn G s)
    (hb : ∀ z, ‖F z‖ ≤ ‖qField f z‖ * G z) :
    LocallyIntegrableOn F s := by
  intro x hx
  obtain ⟨K, t, ht, hf⟩ := hf hx
  obtain ⟨u, hu, hi⟩ := hG x hx
  obtain ⟨v, hv, hxv, hsub⟩ := mem_nhdsWithin.mp (inter_mem ht hu)
  have hvu : v ∩ s ⊆ u := hsub.trans inter_subset_right
  refine ⟨v ∩ s, by rw [inter_comm]; exact inter_mem_nhdsWithin _ (hv.mem_nhds hxv), ?_⟩
  apply ((hi.mono_set hvu).const_mul ((K : ℝ) ^ 2)).mono
    (hF.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))
  rw [Measure.restrict_congr_set (EventuallyEqSet.inter .rfl hs)]
  filter_upwards [ae_restrict_mem (hv.inter isOpen_interior).measurableSet] with z hz
  have hzt : t ∈ 𝓝 z := mem_of_superset
    (inter_mem (hv.mem_nhds hz.1) (mem_interior_iff_mem_nhds.mp hz.2))
    (hsub.trans inter_subset_left)
  apply (hb z).trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg (qField_lipschitz_bound hf hzt) (le_abs_self _) (norm_nonneg _) (abs_nonneg _)

theorem locallyIntegrableOn_qField (hs : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f) :
    LocallyIntegrableOn (qField f) s :=
  locallyIntegrableOn_of_qField_bound hs hf
    (aemeasurable_qField hs hf).aestronglyMeasurable
    ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn s) (by simp)

theorem locallyIntegrableOn_mapJac (hs : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f) :
    LocallyIntegrableOn (mapJac f) s := by
  refine locallyIntegrableOn_of_qField_bound hs hf
    (aemeasurable_mapJac hs hf).aestronglyMeasurable
    ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn s) ?_
  intro z
  rw [Real.norm_of_nonneg (mapJac_nonneg _ _), mul_one]
  exact Op.sqrt_det_le_norm _

theorem locallyIntegrableOn_dirichlet (hs : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f)
    (hg : AEMeasurable g (volume.restrict s))
    (hi : LocallyIntegrableOn (fun z => ‖g z‖ ^ 2 / |(g z).det|) s) :
    LocallyIntegrableOn (dirichlet g f) s := by
  refine locallyIntegrableOn_of_qField_bound hs hf
    (aemeasurable_dirichlet hs hf hg).aestronglyMeasurable hi ?_
  intro z
  rw [Real.norm_of_nonneg (dirichlet_nonneg _ _ _)]
  exact dirichlet_le _ _ _

theorem locallyIntegrableOn_dirichlet_one (hs : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f) :
    LocallyIntegrableOn (dirichlet 1 f) s :=
  locallyIntegrableOn_dirichlet hs hf aemeasurable_const
    ((locallyIntegrable_const (‖(1 : Op)‖ ^ 2 / |(1 : Op).det|)).locallyIntegrableOn s)

theorem Op.continuousOn_distortion (hg : ContinuousOn g s) (hd : ∀ x ∈ s, (g x).det ≠ 0) :
    ContinuousOn (fun z => ‖g z‖ ^ 2 / |(g z).det|) s :=
  (hg.norm.pow 2).div (ContinuousLinearMap.continuous_det.abs.comp_continuousOn hg)
    (fun x hx => abs_ne_zero.mpr (hd x hx))

theorem locallyIntegrableOn_dirichlet_continuous (hs : MeasurableSet s)
    (hs' : s =ᵐ[volume] interior s) (hf : LocallyLipschitzOn s f)
    (hg : ContinuousOn g s) (hd : ∀ x ∈ s, (g x).det ≠ 0) :
    LocallyIntegrableOn (dirichlet g f) s :=
  locallyIntegrableOn_dirichlet hs' hf (hg.aemeasurable hs)
    ((Op.continuousOn_distortion hg hd).locallyIntegrableOn hs)

theorem MetricVelocity.ae_interior_of_isOpen (hs : IsOpen s) : s =ᵐ[volume] interior s :=
  EventuallyEq.of_eq hs.interior_eq.symm

theorem ae_hasQAt_qField_open (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    ∀ᵐ z ∂volume.restrict s, HasQAt f (quad (qField f z)) z :=
  ae_hasQAt_qField (MetricVelocity.ae_interior_of_isOpen hs) hf

theorem locallyIntegrableOn_dirichlet_one_open (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    LocallyIntegrableOn (dirichlet 1 f) s :=
  locallyIntegrableOn_dirichlet_one (MetricVelocity.ae_interior_of_isOpen hs) hf

theorem locallyIntegrableOn_mapJac_open (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    LocallyIntegrableOn (mapJac f) s :=
  locallyIntegrableOn_mapJac (MetricVelocity.ae_interior_of_isOpen hs) hf

theorem locallyIntegrableOn_dirichlet_open (hs : IsOpen s) (hf : LocallyLipschitzOn s f)
    (hg : ContinuousOn g s) (hd : ∀ x ∈ s, (g x).det ≠ 0) :
    LocallyIntegrableOn (dirichlet g f) s :=
  locallyIntegrableOn_dirichlet_continuous hs.measurableSet (MetricVelocity.ae_interior_of_isOpen hs) hf hg hd

theorem integrableOn_mapJac (hs : IsCompact s) (hs' : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f) : IntegrableOn (mapJac f) s :=
  (locallyIntegrableOn_mapJac hs' hf).integrableOn_isCompact hs

theorem integrableOn_dirichlet (hs : IsCompact s) (hs' : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f)
    (hg : ContinuousOn g s) (hd : ∀ x ∈ s, (g x).det ≠ 0) :
    IntegrableOn (dirichlet g f) s :=
  (locallyIntegrableOn_dirichlet_continuous hs.measurableSet hs' hf hg hd).integrableOn_isCompact hs

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
