module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PositiveCoframes
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Integral

/-!
# The infimum of energy is area

Following *Arithmetic estimates*, regularize the domain metric: given the
measurable pullback tensor q, smooth it and add δI. Holding δ
fixed, we stay in a compact convex set of metrics, making the
desmoothing limit easy. Then on sending δ to zero the corresponding
energy density goes to the area density, being squeezed pointwise
between sqrt(det q) and sqrt(det(q + δI)).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open MeasureTheory Filter Set Metric
open scoped Topology ContDiff NNReal
open OAI.NumberTheory.Transcendence.Schanuel CAT

namespace MetricVelocity

/-! ## Smoothing -/

open ContinuousLinearMap
open scoped Convolution

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {k : Set E} {f : ℂ → E}

private theorem mollify_mem (hk : Convex ℝ k) (hk' : IsClosed k)
    (hf : LocallyIntegrable f) (hm : ∀ᵐ z : ℂ, f z ∈ k)
    (φ : ContDiffBump (0 : ℂ)) (x : ℂ) :
    (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f : ℂ → E) x ∈ k := by
  let w : ℂ → ℝ≥0 := fun z => ⟨φ.normed volume z, φ.nonneg_normed z⟩
  have hw : Measurable w := φ.continuous_normed.measurable.subtype_mk
  have : IsProbabilityMeasure (volume.withDensity fun z => w z) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_coe_eq_integral w φ.integrable_normed]
    change ENNReal.ofReal (∫ z, φ.normed volume z) = 1
    rw [φ.integral_normed, ENNReal.ofReal_one]
  change (∫ z, w z • f (x - z)) ∈ k
  rw [← integral_withDensity_eq_integral_smul hw (fun z => f (x - z))]
  refine hk.integral_mem hk' ?_ ((integrable_withDensity_iff_integrable_smul hw).mpr ?_)
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hm
  · exact φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hf x

public theorem smooth_approx (hk : Convex ℝ k) (hk' : IsClosed k)
    (hf : LocallyIntegrable f) (hm : ∀ᵐ z : ℂ, f z ∈ k) :
    ∃ Q : ℕ → ℂ → E, (∀ n, ContDiff ℝ ∞ (Q n)) ∧ (∀ n z, Q n z ∈ k) ∧
      ∀ᵐ z : ℂ, Tendsto (fun n => Q n z) atTop (𝓝 (f z)) := by
  obtain ⟨r, -, hr, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let φ (n) : ContDiffBump (0 : ℂ) :=
    ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have hb : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    .of_forall fun n => (mul_div_cancel₀ (r n) (by norm_num : (2 : ℝ) ≠ 0)).symm.le
  refine ⟨_, fun n => (φ n).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) (φ n).contDiff_normed hf, fun n => mollify_mem hk hk' hf hm (φ n), ?_⟩
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) hlim hb hf

public theorem smooth_approxOn {s : Set ℂ} (hs : MeasurableSet s)
    (hk : Convex ℝ k) (hk' : IsClosed k) (h₀ : 0 ∈ k)
    (hf : IntegrableOn f s) (hm : ∀ᵐ z ∂volume.restrict s, f z ∈ k) :
    ∃ Q : ℕ → ℂ → E, (∀ n, ContDiff ℝ ∞ (Q n)) ∧ (∀ n z, Q n z ∈ k) ∧
      ∀ᵐ z ∂volume.restrict s, Tendsto (fun n => Q n z) atTop (𝓝 (f z)) := by
  have hi : ∀ᵐ z : ℂ, s.indicator f z ∈ k := by
    filter_upwards [ae_restrict_iff' hs |>.mp hm] with z hz
    by_cases h : z ∈ s
    · rw [indicator_of_mem h]; exact hz h
    · rwa [indicator_of_notMem h]
  obtain ⟨Q, hQ, hmem, hlim⟩ := smooth_approx hk hk' (hf.integrable_indicator hs).locallyIntegrable hi
  refine ⟨Q, hQ, hmem, (ae_restrict_iff' hs).mpr ?_⟩
  filter_upwards [hlim] with z hz hx
  rwa [indicator_of_mem hx] at hz

end
end MetricVelocity

/-! ## Regularization algebra -/

open ContinuousLinearMap

@[expose] public section

namespace Op

variable {q : Op} {R δ : ℝ}

/-- The closed ball in the positive cone. -/
def pool (R : ℝ) : Set Op := {q | q.IsPositive ∧ ‖q‖ ≤ R}

theorem isClosed_positive : IsClosed {q : Op | q.IsPositive} := by
  simp only [isPositive_def', IsSelfAdjoint, star_eq_adjoint, ofPred_and, ofPred_forall]
  refine (isClosed_eq adjoint.continuous continuous_id).inter (isClosed_iInter fun v => ?_)
  change IsClosed {q : Op | 0 ≤ quad q v}
  exact isClosed_le continuous_const (continuous_quad.comp (continuous_id.prodMk continuous_const))

theorem convex_positive : Convex ℝ {q : Op | q.IsPositive} := by
  intro x hx y hy a b ha hb _
  change x.IsPositive at hx
  change y.IsPositive at hy
  exact (hx.smul_of_nonneg ha).add (hy.smul_of_nonneg hb)

theorem pool_eq (R : ℝ) :
    pool R = {q : Op | q.IsPositive} ∩ closedBall 0 R := by
  simp [pool, closedBall, ofPred_and]

theorem convex_pool (R : ℝ) : Convex ℝ (pool R) := by
  rw [pool_eq]
  exact convex_positive.inter (convex_closedBall _ _)

theorem isCompact_pool (R : ℝ) : IsCompact (pool R) := by
  rw [pool_eq]
  exact (isCompact_closedBall _ _).inter_left isClosed_positive

theorem zero_mem_pool (hR : 0 ≤ R) : (0 : Op) ∈ pool R :=
  ⟨isPositive_zero, (norm_zero).trans_le hR⟩

theorem spd_add (hq : q.IsPositive) (hδ : 0 < δ) : SPD (q + δ • 1) := by
  refine ⟨(hq.add (isPositive_one.smul_of_nonneg hδ.le)).isSymmetric, fun v hv => ?_⟩
  rw [quad_add, quad_smul, quad_one]
  exact add_pos_of_nonneg_of_pos (quad_nonneg hq _) (by positivity)

end Op

theorem dens_self_gram (g : Op) :
    dens g (g.adjoint * g) = √((g.adjoint * g).det) := by
  have h : dens 1 1 = 1 := by
    rw [dens_one, Op.tr_eq, quad_one, quad_one, Complex.norm_I, norm_one]
    norm_num
  simpa only [one_mul, mul_one, h, Op.det_gram, Real.sqrt_sq_eq_abs] using
    dens_mul 1 1 g

theorem dens_le_add {g q : Op} {δ : ℝ} (hδ : 0 ≤ δ)
    (he : g.adjoint * g = q + δ • 1) : dens g q ≤ √((q + δ • 1).det) := by
  rw [← he, ← dens_self_gram]
  refine dens_mono _ fun v => ?_
  rw [he, quad_add, quad_smul, quad_one]
  exact le_add_of_nonneg_right (by positivity)

theorem dens_le_add_norm {g q : Op} {δ : ℝ} (hδ : 0 ≤ δ)
    (he : g.adjoint * g = q + δ • 1) : dens g q ≤ ‖q‖ + δ := by
  refine (dens_le_add hδ he).trans ((Op.sqrt_det_le_norm _).trans ?_)
  simpa [norm_smul, abs_of_nonneg hδ] using norm_add_le q (δ • 1)

theorem tendsto_dens_add {q : Op} (hq : q.IsPositive)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n) (hlim : Tendsto δ atTop (𝓝 0))
    {g : ℕ → Op} (hg : ∀ n, (g n).det ≠ 0)
    (he : ∀ n, (g n).adjoint * g n = q + δ n • 1) :
    Tendsto (fun n => dens (g n) q) atTop (𝓝 (√q.det)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => sqrt_det_le_dens (hg n) hq) (fun n => dens_le_add (hδ n) (he n))
  apply ((continuous_det.tendsto q).sqrt).comp
  have h := (hlim.smul_const (1 : Op)).const_add q
  rwa [zero_smul ℝ (1 : Op), add_zero] at h

end

/-! ## Area via two dominated limits

Suppose all smooth metrics cost at least r (Dirichlet energy).
The same lower bound persists after smoothing is removed, then
after δ tends to zero.
-/

namespace MetricVelocity

variable {s : Set ℂ} {r : ℝ}

private def Costs (s : Set ℂ) (r : ℝ) (w : ℂ → ℝ) : Prop :=
  AEStronglyMeasurable w (volume.restrict s) ∧ r ≤ ∫ z in s, w z

private theorem costs_limit (hs : IsCompact s) (C : ℝ)
    {w : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hw : ∀ n, Costs s r (w n))
    (bound : ∀ n, ∀ᵐ z ∂volume.restrict s, ‖w n z‖ ≤ C)
    (lim : ∀ᵐ z ∂volume.restrict s, Tendsto (fun n => w n z) atTop (𝓝 (v z))) :
    Costs s r v := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hw n).1) lim,
    ge_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hw n).1) (integrable_const C) bound lim) (fun n => (hw n).2)⟩

variable {q : ℂ → Op} {R : ℝ}

private theorem costs_reg (hs : IsCompact s)
    (h : ∀ g : ℂ → Op, ContDiff ℝ ∞ g → (∀ z, 0 < (g z).det) →
      Costs s r (fun z => dens (g z) (q z)))
    (hR : 0 ≤ R)
    (hq : IntegrableOn q s)
    (hm : ∀ᵐ z ∂volume.restrict s, q z ∈ Op.pool R)
    (F : Op → Op) (hd : ∀ p ∈ Op.pool R, ContDiffAt ℝ ∞ F p)
    (hp : ∀ p ∈ Op.pool R, 0 < (F p).det) :
    Costs s r (fun z => dens (F (q z)) (q z)) := by
  obtain ⟨Q, dQ, mQ, hlim⟩ :=
    smooth_approxOn hs.measurableSet (Op.convex_pool R)
      (Op.isCompact_pool R).isClosed (Op.zero_mem_pool hR) hq hm
  have cd (n) : ContDiff ℝ ∞ (F ∘ Q n) :=
    contDiff_iff_contDiffAt.mpr (fun z => (hd _ (mQ n z)).comp z (dQ n).contDiffAt)
  have hc : ContinuousOn (fun x : Op × Op => dens (F x.1) x.2) (Op.pool R ×ˢ Op.pool R) :=
    fun x hx => tendsto_dens
      ((hd _ hx.1).continuousAt.tendsto.comp continuousWithinAt_fst.tendsto)
      continuousWithinAt_snd.tendsto (hp _ hx.1).ne'
  obtain ⟨C, hC⟩ := ((Op.isCompact_pool R).prod (Op.isCompact_pool R)).exists_bound_of_continuousOn hc
  refine costs_limit hs C (w := fun n z => dens (F (Q n z)) (q z))
    (fun n => h (F ∘ Q n) (cd n) (fun z => hp _ (mQ n z)))
    (fun n => hm.mono (fun z hz => hC (Q n z, q z) ⟨mQ n z, hz⟩)) ?_
  filter_upwards [hm, hlim] with z hz hz'
  exact tendsto_dens ((hd _ hz).continuousAt.tendsto.comp hz') tendsto_const_nhds (hp _ hz).ne'

private theorem costs_area (hs : IsCompact s)
    (h : ∀ g : ℂ → Op, ContDiff ℝ ∞ g → (∀ z, 0 < (g z).det) →
      Costs s r (fun z => dens (g z) (q z)))
    (hR : 0 ≤ R)
    (hq : IntegrableOn q s)
    (hm : ∀ᵐ z ∂volume.restrict s, q z ∈ Op.pool R) :
    Costs s r (fun z => √(q z).det) := by
  obtain ⟨δ, -, hb, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one (α := ℝ))
  obtain ⟨F, hF⟩ := Op.factor
  let g (n) (p : Op) := F (p + δ n • 1)
  have hp (n) (p : Op) (h : p ∈ Op.pool R) := hF _ (Op.spd_add h.1 (hb n).1)
  have cd (n) (p : Op) (h : p ∈ Op.pool R) : ContDiffAt ℝ ∞ (g n) p :=
    (hp n p h).1.comp p (contDiffAt_id.add contDiffAt_const)
  refine costs_limit hs (R + 1) (w := fun n z => dens (g n (q z)) (q z))
    (fun n => costs_reg hs h hR hq hm _ (cd n) (fun p h => (hp n p h).2.1)) ?_ ?_
  · intro n
    filter_upwards [hm] with z hz
    rw [Real.norm_of_nonneg (dens_nonneg _ hz.1)]
    exact (dens_le_add_norm (hb n).1.le (hp n _ hz).2.2).trans (add_le_add hz.2 (hb n).2.le)
  · filter_upwards [hm] with z hz
    exact tendsto_dens_add hz.1 (fun n => (hb n).1.le) hlim
      (fun n => (hp n _ hz).2.1.ne') (fun n => (hp n _ hz).2.2)

end MetricVelocity

public section

variable {X : Type*} [MetricSpace X] [Space X]
variable {s : Set ℂ} {f : ℂ → X}

theorem mapArea_le_energy (hs : IsCompact s) (hs' : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f)
    {g : ℂ → Op} (hg : ContinuousOn g s) (hd : ∀ z ∈ s, (g z).det ≠ 0) :
    mapArea f s ≤ energy g f s :=
  setIntegral_mono_on (integrableOn_mapJac hs hs' hf)
    (integrableOn_dirichlet hs hs' hf hg hd)
    hs.measurableSet (fun z hz => mapJac_le_dirichlet (hd z hz))

theorem exists_energy_lt (hs : IsCompact s) (hs' : s =ᵐ[volume] interior s)
    {L : ℝ≥0} (hf : LipschitzOnWith L f s) {r : ℝ} (hr : mapArea f s < r) :
    ∃ g : ℂ → Op, ContDiff ℝ ∞ g ∧ (∀ z, 0 < (g z).det) ∧ energy g f s < r := by
  by_contra! h
  have hf' := MetricVelocity.locally_of_lipschitzOnWith hf
  refine hr.not_ge (MetricVelocity.costs_area hs (q := qField f) ?_
    (sq_nonneg (L : ℝ)) ((locallyIntegrableOn_qField hs' hf').integrableOn_isCompact hs) ?_).2
  · intro g hg hd
    exact ⟨(integrableOn_dirichlet hs hs' hf' hg.continuous.continuousOn
      (fun z _ => (hd z).ne')).aestronglyMeasurable, h g hg hd⟩
  · rw [Measure.restrict_congr_set hs']
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    exact ⟨qField_pos _ _, qField_lipschitz_bound hf (mem_interior_iff_mem_nhds.mp hz)⟩

theorem MetricVelocity.AreaLaw.of_prerequisites.{u} : MetricVelocity.AreaLaw.{u} where
  mapArea_le_energy hs hs' _ hg hd _ _ hf :=
    SurfaceEnergy.mapArea_le_energy hs hs' (MetricVelocity.locally_of_lipschitzOnWith hf) hg (fun z hz => (hd z hz).ne')
  exists_energy_lt hs hs' _ _ hf _ h :=
    SurfaceEnergy.exists_energy_lt hs hs' hf h

end
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
