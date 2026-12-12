module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ScaledPrimitives
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PullbackTensor
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.GlobalDensity
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Integrals on shrinking patches (for C.27)

Read the density at typical points by sampling, `Focus.diffs`.
Shrinking patches near such a point are studied in zoomed spaces.
Samples there, postcomposed even by a primitive-preserving isometry,
have limiting energy and primitive integrals determined by values at the point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open Set MetricMesh
open scoped Topology NNReal

def crop (z : ℂ) (r : ℝ) (w : ℂ) : ℂ := z + r • w

lemma crop_sub {z : ℂ} {r : ℝ} (hr : 0 < r) :
    crop z r '' patch ⊆ Metric.closedBall z r := by
  rintro _ ⟨w, hw, rfl⟩
  simpa only [crop, Metric.mem_closedBall, dist_self_add_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_one]
    using mul_le_mul_of_nonneg_left (norm_le_one hw) hr.le

lemma diff_crop (z : ℂ) (r : ℝ) (w : ℂ) :
    HasFDerivAt (crop z r) (r • (1 : Op)) w :=
  ((hasFDerivAt_id w).const_smul r).const_add z

-- cf Textile's det_scaled; here direct specialization.
lemma det_crop (r : ℝ) : (r • (1 : Op)).det = r ^ 2 := by
  rw [Op.det_smul, Op.det_one, mul_one]

lemma integral_crop (z : ℂ) {r : ℝ} (hr : 0 < r) (g : ℂ → ℝ) :
    (∫ w in crop z r '' patch, g w) = r ^ 2 * (∫ w in patch, g (crop z r w)) := by
  simp only [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_patch
      (fun w _ => (diff_crop z r w).hasFDerivWithinAt)
      (fun _ _ _ _ h => smul_right_injective _ hr.ne' (add_left_cancel h)),
    det_crop, abs_sq, smul_eq_mul, integral_const_mul]

lemma ae_crop_global {g : ℂ → ℝ} (hg : Integrable g) :
    ∀ᵐ z ∂volume, Tendsto (fun r => ∫ w in patch, g (crop z r w)) (𝓝[>] 0)
      (𝓝 (volume.real patch * g z)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    volume hg.locallyIntegrable 0] with z h
  have lim := (h (fun _ => z) id tendsto_id (by simp)).const_mul
    (volume.real (Metric.ball (0 : ℂ) 1))
  rw [mul_zero] at lim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ lim)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have fin : volume (Metric.closedBall z r) ≠ ⊤ :=
    (isCompact_closedBall ..).measure_lt_top.ne
  have c : IntegrableOn (fun _ => g z) (Metric.closedBall z r) := integrableOn_const fin
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  conv_rhs =>
    rw [← mul_assoc, ← Complex.finrank_real_complex,
      ← Measure.addHaar_real_closedBall volume z hr.le,
      ← smul_eq_mul, id_eq, measure_smul_setAverage _ fin]
  refine le_trans ?_ (setIntegral_mono_set (s := crop z r '' patch)
    ((hg.integrableOn.sub c).norm) (.of_forall fun _ => norm_nonneg _)
    (.of_forall (crop_sub (z := z) hr)))
  refine le_trans ?_ (norm_integral_le_integral_norm (f := fun w => g w - g z))
  rw [integral_sub hg.integrableOn (c.mono_set (crop_sub hr)).integrable,
      integral_crop z hr g, integral_crop z hr (fun _ => g z), ← mul_sub,
      setIntegral_const, smul_eq_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg r)]

lemma crop_lands {z : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 z) :
    ∀ᶠ r in 𝓝[>] 0, MapsTo (crop z r) patch s := by
  obtain ⟨t, ht, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r hr lt
  exact mapsTo_iff_image_subset.mpr
    ((crop_sub hr).trans ((Metric.closedBall_subset_closedBall lt.le).trans h))

lemma ae_crop {g : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hg : LocallyIntegrableOn g s) :
    ∀ᵐ z ∂volume.restrict s, Tendsto (fun r => ∫ w in patch, g (crop z r w)) (𝓝[>] 0)
      (𝓝 (volume.real patch * g z)) := by
  refine MeshCosts.ae_here fun z hz => ?_
  obtain ⟨t, ht, hg⟩ := hg z hz
  rw [hs.nhdsWithin_eq hz] at ht
  refine ⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.mpr ht, ?_⟩
  have m := isOpen_interior.measurableSet (s := interior t)
  filter_upwards [ae_restrict_mem m,
      ae_restrict_of_ae (ae_crop_global ((hg.mono_set interior_subset).integrable_indicator m))]
    with y hy lim
  rw [indicator_of_mem hy] at lim
  refine lim.congr' ((crop_lands (isOpen_interior.mem_nhds hy)).mono fun r hr =>
    setIntegral_congr_fun measurableSet_patch (fun _ hw => indicator_of_mem (hr hw) _))

/-! ## Target zoom and sampling -/

namespace Focus

def r (n : ℕ) : ℝ := 1 / (n + 1)

lemma pos (n : ℕ) : 0 < r n := by unfold r; positivity

lemma tends : Tendsto r atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall pos⟩

universe v
variable (X : Type v) [MetricSpace X]

abbrev At (n) := Zoom (r n)⁻¹ X
variable {X}

scoped instance (n : ℕ) : Fact (0 < (r n)⁻¹) := ⟨inv_pos.mpr (pos n)⟩

def sample (z : ℂ) (g : ℂ → X) (i : X → X) (n : ℕ) : ℂ → At X n :=
  Zoom.mk ∘ i ∘ g ∘ crop z (r n)

def form (B : Form X) (n : ℕ) : Form (At X n) :=
  MeshCosts.drawn B Zoom.val (r n)⁻¹

variable {B : Form X} {s : Set ℂ} {g : ℂ → X}

lemma sample_lip (hs : IsOpen s) (hg : LocallyLipschitzOn s g) {z : ℂ} (hz : z ∈ s)
    {i : X → X} (hi : Isometry i) :
    ∃ K, ∀ᶠ n in atTop, LipschitzOnWith K (sample z g i n) patch := by
  obtain ⟨K, t, ht, lip⟩ := hg hz
  rw [hs.nhdsWithin_eq hz] at ht
  refine ⟨K, ?_⟩
  filter_upwards [tends.eventually (crop_lands ht)] with n hn
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  change (r n)⁻¹ * dist (i _) (i _) ≤ _
  rw [hi.dist_eq, inv_mul_le_iff₀ (pos n)]
  refine (lip.dist_le_mul _ (hn hx) _ (hn hy)).trans ?_
  rw [crop, crop, dist_add_left, dist_smul₀, Real.norm_of_nonneg (pos n).le, mul_left_comm]

lemma beta_total (hs : IsOpen s) (hg : LocallyLipschitzOn s g) (hB : B.Local)
    {i : X → X} (hm : B.MapsTo B i)
    (z : ℂ) (hz : z ∈ s) :
    ∀ᶠ n in atTop,
      (∫ w in patch, B.beta g (crop z (r n) w)) =
        (form B n).total (sample z g i n) patch := by
  filter_upwards [tends.eventually (crop_lands (hs.mem_nhds hz))] with n hn
  have m : MapsTo (crop z (r n)) (interior patch) s := hn.mono_left interior_subset
  have d : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (crop z (r n)) (interior patch) := by
    unfold crop
    fun_prop
  have p := pos n
  apply integral_congr_ae
  rw [Measure.restrict_congr_set interior_ae_patch.symm]
  filter_upwards [hm isOpen_interior (MeshCosts.loc_comp isOpen_interior hs m d hg (eqOn_refl ..)),
    hB.natural isOpen_interior hs m d
      (fun w _ => by rw [(diff_crop ..).fderiv, det_crop]; positivity)
      hg (eqOn_refl ..)] with w h1 h2
  change _ = (r n)⁻¹ ^ 2 * B.beta (i ∘ g ∘ crop z (r n)) w
  rw [h1, h2, (diff_crop ..).fderiv, det_crop]
  field_simp

lemma dir_total
    {i : X → X} (hi : Isometry i) (g : ℂ → X) (z : ℂ) (n : ℕ) :
    (∫ w in patch, dirichlet 1 g (crop z (r n) w)) =
      energy 1 (sample z g i n) patch := by
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  have p := pos n
  have h : dirichlet 1 (sample z g i n) w =
      (r n)⁻¹ ^ 2 * dirichlet 1 (g ∘ crop z (r n)) w :=
    dirichlet_scale (.of_forall fun _ => by
      change (r n)⁻¹ * dist (i _) (i _) = _
      rw [hi.dist_eq])
  have hc : ContDiffAt ℝ 1 (crop z (r n)) w := by unfold crop; fun_prop
  rw [h, dirichlet_comp (g' := 1) hc
      (by rw [(diff_crop ..).fderiv, det_crop]; positivity) p ?_,
    (diff_crop ..).fderiv, det_crop, abs_sq]
  · field_simp
  · intro v
    rw [(diff_crop ..).fderiv]
    change ‖r n • v‖ = r n * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg p.le]

lemma diffs [Space X]
    (hs : IsOpen s) (hg : LocallyLipschitzOn s g) (hB : B.Local) :
    ∀ᵐ z ∂volume.restrict s, ∀ i : X → X, Isometry i → B.MapsTo B i →
      Tendsto (fun n => energy 1 (sample z g i n) patch) atTop
        (𝓝 (volume.real patch * dirichlet 1 g z)) ∧
      Tendsto (fun n => (form B n).total (sample z g i n) patch) atTop
        (𝓝 (volume.real patch * B.beta g z)) := by
  have d := locallyIntegrableOn_dirichlet_one_open hs hg
  have b : LocallyIntegrableOn (B.beta g) s := by
    refine (locallyIntegrableOn_iff hs.isLocallyClosed).mpr fun _ h k =>
      (((locallyIntegrableOn_iff hs.isLocallyClosed).mp
        (locallyIntegrableOn_mapJac_open hs hg)) _ h k).integrable.mono'
        ((hB.aemeasurable hs hg).mono_set h).aestronglyMeasurable ?_
    simp only [Real.norm_eq_abs]
    exact ae_mono (Measure.restrict_mono h le_rfl) (hB.le hs hg)
  filter_upwards [ae_restrict_mem hs.measurableSet, ae_crop hs d, ae_crop hs b]
    with z hz hd hb i hi m
  exact ⟨(hd.comp tends).congr (dir_total hi g z),
    (hb.comp tends).congr' (beta_total hs hg hB m z hz)⟩

def act (i : X → X) (n : ℕ) : At X n → At X n := Zoom.mk ∘ i ∘ Zoom.val

lemma act_iso {i : X → X} (hi : Isometry i) (n : ℕ) : Isometry (act i n) :=
  Isometry.of_dist_eq fun _ _ =>
    congrArg ((r n)⁻¹ * ·) (hi.dist_eq _ _)

variable [Space X] [WSpace X] [CompleteSpace X] [DiskSpace X] [PureSpace X]

-- As in MeshGluing.Loupe
lemma pure [Spring.{v,v}] (n : ℕ) : PureSpace (At X n) :=
  Spring.pure Zoom.wMap_val (pos n) fun _ _ =>
    (mul_inv_cancel_left₀ (pos n).ne' _).symm

lemma melt [Nonempty X] [Spring.{v,v}] [MeshCosts.DilationBounds.{v,v}]
    (hB : B.Valid) (n : ℕ) :
    MeshCosts.Melts B Zoom.val (r n)⁻¹ (form B n) := by
  have : PureSpace (At X n) := pure n
  exact MeshCosts.DilationBounds.melt Zoom.wMap_val (inv_pos.mpr (pos n)) (fun _ _ => rfl) hB

end Focus
end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
