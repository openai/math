module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DifferentialRules
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Metric differentiation

Locally Lipschitz maps from open sets in finite-dimensional normed
spaces to metric spaces have a metric differential almost everywhere,
in the two-point sense of `HasMDAt`. We deduce this from real-valued
Rademacher and Lebesgue differentiation as follows:

* Represent distances locally as the supremum of increments for a countable
  family of scalar projections (distance functions), all uniformly Lipschitz.
* Take as candidate for the speed the supremum of the directional
  derivatives of the projections. By Rademacher all the projections
  are differentiable a.e.; then clearly our speed is a lower bound on
  the liminf of rescaled distances.
* The reverse inequality requires some uniformity over the family.
  Thicken the segment being tested into a tube, i.e., replace the projections
  by their ball averages at a radius that zooms in with scale. The error
  this induces is controlled by our Lipschitz bound. Now directional
  derivatives are bounded by averages of our speed on balls, and those
  averages tend to the speed at our point by Lebesgue differentiation.
  Since we need this for multiple directions simultaneously we also
  approximate directions from a countable dense set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open MeasureTheory Filter Set Metric
open scoped Topology NNReal

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {K : ℝ≥0}

namespace MetricVelocity

variable (μ : Measure E)

/-- A closed-ball average. -/
def soup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (δ : ℝ) (H : E → V) (x : E) :=
  ⨍ y in closedBall x δ, H y ∂μ

omit [NormedSpace ℝ E] [BorelSpace E] in
theorem soup_mono {μ : Measure E} {δ : ℝ} {H G : E → ℝ} {x : E}
    (hH : IntegrableOn H (closedBall x δ) μ)
    (hG : IntegrableOn G (closedBall x δ) μ)
    (h : H ≤ᵐ[μ.restrict (closedBall x δ)] G) :
    soup μ δ H x ≤ soup μ δ G x := by
  simp only [soup, setAverage_eq, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hH hG h) (by positivity)

variable [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] in
theorem soup_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (δ : ℝ) (H : E → V) (x a : E) :
    soup μ δ H (x + a) = soup μ δ (fun y => H (y + a)) x := by
  have hm := measurePreserving_add_right μ a
  have he : MeasurableEmbedding (fun y => y + a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  have hb : closedBall x δ = (· + a) ⁻¹' closedBall (x + a) δ := by ext; simp
  simp only [soup, setAverage_eq]
  rw [hb, hm.measureReal_preimage measurableSet_closedBall.nullMeasurableSet,
    hm.setIntegral_preimage_emb he]

variable [FiniteDimensional ℝ E] {H : E → ℝ}

theorem soup_sub_bound {δ : ℝ} (hδ : 0 < δ) (h : LipschitzWith K H) (x : E) :
    |soup μ δ H x - H x| ≤ K * δ := by
  have hp := (measure_closedBall_pos μ x hδ).ne'
  have hf := (isCompact_closedBall x δ).measure_ne_top (μ := μ)
  have hi := h.continuous.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall x δ)
  have hy : ∀ y ∈ closedBall x δ, |H y - H x| ≤ K * δ := fun y hy =>
    (h.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy K.coe_nonneg)
  apply abs_le.mpr
  constructor
  · obtain ⟨y, hy', hy''⟩ := exists_le_setAverage hp hf hi
    exact ((abs_le.mp (hy y hy')).1).trans (tsub_le_tsub_right hy'' _)
  · obtain ⟨y, hy', hy''⟩ := exists_setAverage_le hp hf hi
    exact (tsub_le_tsub_right hy'' _).trans (abs_le.mp (hy y hy')).2

theorem soup_hasFDerivAt (δ : ℝ) (h : LipschitzWith K H) (x : E) :
    IntegrableOn (fderiv ℝ H) (closedBall x δ) μ ∧
      HasFDerivAt (soup μ δ H) (soup μ δ (fderiv ℝ H) x) x := by
  let F (a y : E) := H (y + a)
  have hc (a : E) : Continuous (F a) := h.continuous.comp (continuous_id'.add_const a)
  obtain ⟨hi, hd⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip
    (𝕜 := ℝ) (F := F) (x₀ := 0) (bound := fun _ => (K : ℝ)) univ_mem
    (.of_forall fun a => (hc a).aestronglyMeasurable)
    ((hc 0).continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall x δ))
    (measurable_fderiv ℝ H).aestronglyMeasurable
    (.of_forall fun y => by
      apply LipschitzWith.lipschitzOnWith
      simpa [F, Function.comp_def] using h.comp (isometry_add_left y).lipschitzWith)
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    (ae_restrict_of_ae (by
      filter_upwards [h.ae_differentiableAt (μ := μ)] with y hy
      simpa only [F, hasFDerivAt_comp_add_left, add_zero] using hy.hasFDerivAt))
  have h0 : HasFDerivAt (fun a => soup μ δ H (x + a)) (soup μ δ (fderiv ℝ H) x) 0 := by
    simp only [soup_add]
    simp only [soup, setAverage_eq]
    exact hd.const_smul (μ.real (closedBall x δ))⁻¹
  rw [hasFDerivAt_comp_add_left, add_zero] at h0
  exact ⟨hi, h0⟩

theorem soup_line (δ : ℝ) (h : LipschitzWith K H) (x w : E) (t : ℝ) :
    HasDerivAt (fun s => soup μ δ H (x + s • w))
      (soup μ δ (fun y => fderiv ℝ H y w) (x + t • w)) t := by
  obtain ⟨hi, hd⟩ := soup_hasFDerivAt μ δ h (x + t • w)
  have he : soup μ δ (fun y => fderiv ℝ H y w) (x + t • w) =
      soup μ δ (fderiv ℝ H) (x + t • w) w := by
    simp only [soup, setAverage_eq, smul_apply,
      ContinuousLinearMap.integral_apply hi]
  rw [he]
  apply HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => x + s • w) t hd
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x

/-- ArithmeticOrbits value inequality with thickening radius `δ`. -/
theorem soup_step (h : LipschitzWith K H) (x w : E) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ t ∈ Ioo 0 r,
      H (x + r • w) - H x ≤
        soup μ δ (fun y => fderiv ℝ H y w) (x + t • w) * r + 2 * K * δ := by
  have hd := soup_line μ δ h x w
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ hr
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  refine ⟨t, ht, ?_⟩
  rw [sub_zero, zero_smul, add_zero, eq_div_iff hr.ne'] at he
  rw [he]
  linarith only [(abs_le.mp (soup_sub_bound μ hδ h x)).2,
    (abs_le.mp (soup_sub_bound μ hδ h (x + r • w))).1]

/-- Uniform formulation for moving closed balls. -/
theorem ae_eventually_soup {μ : Measure E} [μ.IsAddHaarMeasure]
    (hh : LocallyIntegrable H μ) :
    ∀ᵐ x ∂μ, ∀ (A : ℝ) {s}, s ∈ 𝓝 (H x) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ y, dist x y ≤ A * r → soup μ r H y ∈ s := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
    IsUnifLocDoublingMeasure.ae_tendsto_average μ hh (n : ℝ))] with x hx
  intro A s hs
  obtain ⟨n, hn⟩ := exists_nat_ge A
  let B := {a : ℝ × E // dist x a.2 ≤ n * a.1}
  have hm := hx n (fun b : B => b.val.2) (fun b => b.val.1) tendsto_comap
    (.of_forall fun b => b.property)
  filter_upwards [eventually_comap.mp (hm.eventually_mem hs), self_mem_nhdsWithin] with
    r hr (hr' : 0 < r) y hy
  exact hr (⟨(r, y), hy.trans (by gcongr)⟩ : B) rfl

end MetricVelocity

namespace MetricVelocity

variable {X : Type*} [PseudoMetricSpace X] {f : E → X} {s : Set E}

/-- Countably many projections, uniformly Lipschitz, determining distances on `s`. -/
structure Probes (K : ℝ≥0) (f : E → X) (s : Set E) where
  H : ℕ → E → ℝ
  lip (n) : LipschitzWith K (H n)
  determines : ∀ x ∈ s, ∀ y ∈ s, ∀ b : ℝ,
    dist (f x) (f y) ≤ b ↔ ∀ n, H n x - H n y ≤ b

namespace Probes

variable (P : Probes K f s)

/-- Candidate speed. -/
def speed (x u : E) : ℝ :=
  ⨆ n, fderiv ℝ (P.H n) x u

omit [MeasurableSpace E] [BorelSpace E] in
theorem le_speed (n : ℕ) (x u : E) : fderiv ℝ (P.H n) x u ≤ P.speed x u :=
  le_ciSup (f := fun m => fderiv ℝ (P.H m) x u) (by
    refine ⟨K * ‖u‖, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (le_abs_self _).trans ((fderiv _ _ _).le_of_opNorm_le
      (norm_fderiv_le_of_lipschitz ℝ (P.lip m)) u)) n

omit [MeasurableSpace E] [BorelSpace E] in
theorem speed_zero (x : E) : P.speed x 0 = 0 := by simp [speed]

omit [MeasurableSpace E] [BorelSpace E] in
theorem lipschitz_speed (x : E) : LipschitzWith K (P.speed x) := by
  refine .of_le_add_mul _ fun u v => ciSup_le fun m => ?_
  rw [dist_eq_norm]
  calc
    _ ≤ fderiv ℝ (P.H m) x v + K * ‖u - v‖ := by
      rw [← sub_le_iff_le_add', ← map_sub]
      exact (le_abs_self _).trans ((fderiv _ _ _).le_of_opNorm_le
        (norm_fderiv_le_of_lipschitz ℝ (P.lip m)) _)
    _ ≤ _ := by gcongr; exact P.le_speed m x v

theorem measurable_speed (u : E) : Measurable (fun x => P.speed x u) :=
  .iSup fun n => (ContinuousLinearMap.apply ℝ ℝ u).continuous.measurable.comp
    (measurable_fderiv ℝ (P.H n))

variable [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem integrable_speed (u : E) : LocallyIntegrable (fun x => P.speed x u) μ := by
  apply (locallyIntegrable_const (K * ‖u‖)).mono (P.measurable_speed u).aestronglyMeasurable
  exact .of_forall fun x => le_trans (by
      simpa only [speed_zero, dist_zero_right] using (P.lipschitz_speed x).dist_le_mul u 0)
    (le_abs_self _)

/-- An explicit upper bound at one scale `r`. We will take `w` close to
`u - v`, from a countable dense set; then the soup hypothesis follows
from a differentiation theorem. -/
theorem upper {r c b : ℝ} (hr : 0 < r) (hc : 0 < c) (x u v w : E)
    (hu : x + r • u ∈ s) (hv : x + r • v ∈ s)
    (hb : ∀ y, dist x y ≤ (‖v‖ + ‖w‖) * r →
      soup μ (c * r) (fun z => P.speed z w) y ≤ b) :
    dist (f (x + r • u)) (f (x + r • v)) / r ≤
      b + 2 * K * c + K * ‖u - v - w‖ := by
  rw [div_le_iff₀ hr, P.determines _ hu _ hv]
  intro n
  let a := x + r • v
  obtain ⟨t, ht, ht'⟩ := soup_step μ (P.lip n) a w (mul_pos hc hr) hr
  have hdist : dist x (a + t • w) ≤ (‖v‖ + ‖w‖) * r := by
    apply (dist_triangle _ a _).trans
    dsimp [a]
    rw [dist_comm (x + _), dist_comm x,
      dist_self_add_left, dist_self_add_left, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg ht.1.le, mul_comm _ r, mul_add]
    gcongr
    exact ht.2.le
  have hm := soup_mono
    (Integrable.apply_continuousLinearMap
      (soup_hasFDerivAt μ (c * r) (P.lip n) (a + t • w)).1 w)
    ((P.integrable_speed μ w).integrableOn_isCompact (isCompact_closedBall _ _))
    (.of_forall fun z => P.le_speed n z w)
  calc
    _ = (P.H n (a + r • w) - P.H n a) + (P.H n (x + r • u) - P.H n (a + r • w)) := by
      dsimp [a]; ring
    _ ≤ (b * r + 2 * K * (c * r)) + K * (r * ‖u - v - w‖) := by
      apply add_le_add
      · refine ht'.trans ?_
        gcongr
        exact hm.trans (hb _ hdist)
      · apply (le_abs_self _).trans
        refine ((P.lip n).dist_le_mul _ _).trans ?_
        dsimp [a]
        rw [add_assoc, dist_add_left, dist_eq_norm, ← sub_sub, ← smul_sub,
          ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    _ = _ := by ring

theorem ae_hasMDAt :
    ∀ᵐ x ∂μ, s ∈ 𝓝 x → HasMDAt f (P.speed x) x := by
  let d := TopologicalSpace.denseSeq E
  filter_upwards [ae_all_iff.mpr (fun n => (P.lip n).ae_differentiableAt (μ := μ)),
    ae_all_iff.mpr (fun n => ae_eventually_soup (P.integrable_speed μ (d n)))]
    with x hdiff hsoup
  intro hs
  refine HasMDAt.of_tendsto ?_
  intro α L r u v a b hr hu hv
  have hpos : ∀ᶠ i in L, 0 < r i := hr.eventually self_mem_nhdsWithin
  have ev {g : α → E} {z : E} (hg : Tendsto g L (𝓝 z)) :
      ∀ᶠ i in L, x + r i • g i ∈ s := by
    have := ((hr.mono_right nhdsWithin_le_nhds).smul hg).const_add x
    rw [zero_smul, add_zero] at this
    exact this.eventually_mem hs
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨n, hn⟩ : ∃ n, l < fderiv ℝ (P.H n) x (a - b) := by
      by_contra! hh
      exact hl.not_ge (ciSup_le hh)
    rw [map_sub] at hn
    have hd := (hdiff n).hasFDerivAt
    filter_upwards [((HasMDAt.slope hd hr hu).sub
      (HasMDAt.slope hd hr hv)).eventually (lt_mem_nhds hn), hpos, ev hu, ev hv] with
      i hi hr' hu' hv'
    apply lt_of_lt_of_le hi
    rw [← smul_sub, sub_sub_sub_cancel_right, smul_eq_mul, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((P.determines _ hu' _ hv' _).mp le_rfl n) hr'.le
  · intro l hl
    have hc : ∃ c : ℝ, 0 < c ∧ P.speed x (a - b) + c + 2 * K * c < l := by
      have h : Continuous (fun c : ℝ => P.speed x (a - b) + c + 2 * K * c) := by fun_prop
      have := (h.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
        (gt_mem_nhds (show P.speed x (a - b) + 0 + 2 * K * 0 < l by simpa using hl))
      exact (eventually_mem_nhdsWithin.and this).exists
    obtain ⟨c, hc, hc'⟩ := hc
    have hcont : Continuous
        (fun w => P.speed x w + c + 2 * K * c + K * ‖a - b - w‖) := by
      have := (P.lipschitz_speed x).continuous
      fun_prop
    obtain ⟨n, hn⟩ := TopologicalSpace.denseRange_denseSeq E |>.exists_mem_open
      (isOpen_lt hcont (continuous_const (y := l)))
      ⟨a - b, by simpa using hc'⟩
    let w := d n
    let B := P.speed x w + c
    let A := (‖b‖ + 1 + ‖w‖) / c
    have hw : B + 2 * K * c + K * ‖a - b - w‖ < l := hn
    have ht : Tendsto (fun i => c * r i) L (𝓝[>] 0) :=
      (tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero hc).ge).comp hr
    filter_upwards [hpos, ev hu, ev hv, hv.norm.eventually (gt_mem_nhds (lt_add_one _)),
      ht.eventually (hsoup n A (ge_mem_nhds (show P.speed x w < B from lt_add_of_pos_right _ hc))),
      ((((hu.sub hv).sub_const w).norm.const_mul _).const_add _).eventually (gt_mem_nhds hw)]
      with i hr' hu' hv' hv'' hb hlt
    refine (P.upper μ hr' hc x _ _ w (b := B) hu' hv' ?_).trans_lt hlt
    intro y hy
    apply hb
    dsimp only [A]
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
    refine hy.trans ?_
    gcongr

end Probes

open TopologicalSpace

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Probes can be taken to be Lipschitz extensions of distance functions. -/
theorem probes_of_lipschitzOnWith (hf : LipschitzOnWith K f s) (hs : s.Nonempty) :
    ∃ (P : Probes K f s) (z : ℕ → s),
      ∀ n, EqOn (fun x => dist (f x) (f (z n))) (P.H n) s := by
  have : Nonempty s := hs.to_subtype
  let z := denseSeq s
  have hl (n : ℕ) : LipschitzOnWith K (fun x => dist (f x) (f (z n))) s := by
    apply LipschitzOnWith.of_dist_le_mul
    exact fun x hx y hy => (abs_dist_sub_le _ _ _).trans (hf.dist_le_mul _ hx _ hy)
  choose H hH hEq using fun n => (hl n).extend_real
  refine ⟨⟨H, hH, ?_⟩, z, hEq⟩
  intro x hx y hy b
  simp only [← hEq _ hx, ← hEq _ hy]
  constructor
  · exact fun h n => (le_abs_self _).trans ((abs_dist_sub_le _ _ _).trans h)
  · intro h
    have hc : Continuous (fun u : s => f u) := hf.continuousOn.domRestrict
    have hh : ∀ u : s, dist (f x) (f u) - dist (f y) (f u) ≤ b := fun u =>
      (denseRange_denseSeq s).induction_on u
        (isClosed_le ((continuous_const.dist hc).sub (continuous_const.dist hc)) continuous_const)
        h
    simpa only [dist_self, sub_zero] using hh ⟨y, hy⟩

/-- Localize an a.e. statement for Lipschitz maps, by second countability. -/
theorem localize {μ : Measure E} {p : E → Prop} (hs : s =ᵐ[μ] interior s)
    (hf : LocallyLipschitzOn s f)
    (h : ∀ t : Set E, t.Nonempty → IsOpen t →
      ∀ C, LipschitzOnWith C f t → ∀ᵐ x ∂μ, x ∈ t → p x) :
    ∀ᵐ x ∂μ.restrict s, p x := by
  rw [Measure.restrict_congr_set hs, ae_restrict_iff' isOpen_interior.measurableSet]
  let B := {t ∈ countableBasis E | ∃ C, LipschitzOnWith C f t}
  have hc : B.Countable := (countable_countableBasis E).mono (sep_subset _ _)
  have hb := isBasis_countableBasis E
  have hp : ∀ᵐ x ∂μ, ∀ t ∈ B, x ∈ t → p x := by
    rw [ae_ball_iff hc]
    rintro t ⟨ht, C, hC⟩
    exact h t (nonempty_of_mem_countableBasis ht) (hb.isOpen ht) C hC
  filter_upwards [hp] with x hx hxs
  obtain ⟨C, t, ht, hf⟩ := hf (interior_subset hxs)
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hxs)] at ht
  obtain ⟨v, hv, hxv, hvt⟩ := hb.mem_nhds_iff.mp ht
  exact hx v ⟨hv, C, hf.mono hvt⟩ hxv

end MetricVelocity

variable [FiniteDimensional ℝ E] {s : Set E} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Metric differentiation, two-point version. -/
theorem ae_exists_hasMDAt {X : Type*} [PseudoMetricSpace X] {f : E → X}
    (hs : s =ᵐ[μ] interior s) (hf : LocallyLipschitzOn s f) :
    ∀ᵐ x ∂μ.restrict s, ∃ p : Seminorm ℝ E, HasMDAt f p x := by
  refine MetricVelocity.localize hs hf ?_
  intro t hne ht _ hf
  obtain ⟨P, -⟩ := MetricVelocity.probes_of_lipschitzOnWith hf hne
  filter_upwards [P.ae_hasMDAt μ] with x hx hx'
  have h := hx (ht.mem_nhds hx')
  exact ⟨h.seminorm, h⟩

/-- Also record the corresponding Rademacher wrapper. -/
theorem MetricVelocity.ae_differentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} (hs : s =ᵐ[μ] interior s)
    (hf : LocallyLipschitzOn s f) :
    ∀ᵐ x ∂μ.restrict s, DifferentiableAt ℝ f x := by
  refine MetricVelocity.localize hs hf ?_
  intro t _ ht _ hf
  filter_upwards [hf.ae_differentiableWithinAt_of_mem] with x hx hx'
  exact (hx hx').differentiableAt (ht.mem_nhds hx')

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
