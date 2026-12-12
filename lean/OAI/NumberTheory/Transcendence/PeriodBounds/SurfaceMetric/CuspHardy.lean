module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DensityDescent
import all OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.LogAnnuli
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy
import all OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

-- WeakCalculus.speed_le is private; used with the strip change of variables.

-- CompactificationBoundary.annulus

/-!
# Hardy estimate on a cusp

Toward §F.14 of the *Arithmetic estimates* draft. We use a boundary version. This also
gives the familiar exponential area decay.

We use the virial identity on finite annuli a ≤ x ≤ b in log-radius.
For scalar u on the cusp, on each ray the derivative of
u² / (-x) controls u² / (2x²) up to the radial energy;
we can discard the inner boundary term and use a given sup bound on
the outer boundary. No sharp constants needed.

Using especially the prior work on annulus estimates (`CompactificationBoundary`) and
Fubini and energy in log-radial coordinates (`WeakCalculus`). Related
prior: virial in Arcs Gap.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TailMetricEstimates

open Metric Set Filter MeasureTheory SurfaceEnergy WeakCalculus
open scoped ENNReal Real

/-! ### Virial on a ray -/

variable {a b : ℝ}

lemma ray {v F E : ℝ → ℝ} {L : ℝ} (hab : a ≤ b) (hb : b < 0)
    (ha : AbsolutelyContinuousOnInterval v a b)
    (hF : IntegrableOn F (Ioc a b)) (hE : IntegrableOn E (Ioc a b))
    (h : ∀ᵐ x ∂volume.restrict (Ioc a b), F x ≤ 4 * (v x / x) ^ 2 ∧
      ∃ d, HasDerivAt v d x ∧ d ^ 2 ≤ 2 * E x)
    (hl : v b ^ 2 ≤ L) :
    (∫ x in Ioc a b, F x) ≤ 32 * (∫ x in Ioc a b, E x) + 8 * L / -b := by
  let w := fun x => (v x * v x) * (-x)⁻¹
  have wa : AbsolutelyContinuousOnInterval w a b := by
    refine (ha.mul ha).mul (ContDiffOn.absolutelyContinuousOnInterval
      (contDiffOn_id.neg.inv ?_))
    exact fun _ hx => (neg_pos.mpr (((uIcc_of_le hab).le hx).2.trans_lt hb)).ne'
  have hw : (∫ x in Ioc a b, deriv w x) ≤ L / -b := by
    rw [← intervalIntegral.integral_of_le hab, wa.integral_deriv_eq_sub]
    apply sub_le_iff_le_add.mpr
    apply le_add_of_le_of_nonneg
    · simpa [w, ← sq, div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right hl (inv_nonneg.mpr (neg_nonneg.mpr hb.le))
    · exact mul_nonneg (mul_self_nonneg _) (inv_nonneg.mpr (neg_nonneg.mpr (hab.trans hb.le)))
  have intw := wa.intervalIntegrable_deriv.1
  refine le_trans (b := ∫ x in Ioc a b, 32 * E x + 8 * deriv w x) ?_ ?_
  · apply integral_mono_ae hF ((hE.const_mul _).add (intw.const_mul _))
    filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with x hx hx'
    rcases hx with ⟨le,d,hd,e⟩
    have der := ((hd.mul hd).mul ((hasDerivAt_id' x).neg.inv
      (neg_ne_zero.mpr (hx'.2.trans_lt hb).ne))).deriv
    rw [Pi.add_apply, show deriv w x = _ from der]
    simp only [Pi.neg_apply, Pi.inv_apply, Pi.mul_apply, neg_sq, inv_neg]
    linear_combination le + 16 * e + 4 * sq_nonneg (v x / x - 2*d)
  · rw [integral_add (hE.const_mul _) (intw.const_mul _), integral_const_mul,
      integral_const_mul, mul_div_assoc]
    gcongr

open CoverCompactification

lemma sub (hb : b < 0) : band 0 a b ⊆ rond := by
  intro z hz
  exact ⟨hz.2.trans_lt (Real.exp_lt_one_iff.mpr hb),
    dist_pos.mp ((Real.exp_pos _).trans hz.1)⟩

lemma roll_mem (t : ℝ) {x : ℝ} (hx : x < 0) : roll 0 (x,t) ∈ rond := by
  rw [rond, Set.mem_sdiff, mem_ball, mem_singleton_iff, ← ne_eq, ← dist_pos, roll_dist]
  exact ⟨Real.exp_lt_one_iff.mpr hx, Real.exp_pos _⟩

section
variable {u : ℂ → ℝ}

lemma abs_ray (hab : a ≤ b) (hb : b < 0)
    (hu : LocallyLipschitzOn rond u) (t : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => u (roll 0 (x,t))) a b := by
  let p x := roll 0 (x,t)
  have sub : p '' uIcc a b ⊆ rond := image_subset_iff.mpr fun x hx =>
    roll_mem t (((uIcc_of_le hab).le hx).2.trans_lt hb)
  have hc : ContDiff ℝ 1 p := (roll_smooth.of_le (by simp)).comp (by fun_prop)
  obtain ⟨_,hl⟩ := hc.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := a) (b := b))
  obtain ⟨_,hu⟩ := (hu.mono sub).exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image hc.continuous)
  exact (hu.comp hl (mapsTo_image _ _)).absolutelyContinuousOnInterval

lemma annulus (hab : a ≤ b) (hb : b < 0)
    (hu : LocallyLipschitzOn rond u)
    {F : ℂ → ℝ}
    (hF : IntegrableOn F (band 0 a b))
    (hE : IntegrableOn (dirichlet 1 u) (band 0 a b))
    (hw : ∀ z ∈ rond,
      ‖z‖ ^ 2 * F z ≤ 4 * (u z / Real.log ‖z‖) ^ 2)
    {L : ℝ} (hl : ∀ z ∈ sphere (0 : ℂ) (Real.exp b), u z ^ 2 ≤ L) :
    (∫ z in band 0 a b, F z) ≤
      32 * (∫ z in band 0 a b, dirichlet 1 u z) + 16 * π / -b * L := by
  have hd : ∀ᵐ p ∂volume.restrict (strip a b), DifferentiableAt ℝ u (roll 0 p) :=
    band_ae ((Rough.lip (isOpen_ball.sdiff isClosed_singleton) hu).mono (sub hb)).diff
  rw [band_integrable, IntegrableOn] at hF hE
  rw [band_integral, band_integral]
  rw [strip_measure] at hd hF hE ⊢
  let μ := volume.restrict (Ioc (-π) π)
  have e : (∫ _t, 8 * L / -b ∂μ) = 16 * π / -b * L := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
    ring
  rw [integral_prod_symm _ hF, integral_prod_symm _ hE, ← integral_const_mul, ← e,
    ← integral_add (hE.integral_prod_right.const_mul _) (integrable_const _)]
  apply integral_mono_ae hF.integral_prod_right
    ((hE.integral_prod_right.const_mul _).add (integrable_const _))
  filter_upwards [hF.prod_left_ae, hE.prod_left_ae, ae_snd_fst hd] with t hf he hd
  refine ray hab hb (abs_ray hab hb hu t) hf he ?_ (hl _ (roll_dist (b,t)))
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioc] with x hx hx'
  refine ⟨?_,_,hx.hasFDerivAt.comp_hasDerivAt x (deriv_roll_s 0 t x), ?_⟩
  · have := hw _ (roll_mem t (hx'.2.trans_lt hb))
    rw [← dist_zero_right, roll_dist, Real.log_exp] at this
    exact this
  · apply (speed_le (by simp [Complex.norm_exp])).trans_eq
    unfold rolled ink
    rw [dirichlet_real_one hx]
    ring
end

/-! ### Transport to the surface -/

variable [Hull] [Keel] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  {p : Kind.hyp.Plane → S} {g : ConformalMetric S}

-- Expose the annulus bound used inside CompactificationBoundary.disk_bound (the 6-line
-- specialization to D*, repeated here).
public lemma upper (hp : Model .hyp p) (hg : Fits .hyp p g)
    (c : Tile S) (hs : c.source = ball 0 1 \ {0}) {z : ℂ} (hz : z ∈ c.source) :
    g.stretch c z * ‖z‖ * (-Real.log ‖z‖) ≤ 2 := by
  simpa only [sub_zero] using CompactificationBoundary.annulus hp hg c 0 z ((hs.le hz).2)
    (b := -Real.log ‖z‖) (fun w ne hw => by
      have ge : 1 ≤ ‖w‖ := le_of_not_gt fun h =>
        hw (hs.ge ⟨mem_ball_zero_iff.mpr h, ne⟩)
      rw [sub_zero, sub_zero]
      exact le_trans (by linarith only [Real.log_nonneg ge]) (neg_le_abs _)) hz

variable [MeasurableSpace S] [BorelSpace S]

public structure Test (g : ConformalMetric S) (u V : S → ℝ) (μ : Measure S) : Prop where
  lip : Lip u
  finite : IsFiniteMeasure μ
  has : HasPaste (dirichlet 1) id u μ
  meas (c : Tile S) :
    AEMeasurable (dirichlet 1 (u ∘ c)) (volume.restrict c.source)
  cont : Continuous V
  int : Integrable V g.area
  range (x : S) : V x ∈ Icc 0 (u x ^ 2)

variable {u V : S → ℝ} {μ : Measure S}

lemma budget (hp : Model .hyp p) (hg : Fits .hyp p g)
    (c : Tile S) (hs : c.source = rond) (hab : a ≤ b) (hb : b < 0)
    (h : Test g u V μ)
    {L : ℝ} (hl : ∀ z ∈ sphere (0 : ℂ) (Real.exp b), u (c z) ^ 2 ≤ L) :
    (∫ x in c '' (band 0 a b), V x ∂g.area) ≤ 32 * μ.real univ + 16 * π / -b * L := by
  have := h.finite
  set s := band 0 a b
  have i : s ⊆ c.source := (sub hb).trans hs.ge
  let F z := g.stretch c z ^ 2 * V (c z)
  let E := dirichlet 1 (u ∘ c)
  have mF : AEStronglyMeasurable F (volume.restrict s) :=
    ((((g.smooth c).continuousOn.pow 2).mul
      (h.cont.comp_continuousOn c.continuousOn)).mono i).aestronglyMeasurable band_ms
  have mE : AEStronglyMeasurable E (volume.restrict s) :=
    ((h.meas c).mono_set i).aestronglyMeasurable
  have ev : 0 ≤ᵐ[g.area.restrict (c '' s)] V := Eventually.of_forall fun x => (h.range x).1
  have ef : 0 ≤ᵐ[volume.restrict s] F := Eventually.of_forall fun z =>
    mul_nonneg (sq_nonneg _) (h.range _).1
  have ee : 0 ≤ᵐ[volume.restrict s] E := Eventually.of_forall (dirichlet_nonneg _ _)
  have F_eq : ENNReal.ofReal (∫ x in c '' s, V x ∂g.area)
      = ∫⁻ z in s, ENNReal.ofReal (F z) := by
    rw [ofReal_integral_eq_lintegral_ofReal h.int.integrableOn ev,
      g.area_lintegral c band_ms i h.cont.aemeasurable.ennreal_ofReal]
    simp only [s, F, ENNReal.ofReal_mul (sq_nonneg _)]
  have E_eq : μ (c '' s) = ∫⁻ z in s, ENNReal.ofReal (E z) :=
    h.has c s i band_ms (c.injOn.mono i)
  have fi : IntegrableOn F s :=
    ⟨mF,(hasFiniteIntegral_iff_ofReal ef).mpr (F_eq ▸ ENNReal.ofReal_lt_top)⟩
  have ei : IntegrableOn E s :=
    ⟨mE,(hasFiniteIntegral_iff_ofReal ee).mpr (E_eq ▸ measure_lt_top _ _)⟩
  have ef' := (integral_eq_lintegral_of_nonneg_ae ef mF).trans (congrArg ENNReal.toReal F_eq.symm)
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae ev)] at ef'
  rw [← ef']
  refine le_trans (annulus hab hb (hs ▸ h.lip c) fi ei ?_ hl) ?_
  swap
  · rw [integral_eq_lintegral_of_nonneg_ae ee mE, ← E_eq]
    gcongr
    exact measureReal_mono (subset_univ _)
  intro z hz
  have ln : Real.log ‖z‖ < 0 :=
    Real.log_neg (norm_pos_iff.mpr hz.2) (mem_ball_zero_iff.mp hz.1)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_ne_zero ln.ne)]
  calc
    _ = (g.stretch c z * ‖z‖ * (-Real.log ‖z‖)) ^ 2 * V (c z) := by unfold F; ring
    _ ≤ (2:ℝ)^2 * u (c z) ^ 2 :=
      mul_le_mul
        (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (g.pos c (hs.ge hz)).le (norm_nonneg _))
          (neg_nonneg.mpr ln.le)) (upper hp hg c hs (hs.ge hz)) _)
        (h.range _).2 (h.range _).1 (sq_nonneg _)
    _ = _ := by norm_num [Function.comp_apply]

lemma tail (hp : Model .hyp p) (hg : Fits .hyp p g)
    (c : Tile S) (hs : c.source = rond) (hb : b < 0)
    (h : Test g u V μ)
    {L : ℝ} (hl : ∀ z ∈ sphere (0 : ℂ) (Real.exp b), u (c z) ^ 2 ≤ L) :
    (∫ x in c '' (closedBall 0 (Real.exp b) \ {0}), V x ∂g.area) ≤
      32 * μ.real univ + 16 * π / -b * L := by
  have s : closedBall (0:ℂ) (Real.exp b) \ {0} = ⋃ t : ℝ, band 0 (-t) b := by
    apply Subset.antisymm
    · intro z hz
      have pos := dist_pos.mpr (show z ≠ 0 from hz.2)
      exact mem_iUnion.mpr ⟨1 - Real.log (dist z 0),
        (Real.lt_log_iff_exp_lt pos).mp (by linarith), hz.1⟩
    · exact iUnion_subset fun t z hz => ⟨hz.2,dist_pos.mp ((Real.exp_pos _).trans hz.1)⟩
  rw [s, image_iUnion]
  refine le_of_tendsto (tendsto_setIntegral_of_monotone
    (fun t => c.measurable_image (Homeomorph.refl S).isLocalHomeomorph band_ms
      ((sub hb).trans hs.ge)) (fun _ _ h => image_mono fun _ hz =>
        ⟨(Real.exp_le_exp.mpr (neg_le_neg h)).trans_lt hz.1,hz.2⟩)
    h.int.integrableOn) ?_
  filter_upwards [eventually_ge_atTop (-b)] with t ht
  exact budget hp hg c hs (neg_le.mp ht) hb h hl

public lemma area_tail (hp : Model .hyp p) (hg : Fits .hyp p g) [IsFiniteMeasure g.area]
    (c : Tile S) (hs : c.source = ball 0 1 \ {0}) (hb : b < 0) :
    g.area.real (c '' (closedBall 0 (Real.exp b) \ {0})) ≤ 16 * π / -b := by
  have tc (c : Tile S) : dirichlet 1 ((fun _ => (1 : ℝ)) ∘ c) = fun _ => 0 :=
    funext (dirichlet_const _ _)
  have t : Test g (fun _ => 1) (fun _ => 1) 0 :=
    { lip := fun _ => (LipschitzWith.const _).locallyLipschitz.locallyLipschitzOn
      finite := inferInstance
      has := fun _ _ _ _ _ => by rw [tc]; simp
      meas := fun _ => by rw [tc]; exact aemeasurable_const
      cont := continuous_const
      int := integrable_const _
      range := by intro; simp }
  simpa using tail hp hg c hs hb t (L := 1) (by simp)

omit [Keel] [Hull] [IsSurface S] [BorelSpace S] in
lemma core [IsFiniteMeasure g.area] (h : Test g u V μ)
    {K : Set S} (hk : MeasurableSet K)
    {N : ℝ} (hn : 0 ≤ N) (hv : ∀ x ∈ K, V x ≤ N) :
    (∫ x in K, V x ∂g.area) ≤ g.area.real univ * N := by
  refine (setIntegral_mono_on h.int.integrableOn (integrable_const N) hk hv).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) hn

/-- Cusp estimate with a chosen sufficiently large core. Contribution of the
square boundary value bound L comes with the arbitrarily small coefficient. -/
public lemma scalar {k : Kind} {p : k.Plane → S} [IsFiniteMeasure g.area]
    (hp : Fleet k p) (hg : Fits k p g) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set S, IsCompact K ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u V μ}, Test g u V μ →
      ∀ {N L : ℝ}, 0 ≤ N → 0 ≤ L → (∀ x ∈ K, V x ≤ N) → (∀ x ∈ K, u x ^ 2 ≤ L) →
        (∫ x, V x ∂g.area) ≤ g.area.real univ * N + ε * L + C * μ.real univ := by
  cases k with
  | flat =>
    have := hp.flat rfl
    refine ⟨_, isCompact_univ, 0, le_rfl, fun {_ _ _} h {_ _} hn hl hv _ => ?_⟩
    rw [zero_mul, add_zero, ← setIntegral_univ]
    exact (core h MeasurableSet.univ hn hv).trans (le_add_of_nonneg_right (by positivity))
  | hyp =>
    obtain ⟨I,_,c,h,cs⟩ := CoverCompactification.ends hp.cap.some
    let := Fintype.ofFinite I
    let n : ℝ := Fintype.card I
    have hn' : 0 ≤ n := Nat.cast_nonneg _
    let b := -(16 * π * (n+1) / ε)
    have hb : b < 0 := neg_lt_zero.mpr (by positivity)
    let t i := c i '' (closedBall 0 (Real.exp b) \ {0})
    have htail : ⋃ i, t i ∈ cocompact S := by
      rw [← h.total, mem_iSup]
      intro i
      refine mem_of_superset ?_ (subset_iUnion t i)
      exact image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds
        (closedBall_mem_nhds _ (Real.exp_pos _))) self_mem_nhdsWithin)
    obtain ⟨K,hk,kt⟩ := mem_cocompact.mp htail
    have hm := hk.measurableSet
    let w := sphere (0:ℂ) (Real.exp b)
    have ws (i) : w ⊆ (c i).source := by
      rw [cs]
      intro z hz
      rw [show w = _ from rfl, mem_sphere] at hz
      exact ⟨hz.trans_lt (Real.exp_lt_one_iff.mpr hb), dist_pos.mp (hz.symm ▸ Real.exp_pos b)⟩
    refine ⟨_,hk.union (isCompact_iUnion fun i => (isCompact_sphere ..).image_of_continuousOn
      ((c i).continuousOn.mono (ws i))),32*n,by positivity,?_⟩
    intro u V μ h N L hn hl hv hu
    have nn (s) : 0 ≤ ∫ x in s, V x ∂g.area := integral_nonneg fun x => (h.range x).1
    have eq (s) : ENNReal.ofReal (∫ x in s, V x ∂g.area) =
        ∫⁻ x in s, ENNReal.ofReal (V x) ∂g.area :=
      ofReal_integral_eq_lintegral_ofReal h.int.integrableOn
        (Eventually.of_forall fun x => (h.range x).1)
    rw [← integral_add_compl hm h.int, add_assoc]
    refine add_le_add (core h hm hn fun _ hx => hv _ (Or.inl hx)) ?_
    calc
      _ ≤ ∑ i, ∫ x in t i, V x ∂g.area := by
        apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => nn _)).mp
        rw [eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => nn _)]
        simp_rw [eq]
        simpa only [tsum_fintype] using (lintegral_mono_set kt).trans (lintegral_iUnion_le t _)
      _ ≤ ∑ _ : I, (32 * μ.real univ + 16 * π / -b * L) :=
        Finset.sum_le_sum fun i _ =>
          tail hp.toModel hg _ (cs i) hb h
            (fun z hz => hu _ (Or.inr (mem_iUnion.mpr ⟨i,z,hz,rfl⟩)))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change n * _ ≤ _
        have e : n * (16 * π / -b) ≤ ε := by
          unfold b
          field_simp
          linarith
        linear_combination L * e

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TailMetricEstimates
