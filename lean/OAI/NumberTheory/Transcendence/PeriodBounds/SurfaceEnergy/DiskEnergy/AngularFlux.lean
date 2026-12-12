module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundarySpeed

/-!
# Estimating flux discrepancies by angular averaging

Use Jensen-type convexity of the mean over level circles. Consequence:
if two collars match at the base, one can bound the flux discrepancy
using just the mean discrepancy farther out.

Uses strip principle from CollarComparison (and thus PeriodRelations, `OAI.Analysis.Harmonic.Subharmonic.Strip`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

local notation "μ" => OAI.Analysis.Harmonic.circleMeasure

theorem continuousOn_mean {Y : Type*} [TopologicalSpace Y] {s : Set Y} {f : Y → Circle → ℝ}
    (h : ContinuousOn (Function.uncurry f) (s ×ˢ univ)) :
    ContinuousOn (fun x => ∫ z, f x z ∂μ) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g : C(s × Circle, ℝ) :=
    ⟨_, h.comp_continuous
      (f := fun p : s × Circle => ((p.1 : Y), p.2)) (by fun_prop)
      (fun p => ⟨p.1.prop,trivial⟩)⟩
  exact continuous_wCenter.comp g.curry.continuous

theorem sh_mean {s : Set ℂ} {f : ℂ → Circle → ℝ}
    (h : ContinuousOn (Function.uncurry f) (s ×ˢ univ))
    (hf : ∀ z, SH (fun q => f q z) s) :
    SH (fun q => ∫ z, f q z ∂μ) s := by
  rw [sh_iff_psh]
  apply OAI.Analysis.Harmonic.Subharmonic.of_le (continuousOn_mean h)
  intro c r hr hs
  let b (y : Circle) := c + (r : ℂ) * (y : ℂ)
  have bm (y : Circle) : b y ∈ s := hs (by
    simp [b, mem_closedBall, dist_eq_norm, abs_of_pos hr])
  have hb := h.comp_continuous (f := fun p : Circle × Circle => (b p.2, p.1))
    (by unfold b; fun_prop) (fun p => ⟨bm _,trivial⟩)
  have i : Integrable (Function.uncurry fun z y => f (b y) z) (circleMeasure.prod μ) :=
    hb.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc : Continuous (f c) :=
    h.comp_continuous (f := fun z => (c,z)) (by fun_prop)
      (fun _ => ⟨hs (mem_closedBall_self hr.le),trivial⟩)
  rw [OAI.Analysis.Harmonic.avg_eq_integral]
  refine le_trans ?_ (integral_integral_swap i).le
  refine integral_mono (loop_integrable hc) i.integral_prod_left fun z => ?_
  have k := ((sh_iff_psh.mp (hf z)).mono hs).le_avg hr
  rwa [OAI.Analysis.Harmonic.avg_eq_integral] at k

local notation "σ₁" => Complex.re ⁻¹' Icc 0 1

/-- Convexity estimate from a constant edge. -/
theorem strip_mean {w : ℝ} (hw : 0 < w) {f : ℝ → Circle → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc 0 w ×ˢ univ))
    (hf : ∀ z, SH (band w f z) σ₁)
    (zero : ∀ z, f 0 z = 0)
    {s : ℝ} (hs : s ∈ Ioc 0 w) :
    (∫ z, f s z ∂μ) / s ≤ (∫ z, f w z ∂μ) / w := by
  let m (s : ℝ) := ∫ z, f s z ∂μ
  have cr (r : ℝ) (h : r ∈ Icc 0 1) : w*r ∈ Icc 0 w :=
    ⟨mul_nonneg hw.le h.1, mul_le_of_le_one_right hw.le h.2⟩
  let k (r : ℝ) := m (w*r) - m w * r
  have h : SH (fun q : ℂ => k q.re) σ₁ := by
    refine SH.sub ?_ ((weakHarmonic_re (f := id) (fun _ _ => analyticAt_id)).mul _)
    have e (q : ℂ) : m (w*q.re) = ∫ z, band w f z q ∂μ :=
      (integral_mul_right_eq_self _ _).symm
    rw [funext e]
    refine sh_mean ?_ hf
    exact hc.comp
      (f := fun p : ℂ × Circle => (w*p.1.re, p.2 * Circle.exp (w*p.1.im))) (by fun_prop)
      (fun p hp => ⟨cr _ hp.1,trivial⟩)
  have ck : ContinuousOn k (Icc 0 1) :=
    ((continuousOn_mean hc).comp (by fun_prop) (fun r => cr r)).sub (by fun_prop)
  have b : BddAbove ((fun q : ℂ => k q.re) '' σ₁) :=
    (isCompact_Icc.image_of_continuousOn ck).bddAbove.mono
      (by rintro _ ⟨q,hq,rfl⟩; exact ⟨q.re,hq,rfl⟩)
  have m0 : m 0 = 0 := by simp [m, zero]
  have hs' : s/w ∈ Icc 0 1 := ⟨div_nonneg hs.1.le hw.le, (div_le_one hw).mpr hs.2⟩
  have a := strip_test h b (by rintro q (e|e) <;> simp [k,e,m0]) hs'
  unfold k at a
  rw [Complex.ofReal_re, mul_div_cancel₀ _ hw.ne', mul_div_left_comm, sub_nonpos] at a
  exact (div_le_iff₀' hs.1).mpr a

variable {ι κ : Type} {P : ι → Port S} {Q : κ → Port T} {i : ι} {j : κ}
  {w : ℝ}

theorem Width.continuous_rim (hw : Width P i w) {s : ℝ} (hs : s ≤ w) :
    Continuous ((P i).read s) :=
  ((P i).sound_mono hw.sound hs).continuous_read

theorem Width.reads (hw : Width P i w) :
    ContinuousOn (Function.uncurry (P i).read) (Icc 0 w ×ˢ univ) :=
  fun p hp => (((P i).sound_mono hw.sound hp.1.2).continuousAt_read p.2).continuousWithinAt

theorem continuous_cross {Y : Type*} [TopologicalSpace Y]
    {X : Type*} [MetricSpace X] {a b c d : Y → X}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun y => cross (a y) (b y) (c y) (d y)) := by
  unfold cross
  fun_prop

universe u
variable [IsSurface S] [IsSurface T] [CompactSpace S] [CompactSpace T] [Finite ι] [Finite κ]
  [MeromorphicJets.ImmersionExistence]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
  {a : ι → X} {b : κ → X} {f : S → X} {g : T → X}

theorem Filled.impulse (hf : Filled P a f) (hp : Legal P) (i : ι) (y : X)
    {r : ℝ → ℝ} (hr : ∀ᶠ s in 𝓝[>] 0, r s ∈ Ioc 0 1) :
    Tendsto (fun s =>
      2 * Real.pi * ∫ z, cross (a i) (chord (a i) y (step (r s))) (a i)
        (f ((P i).read s z)) / (r s*s) ∂μ)
      (𝓝[>] 0) (𝓝 (flux f (P i) (a i) y)) := by
  obtain ⟨h,C,H⟩ := hp.harbor.{u}
  obtain ⟨D,_,ha⟩ := diameter_bound a
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => dist (a i) y * (C * D))
    ?_ ?_ (integrable_const _) (.of_forall fun z => hf.feels hp i y z hr)
  · filter_upwards [Ioc_mem_nhdsGT H.wide] with s hs
    apply Continuous.aestronglyMeasurable
    have c : Continuous (fun z => f ((P i).read s z)) :=
      hf.continuous.comp ((H.width i).continuous_rim hs.2)
    exact (continuous_cross continuous_const continuous_const continuous_const c).div_const _
  · filter_upwards [Ioc_mem_nhdsGT H.wide, hr] with s hs r'
    refine .of_forall fun z => ?_
    have rs := mul_pos r'.1 hs.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos rs, div_le_iff₀ rs]
    refine (abs_cross_le ..).trans ?_
    conv_lhs =>
      lhs
      rw [dist_comm,dist_chord_left,coe_step ⟨r'.1.le,r'.2⟩]
    rw [dist_comm (a i) (f _)]
    have d := (H.calm.ordinary hf ha i ⟨hs.1.le,hs.2⟩ z).1
    exact (mul_le_mul_of_nonneg_left d (mul_nonneg r'.1.le dist_nonneg)).trans_eq (by ring)

theorem Filled.rim_limit (hf : Filled P a f) (hp : Legal P) (i : ι) (y : X) :
    Tendsto (fun s => 2 * Real.pi * ∫ z, cross (a i) y (a i) (f ((P i).read s z)) / s ∂μ)
      (𝓝[>] 0) (𝓝 (flux f (P i) (a i) y)) := by
  simpa using hf.impulse hp i y (r := fun _ => 1) (.of_forall fun _ => ⟨one_pos,le_rfl⟩)

/-- A flux difference bound, via averaging on a common-depth collar. -/
theorem rim_flux (hp : Legal P) (hq : Legal Q)
    (hf : Filled P a f) (hg : Filled Q b g)
    (hw : Width P i w) (hw' : Width Q j w) (he : a i = b j) (y : X) :
    |flux f (P i) (a i) y - flux g (Q j) (b j) y| ≤
      dist (a i) y * (2 * Real.pi / w) *
        ∫ z, dist (f ((P i).read w z)) (g ((Q j).read w z)) ∂μ := by
  apply le_of_tendsto ((hf.rim_limit hp i y).sub (hg.rim_limit hq j y)).abs
  filter_upwards [Ioc_mem_nhdsGT hw.pos] with s hs
  have c := hf.continuous.comp (hw.continuous_rim hs.2)
  have d := hg.continuous.comp (hw'.continuous_rim hs.2)
  simp only [Function.comp_def] at c d
  rw [← he, ← mul_sub, ← integral_sub
    (loop_integrable ((continuous_cross continuous_const continuous_const continuous_const c).div_const s))
    (loop_integrable ((continuous_cross continuous_const continuous_const continuous_const d).div_const s)),
    abs_mul, abs_of_pos Real.two_pi_pos, ← Real.norm_eq_abs]
  let F (t : ℝ) (z : Circle) := dist (f ((P i).read t z)) (g ((Q j).read t z))
  have h := strip_mean hw.pos (f := F)
    (continuous_dist.comp_continuousOn ((hf.continuous.comp_continuousOn hw.reads).prodMk
      (hg.continuous.comp_continuousOn hw'.reads)))
    (fun z => ((hf.lining hw).weakHarmonic z).sh_dist ((hg.lining hw').weakHarmonic z))
    (fun z => by
      unfold F; rw [hf.eq i ((P i).read_zero_mem _), hg.eq j ((Q j).read_zero_mem _), he, dist_self]) hs
  have ig : Integrable (fun z => dist (a i) y * (F s z / s)) μ :=
    loop_integrable (continuous_const.mul ((c.dist d).div_const s))
  refine (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le ig (.of_forall fun z => ?_)) Real.two_pi_pos.le).trans ?_
  · rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hs.1,
      cross_add _ _ _ _ (g ((Q j).read s z)), add_sub_cancel_left, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((abs_cross_le ..).trans_eq (by unfold F; rw [dist_comm (g _)])) hs.1.le
  · rw [integral_const_mul, integral_div]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h dist_nonneg)
      Real.two_pi_pos.le).trans_eq ?_
    unfold F
    ring

theorem rim_real {a : ι → ℝ} {f : S → ℝ}
    (hp : Legal P) (hf : Filled P a f) (hw : Width P i w) (y : ℝ) :
    flux f (P i) (a i) y = (y - a i) *
      (2 * Real.pi / w * ∫ z, (f ((P i).read w z) - a i) ∂μ) := by
  refine tendsto_nhds_unique (hf.rim_limit hp i y) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT hw.pos] with s hs
  let F (t : ℝ) (z : Circle) := f ((P i).read t z) - a i
  have c : ContinuousOn (Function.uncurry F) (Icc 0 w ×ˢ univ) :=
    (hf.continuous.comp_continuousOn hw.reads).sub continuousOn_const
  have h (z) : WeakHarmonic (band w F z) σ₁ :=
    ((hf.lining hw).weakHarmonic z).sub (.const _)
  have e (z) : F 0 z = 0 := sub_eq_zero.mpr (hf.eq i ((P i).read_zero_mem _))
  have same : (∫ z, F s z ∂μ) / s = (∫ z, F w z ∂μ) / w := by
    refine le_antisymm (strip_mean hw.pos c (fun z => (h z).sh) e hs) ?_
    have k := strip_mean hw.pos (f := fun t z => -F t z) c.neg
      (fun z => (h z).neg.sh) (by simp [e]) hs
    rwa [integral_neg,integral_neg,neg_div,neg_div,neg_le_neg_iff] at k
  have cr (z : Circle) : cross (a i) y (a i) (f ((P i).read s z)) = (y - a i)*F s z := by
    simp only [cross,F,Real.dist_eq,sq_abs]
    ring
  simp_rw [cr]
  conv_rhs => rw [integral_div, integral_const_mul, mul_div_assoc, same]
  unfold F
  ring

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
