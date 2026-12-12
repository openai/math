module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.FixedData

/-!
# Thawing

Recover exact derivatives from frozen estimates. For changes of datum
at scale r and freezing points at depth s, the potential slope has limit
given by the flux and the limit of r/s. Use r/s → 0 now; r/s = const
later in the PureSpaceCriterion criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

universe u
variable {ι : Type} {P : ι → Port S} {X : Type u}
  [MetricSpace X] [Space X] [WSpace X]
  [IsSurface S] [CompactSpace S] [Finite ι]
  [CompleteSpace X] [DiskSpace X] [MeromorphicJets.ImmersionExistence]
  {J : (ι → X) → ℝ} {a : ι → X} {f : S → X} {r : ℝ → ℝ} {τ : ℝ}

theorem circlePotential_slope (hp : Legal P) (hf : Filled P a f) (i : ι) (y : X)
    (hr : ∀ᶠ s in 𝓝[>] (0:ℝ), r s ∈ Ioc 0 1)
    (hr' : Tendsto (fun s => r s / s) (𝓝[>] 0) (𝓝 τ)) :
    Tendsto (fun s =>
      Real.pi * ((circlePotential (P i) f s (chord (a i) y (step (r s))) -
        circlePotential (P i) f s (a i)) / r s))
      (𝓝[>] 0) (𝓝 (τ * (Real.pi * dist (a i) y ^ 2) - flux f (P i) (a i) y)) := by
  obtain ⟨h,C,H⟩ := hp.harbor.{u}
  obtain ⟨D,-,hd⟩ := diameter_bound a
  let w (s) := chord (a i) y (step (r s))
  let F (s) (z) := cross (a i) (w s) (a i) (f ((P i).read s z)) / (r s*s)
  have hc {s} (hs : s ∈ Ioc 0 h) : Continuous (f ∘ (P i).read s) :=
    hf.continuous.comp ((H.width i).continuous_rim hs.2)
  have ci {s} (hs : s ∈ Ioc 0 h) : Continuous (F s) := by
    have cu : Continuous (fun q => cross (a i) (w s) (a i) q / (r s*s)) := by
      unfold cross
      fun_prop
    exact cu.comp (hc hs)
  have near := eventually_mem_set.mpr (Ioc_mem_nhdsGT H.wide)
  have hl : Tendsto (fun s => ∫ z, F s z ∂OAI.Analysis.Harmonic.circleMeasure) (𝓝[>] 0)
      (𝓝 (∫ z, force f (P i) (a i) y z ∂OAI.Analysis.Harmonic.circleMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => dist (a i) y * C * D)
      (near.mono fun s hs => (loop_integrable (ci hs)).aestronglyMeasurable)
      ?_ (integrable_const _) (.of_forall fun z => hf.feels hp i y z hr)
    filter_upwards [near,hr] with s hs hr
    refine .of_forall fun z => ?_
    have e := mul_pos hr.1 hs.1
    dsimp [F]
    rw [abs_div,abs_of_pos e,div_le_iff₀ e]
    refine (abs_cross_le ..).trans ?_
    have hm := (H.calm.ordinary hf hd i (Ioc_subset_Icc_self hs) z).1
    refine (mul_le_mul_of_nonneg_left ((dist_comm ..).le.trans hm) dist_nonneg).trans_eq ?_
    rw [dist_comm _ (w s)]
    unfold w
    rw [dist_chord_left, coe_step (Ioc_subset_Icc_self hr)]
    ring
  refine ((hr'.mul_const _).sub (hl.const_mul _)).congr' ?_
  filter_upwards [near,hr] with s hs hr
  set A := r s / s * (Real.pi * dist (a i) y ^ 2)
  have hA : ∫ _z : Circle, A ∂OAI.Analysis.Harmonic.circleMeasure = A := by simp
  rw [circlePotential_diff (hc hs), ← integral_div, ← integral_const_mul Real.pi,
    ← hA, ← integral_const_mul, ← integral_sub (integrable_const _)
      ((loop_integrable (ci hs)).const_mul _)]
  congr 1
  ext z
  unfold A F cross w
  rw [dist_self,dist_chord_left,coe_step (Ioc_subset_Icc_self hr)]
  have := hr.1
  have := hs.1
  field_simp
  ring

theorem collarPotential_slope (hp : Legal P) (hf : Filled P a f) (b : ι → X)
    (hr : ∀ᶠ s in 𝓝[>] (0:ℝ), r s ∈ Ioc 0 1)
    (hr' : Tendsto (fun s => r s / s) (𝓝[>] 0) (𝓝 τ)) :
    Tendsto (fun s =>
      (collarPotential P f s (slide a b (r s)) - collarPotential P f s a) / r s)
      (𝓝[>] 0) (𝓝 (τ * (∑' i, Real.pi * dist (a i) (b i) ^ 2)
        - ∑' i, flux f (P i) (a i) (b i))) := by
  let := Fintype.ofFinite ι
  rw [tsum_fintype, tsum_fintype, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [collarPotential_diff, tsum_fintype, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
  exact tendsto_finsetSum _ fun i _ => circlePotential_slope hp hf i (b i) hr hr'

theorem Frozen.derivative {h C} (H : Frozen P J h C) (hp : Legal P) (hh : 0 < h)
    (hf : Filled P a f) (b : ι → X) :
    HasDerivWithinAt (J ∘ slide a b)
      (-(∑' i, flux f (P i) (a i) (b i))) (Ici 0) 0 := by
  have sqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))) (by
          filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          exact Real.sqrt_pos.mpr hx)
  refine .Ici_of_Ioi ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mpr ?_)
  suffices Tendsto (fun s => slope (J ∘ slide a b) 0 (s^2))
      (𝓝[>] 0) (𝓝 (-(∑' i, flux f (P i) (a i) (b i)))) by
    refine (this.comp sqrt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact congrArg _ (Real.sq_sqrt hx.le)
  have hr : ∀ᶠ s in 𝓝[>] (0:ℝ), s^2 ∈ Ioc 0 1 := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
    constructor <;> nlinarith [hs.1,hs.2]
  have identity : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr' : Tendsto (fun s : ℝ => s^2/s) (𝓝[>] 0) (𝓝 0) := by
    refine identity.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    field_simp
  have hl := collarPotential_slope hp hf b hr hr'
  rw [zero_mul,zero_sub] at hl
  apply hl.congr_dist
  obtain ⟨d,-,hd⟩ := diameter_bound (Sum.elim a b)
  have da (i j) : dist (a i) (a j) ≤ d := hd (.inl i) (.inl j)
  have db (i j) : dist (b i) (b j) ≤ d := hd (.inr i) (.inr j)
  let D := d + 1
  have e := lt_add_one d
  have z := ((hr'.mul_const D).add (identity.const_mul (C*D))).const_mul (2*Real.pi)
  have m := z.mul_const (∑' i, dist (a i) (b i))
  rw [zero_mul, mul_zero, add_zero, mul_zero, zero_mul] at m
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ m
  filter_upwards [Ioc_mem_nhdsGT hh, hr] with s hs hr
  rw [dist_comm, Real.dist_eq, slope_def_field, Function.comp_apply, Function.comp_apply,
    slide_zero, sub_zero, ← sub_div, abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1]
  have dist_eq (i) : dist (a i) (slide a b (s^2) i) = s^2 * dist (a i) (b i) := by
    rw [slide,dist_comm,dist_chord_left,coe_step (Ioc_subset_Icc_self hr)]
  refine (H a _ D (s^2*D)
    (fun i j => (da i j).trans_lt e) (fun i j => (slide_diameter da db _ i j).trans_lt e)
    (fun i => (dist_eq i).trans_lt (mul_lt_mul_of_pos_left
      ((hd (.inl i) (.inr i)).trans_lt e) hr.1)) f hf s hs).trans_eq ?_
  simp_rw [dist_eq, tsum_mul_left]
  ring

theorem Floe.derivative [Nonempty X] (R : Floe P J) (hp : Legal P)
    (hf : Filled P a f) (b : ι → X) :
    HasDerivWithinAt (J ∘ slide a b)
      (-(∑' i, flux f (P i) (a i) (b i))) (Ici 0) 0 := by
  obtain ⟨_,_,H⟩ := hp.harbor.{u}
  exact (R.frozen H).derivative hp H.wide hf b

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
