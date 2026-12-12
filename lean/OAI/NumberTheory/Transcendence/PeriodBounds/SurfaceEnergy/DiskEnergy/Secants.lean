module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.EnergyDerivative
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Rescaling

/-!
# From secants to derivatives

The PureSpaceCriterion assembly step (*Arithmetic estimates* §C5). Use only two cases of the
secant estimate: value changes with fixed levels, and level changes
with fixed value. In each case the estimate gives witnesses for
upper slopes. The former is enough for Floe (hence a rate);
the latter, combined with convexity, gives the level derivative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

/-- Some positive step below ρ where the secant from 0 doesn't
significantly exceed the expected slope. -/
private def Soft (F : ℝ → ℝ) (m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ ρ : ℝ, 0 < ρ →
    ∃ t ∈ Ioo 0 ρ, F t - F 0 < t * (m + ε)

private theorem soft_of_spray (F : ℝ → ℝ) (m D : ℝ) (l : ℝ → ℝ) (q : ℝ → ℝ → ℝ)
    (hl : Tendsto l (𝓝[>] 0) (𝓝 m))
    (hq : ∀ᶠ τ in 𝓝[>] (0:ℝ), Tendsto (fun s => q τ s / (τ*s)) (𝓝[>] 0) (𝓝 (l τ)))
    (h : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      F (τ*s) - F 0 ≤ q τ s + D * ((τ*s)^2/s)) :
    Soft F m := by
  intro ε he ρ hp
  have id : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have H := hl.add (id.const_mul D)
  rw [mul_zero,add_zero] at H
  obtain ⟨τ, hτ, k, d, e⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (hq.and (h.and (H.eventually (gt_mem_nhds (lt_add_of_pos_right m he)))))).exists
  have t : 0 < τ := hτ
  obtain ⟨s,hs,ds,es⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (div_pos hp t))).and
    (d.and ((k.add_const _).eventually (gt_mem_nhds e)))).exists
  refine ⟨τ*s, ⟨mul_pos t hs.1, (lt_div_iff₀' t).mp hs.2⟩, ds.trans_lt ?_⟩
  refine (div_lt_iff₀' (mul_pos t hs.1)).mp ?_
  rw [add_div, show D * ((τ*s)^2/s) / (τ*s) = D*τ by have := hs.1; field_simp]
  exact es

private theorem soft_der {F : ℝ → ℝ} {m ρ : ℝ} (hp : 0 < ρ)
    (h : ConvexOn ℝ (Iio ρ) F)
    (hf : Soft F m) (hb : Soft (fun t => F (-t)) (-m)) :
    HasDerivAt F m 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε he
  obtain ⟨u,hu,k⟩ := hf ε he ρ hp
  obtain ⟨v,hv,l⟩ := hb ε he ρ hp
  have hn := neg_neg_of_pos hv.1
  have hi : slope F 0 u < m + ε := by
    rwa [slope_def_field,sub_zero,div_lt_iff₀' hu.1]
  have lo : m - ε < slope F 0 (-v) := by
    rw [slope_def_field,sub_zero, lt_div_iff_of_neg hn]
    simp only [neg_zero] at l
    linarith
  have H := h.slope_mono (mem_Iio.mpr hp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hn hu.1)]
    with x hx hxu
  have hx' : x ∈ Iio ρ \ {(0:ℝ)} := ⟨hxu.2.trans_lt hu.2,hx⟩
  have b := lo.trans_le (H ⟨hn.trans hp,hn.ne⟩ hx' hxu.1)
  have a := (H hx' ⟨hu.2,hu.1.ne'⟩ hxu.2).trans_lt hi
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

universe u
variable {ι : Type} {P : ι → Port S} {X : Type u} [MetricSpace X]

def shellPower (p : Port S) (f : S → X) (x : X) :=
  Real.pi * (∫ z, speed f p x z ^ 2 ∂OAI.Analysis.Harmonic.circleMeasure)

def shellLoad (p : Port S) (f : S → X) (x : X) (s : ℝ) :=
  Real.pi * (∫ z, (dist x (f (p.read s z)) / s) ^ 2 ∂OAI.Analysis.Harmonic.circleMeasure)

variable [Space X] [WSpace X]
  [IsSurface S] [CompactSpace S] [Finite ι]
  [CompleteSpace X] [DiskSpace X] [MeromorphicJets.ImmersionExistence]
  {a : ι → X} {f : S → X}

theorem shellLoad_power (hp : Legal P) (hf : Filled P a f) (i : ι) :
    Tendsto (shellLoad (P i) f (a i)) (𝓝[>] 0) (𝓝 (shellPower (P i) f (a i))) := by
  obtain ⟨h,C,H⟩ := hp.harbor.{u}
  obtain ⟨D,-,hd⟩ := diameter_bound a
  have near := eventually_mem_set.mpr (Ioc_mem_nhdsGT H.wide)
  unfold shellLoad shellPower
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C*D)^2)
    (near.mono fun s hs => (loop_integrable
      (((continuous_const.dist (hf.continuous.comp ((H.width i).continuous_rim hs.2))).div_const s).pow 2)
        ).aestronglyMeasurable)
    ?_ (integrable_const _) (.of_forall fun z => ((hf.land hp i).speed_limit z).pow _)
  refine near.mono fun s hs => .of_forall fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _), dist_comm]
  exact pow_le_pow_left₀ (div_nonneg dist_nonneg hs.1.le)
    ((div_le_iff₀ hs.1).mpr (H.calm.ordinary hf hd i (Ioc_subset_Icc_self hs) z).1) _

variable {δ : ℝ} {J : (ι → ℝ) → (ι → X) → ℝ}

theorem Seed.variationalEstimate (h : Seed P δ J) {r : ι → ℝ} (hr : ∀ i, r i < δ) :
    Floe (widen P r) (J r) where
  cont a b := ((h.continuous hr).comp (continuous_slide a b)).continuousOn
  shift {a f} hf b {ε} he := by
    have hp := h.legal.puff_widen (fun i => (hr i).le)
    obtain ⟨D,hd⟩ := h.secant hr a b 0 (by simp) hf
    let m := -(∑' i, flux f (widen P r i) (a i) (b i))
    let A := ∑' i, Real.pi * dist (a i) (b i) ^ 2
    let q (τ s) := collarPotential (widen P r) f s (slide a b (τ*s)) - collarPotential (widen P r) f s a
    suffices Soft (J r ∘ slide a b) m by
      obtain ⟨t,ht,lt⟩ := this ε he 1 one_pos
      rw [Function.comp_apply, Function.comp_apply, slide_zero] at lt
      exact ⟨t,⟨ht.1,ht.2.le⟩,lt⟩
    refine soft_of_spray _ _ D (fun τ => τ*A + m) q ?_ ?_ ?_
    · have id : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (id.mul_const A).add_const m
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with τ hτ
      simp only [m, ← sub_eq_add_neg]
      refine collarPotential_slope (r := fun s => τ*s) hp hf b ?_ ?_
      · filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
        exact ⟨mul_pos hτ.1 hs.1,(mul_le_of_le_one_left hs.1.le hτ.2).trans hs.2⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        exact (mul_div_cancel_right₀ τ hs.ne').symm
    obtain ⟨w,hw,H⟩ := hp.buffer
    simp only [Pi.zero_apply,smul_zero,mul_zero,add_zero,sub_zero] at hd
    filter_upwards [hd] with τ ht
    filter_upwards [ht,Ioc_mem_nhdsGT hw] with s k hs
    have hc := fun i => hf.continuous.comp ((H.width hw i).continuous_rim hs.2)
    rw [Function.comp_apply,Function.comp_apply,slide_zero]
    simp_rw [q,collarPotential_diff,fun i => circlePotential_diff (hc i)]
    simpa [dist_comm] using k

omit [Space X] [WSpace X] [IsSurface S] [CompactSpace S]
    [CompleteSpace X] [DiskSpace X] [MeromorphicJets.ImmersionExistence] in
private theorem shellLoad_eq
    (p : Port S) (f : S → X) (x : X)
    {d τ s : ℝ} (h : 0 < 1-τ*d) (hs : 0 < s) :
    τ*s * (d / (1-τ*d) * shellLoad p f x s) =
    Real.pi * (∫ z, dist (f (p.read s z)) x ^ 2 / (s - τ*s*d) -
      dist (f (p.read s z)) x ^ 2 / s ∂OAI.Analysis.Harmonic.circleMeasure) := by
  rw [shellLoad, mul_left_comm _ Real.pi, mul_left_comm _ Real.pi,
    ← integral_const_mul, ← integral_const_mul]
  congr 2
  ext z
  rw [dist_comm, show s - τ*s*d = s * (1-τ*d) by ring]
  field_simp
  ring

private theorem Seed.radial_soft [DecidableEq ι]
    (h : Seed P δ J) (hf : Filled P a f) (i : ι) {d : ℝ} (hd : |d| ≤ 1) :
    Soft (fun t => J (Pi.single i (t*d)) a) (d * shellPower (P i) f (a i)) := by
  let e : ι → ℝ := Pi.single i d
  have he (j) : |e j| ≤ 1 := by
    by_cases k : j = i
    · simpa [k,e] using hd
    · simp [k,e]
  have hf' : Filled (widen P 0) a f := by rwa [widen_zero]
  obtain ⟨D,k⟩ := h.secant (r := 0) (fun _ => h.pos) a a e he hf'
  simp only [widen_zero,zero_add,slide_same] at k
  let c (τ) := d / (1-τ*d)
  have id : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have m := (id.mul_const d).const_sub 1
  rw [zero_mul,sub_zero] at m
  refine soft_of_spray _ _ D (fun τ => c τ * shellPower (P i) f (a i))
    (fun τ s => τ*s * (c τ * shellLoad (P i) f (a i) s)) ?_ ?_ ?_
  · have tc : Tendsto c (𝓝[>] 0) (𝓝 d) := by
      have := (tendsto_const_nhds (x := d)).div m one_ne_zero
      rw [div_one] at this
      exact this
    exact tc.mul_const _
  · filter_upwards [self_mem_nhdsWithin] with τ (ht : 0 < τ)
    refine ((shellLoad_power (h.legal.puff_base h.pos.le) hf i).const_mul (c τ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [mul_div_cancel_left₀ _ (mul_pos ht hs).ne']
  filter_upwards [m.eventually (lt_mem_nhds one_pos),k] with τ ht k
  filter_upwards [self_mem_nhdsWithin,k] with s (hs : 0 < s) k
  dsimp only [c]
  rw [zero_mul, Pi.single_zero,
    show (Pi.single i (τ * s * d) : ι → ℝ) = _ from Pi.single_smul (f := fun _ : ι => ℝ) i (τ*s) d,
    shellLoad_eq _ _ _ ht hs]
  rw [tsum_eq_single i] at k
  · simpa [e] using k
  · intro j hj
    simp [e,hj]

omit [Finite ι] [MeromorphicJets.ImmersionExistence] in
private theorem Seed.fits [DecidableEq ι] {δ : ℝ} (hp : 0 < δ) (i : ι) {x} (hx : x < δ) :
    ∀ j, (Pi.single i x : ι → ℝ) j < δ := by
  intro j
  by_cases e : j = i <;> simp [e,hx,hp]

theorem Seed.radial [DecidableEq ι] (h : Seed P δ J) (hf : Filled P a f) (i : ι) :
    HasDerivAt (fun t => J (Pi.single i t) a) (shellPower (P i) f (a i)) 0 := by
  apply soft_der h.pos
  · refine ⟨convex_Iio _, fun x hx y hy s t hs ht e => ?_⟩
    obtain rfl : s = 1-t := by linarith
    simp only [Pi.single_add, Pi.single_smul]
    exact h.box a (fits h.pos i hx) (fits h.pos i hy) ⟨t,ht,by linarith⟩
  · simpa using h.radial_soft hf i (d := 1) (by simp)
  · simpa using h.radial_soft hf i (d := -1) (by simp)

variable [Nonempty X]

theorem Seed.bloom (h : Seed P δ J) :
    J 0 = fee P ∧ Rates P (fee (X := X)) ∧
      ∀ r : ι → ℝ, (∀ i, r i < δ) → J r = fee (widen P r) := by
  classical
  have hp := h.legal.puff_base h.pos.le
  have H (r : ι → ℝ) (hr : ∀ i, r i < δ) : Rate (widen P r) (J r) :=
    ⟨h.const hr, fun _ b _ hf =>
      (h.variationalEstimate hr).derivative (h.legal.puff_widen (fun i => (hr i).le)) hf b⟩
  have e (r : ι → ℝ) (hr : ∀ i, r i < δ) : J r = fee (widen P r) :=
    (H r hr).eq_fee (fun _ => ⟨_,(h.legal.puff_widen (fun i => (hr i).le)).filled _⟩)
  have e0 : J 0 = fee P := by simpa using e 0 (fun _ => h.pos)
  refine ⟨e0, {
    toRate := by simpa only [widen_zero,e0] using H 0 (fun _ => h.pos)
    solve := fun _ => ⟨_,hp.filled _⟩
    average := by rw [← e0]; exact h.average (fun _ => h.pos)
    radius := ?_
    box := ?_
  },e⟩
  · intro i a f hf
    apply (h.radial hf i).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h.pos] with t ht
    rw [e _ (fits h.pos i ht), widen_single]
  · intro a r s hr hs t
    have hr' := fun i => lt_of_le_of_lt (hr i) h.pos
    have hs' := fun i => lt_of_le_of_lt (hs i) h.pos
    have hu (i) : ((1-(t:ℝ)) • r + (t:ℝ) • s) i < δ :=
      convex_Iio δ (mem_Iio.mpr (hr' i)) (mem_Iio.mpr (hs' i))
        (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel ..)
    have k := h.box a hr' hs' t
    rw [e r hr', e s hs', e _ hu] at k
    exact k

theorem PureSpaceCriterion.of_prerequisites : PureSpaceCriterion.{u} where
  seed h := h.bloom

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
