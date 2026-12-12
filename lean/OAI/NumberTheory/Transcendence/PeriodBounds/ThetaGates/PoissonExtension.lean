module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.RadialValues
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import OAI.Analysis.Harmonic.Composition
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Poisson extension and radial limits

* Kernel estimates and radial limits of Poisson extension at Lebesgue points,
  via layer-cake.
* Poisson comparison for bounded subharmonic (continuous `OAI.Analysis.Harmonic.Subharmonic`) functions with
  radial limits.
* Existence of radial limits for harmonic functions of bounded mean square,
  via a weak limit in L².

For BoundaryData etc.; builds on OAI.NumberTheory.Transcendence.PeriodRelations.Schanuel's OAI.Analysis.Harmonic.Subharmonic library.
-/

public section

noncomputable section

open Metric Filter Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory

local notation "𝔻" => ball (0:ℂ) 1
local notation "𝔻'" => closedBall (0:ℂ) 1
local notation "m" => OAI.Analysis.Harmonic.circleMeasure
local notation "R" => Ioo (0:ℝ) 1
local notation "topEdge" => 𝓝[<] (1:ℝ)

variable {r : ℝ} {z : ℂ} {ζ : Circle}

lemma tendsto_topEdge : Tendsto (fun r => r) topEdge (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
lemma climbs : ∀ᶠ r in topEdge, r ∈ R := Ioo_mem_nhdsLT zero_lt_one

lemma rings (hr : r ∈ R) : MapsTo (fun z => (r:ℂ) * z) 𝔻' 𝔻 := by
  intro z hz
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr.2

lemma rim (hr : r ∈ R) (ζ : Circle) : r * (ζ:ℂ) ∈ 𝔻 :=
  rings hr (sphere_subset_closedBall ζ.prop)

lemma approaches (ζ : Circle) :
    Tendsto (fun r : ℝ => r * (ζ:ℂ)) topEdge (𝓝[𝔻] (ζ:ℂ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using (tendsto_topEdge.ofReal.mul_const (ζ:ℂ)), climbs.mono fun _ hr => rim hr ζ⟩

lemma on_ring {X : Type*} [TopologicalSpace X] {u : ℂ → X}
    (hu : ContinuousOn u 𝔻) (hr : r ∈ R) :
    Continuous (fun ζ : Circle => u (r * (ζ:ℂ))) :=
  hu.comp_continuous (continuous_const.mul continuous_subtype_val) (rim hr)

lemma poisson_int (hz : z ∈ 𝔻) (f : ℂ → ℝ) :
    poisson f 0 1 z = ∫ ζ, kernel z ζ * f ζ ∂m := by
  rw [OAI.Analysis.Harmonic.poisson.of_ball hz, OAI.Analysis.Harmonic.avg_eq_integral_one]
  simp [kernel, poissonKernel_def]

@[simp] lemma kernel_zero (ζ : Circle) : kernel 0 ζ = 1 := by simp [kernel]

lemma kernel_nonneg (hz : z ∈ 𝔻) (ζ : Circle) : 0 ≤ kernel z ζ :=
  div_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)) (sq_nonneg _)

open InnerProductSpace

lemma kernel_one (hz : z ∈ 𝔻) : ∫ ζ, kernel z ζ ∂m = 1 := by
  have : poisson (fun _ => 1) 0 1 z = 1 :=
    OAI.Analysis.Harmonic.poisson.of_harmonic ⟨fun _ _ => harmonicAt_const _, continuousOn_const⟩ _
  simpa [poisson_int hz] using this

lemma kernel_cont : ContinuousOn (Function.uncurry kernel) (𝔻 ×ˢ univ) := by
  unfold Function.uncurry kernel
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  rintro ⟨z, ζ⟩ ⟨hz, -⟩
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    (ne_of_apply_ne norm (by rw [Circle.norm_coe]; exact (mem_ball_zero_iff.mp hz).ne'))))

lemma kernel_cont_right (hz : z ∈ 𝔻) : Continuous (kernel z) :=
  kernel_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hz, trivial⟩)

lemma kernel_bound {K} (hK : IsCompact K) (h : K ⊆ 𝔻) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ζ, kernel z ζ ≤ C := by
  obtain ⟨C, hc⟩ := ((hK.prod isCompact_univ).image_of_continuousOn
    (kernel_cont.mono fun _ hp => ⟨h hp.1, trivial⟩)).bddAbove
  exact ⟨_, le_max_left 0 C, fun z hz ζ => le_max_of_le_right (hc ⟨(z, ζ), ⟨hz,trivial⟩, rfl⟩)⟩

lemma ci {E : Type*} [NormedAddCommGroup E] {f : Circle → E} (hf : Continuous f) : Integrable f m :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma kernel_int (hz : z ∈ 𝔻) {f : Circle → ℝ} (hf : Integrable f m) :
    Integrable (fun ζ => kernel z ζ * f ζ) m := by
  obtain ⟨C, -, hc⟩ := kernel_bound isCompact_singleton (singleton_subset_iff.mpr hz)
  apply hf.bdd_mul (kernel_cont_right hz).aestronglyMeasurable (c := C)
  exact .of_forall fun ζ => (Real.norm_of_nonneg (kernel_nonneg hz ζ)).trans_le (hc z rfl ζ)

section Cake

/-- Signed cake. -/
private lemma cake {f K : Circle → ℝ} (hf : Integrable f m) (hc : Continuous K)
    (hp : ∀ ξ, 0 ≤ K ξ)
    (h : ∀ t, (∫ ξ in {ξ | t ≤ K ξ}, f ξ ∂m) ≤ 0) :
    ∫ ξ, K ξ * f ξ ∂m ≤ 0 := by
  obtain ⟨B, hB⟩ := (isCompact_range hc).bddAbove
  let μ := volume.restrict (Ioc (0:ℝ) B)
  let g (ξ : Circle) (t : ℝ) := {η | t ≤ K η}.indicator f ξ
  have hi : Integrable (Function.uncurry g) (circleMeasure.prod μ) :=
    (hf.comp_fst μ).indicator (isClosed_le continuous_snd (hc.comp continuous_fst)).measurableSet
  have layer (ξ) : K ξ * f ξ = ∫ t, g ξ t ∂μ := by
    change _ = ∫ t in Ioc 0 B, (Iic (K ξ)).indicator (fun _ => f ξ) t
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioc_inter_Iic, min_eq_right (hB (mem_range_self _)), setIntegral_const]
    simp [hp]
  simp_rw [layer]
  rw [integral_integral_swap hi]
  exact integral_nonpos fun t =>
    (integral_indicator (measurableSet_le measurable_const hc.measurable)).trans_le (h t)

private lemma kernel_formula (hr : r ∈ R) (ζ ξ : Circle) :
    kernel (r * (ζ:ℂ)) ξ = (1 - r^2) / ((1-r)^2 + r * dist ξ ζ ^ 2) := by
  rw [kernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
    Circle.norm_coe, mul_one]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    show dist ξ ζ = dist (ξ:ℂ) (ζ:ℂ) from rfl, dist_eq_norm, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, map_mul]
  simp
  ring

private lemma kernel_small {f : Circle → ℝ} (hf : Integrable f m)
    -- Need no estimate of volume: closed kernel levels cut out smaller closed balls.
    {δ : ℝ} (hf' : ∀ t ∈ Icc 0 δ, ∫ ξ in closedBall ζ t, f ξ ∂m ≤ 0)
    (hr : r ∈ R) :
    ∫ ξ, kernel (r * (ζ:ℂ)) ξ * (closedBall ζ δ).indicator f ξ ∂m ≤ 0 := by
  have hc := kernel_cont_right (rim hr ζ)
  refine cake (hf.indicator measurableSet_closedBall) hc (kernel_nonneg (rim hr ζ)) ?_
  intro t
  rw [integral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall]
  let s := closedBall ζ δ ∩ {ξ | t ≤ kernel (r * (ζ:ℂ)) ξ}
  change ∫ ξ in s, f ξ ∂m ≤ 0
  rcases eq_empty_or_nonempty s with he | he
  · simp [he]
  obtain ⟨ξ, hξ, hm⟩ :=
    (isClosed_closedBall.inter (isClosed_le continuous_const hc)).isCompact.exists_isMaxOn he
      (continuous_id.dist continuous_const (g := fun _ => ζ)).continuousOn
  have hd := mem_closedBall.mp hξ.1
  suffices s = closedBall ζ (dist ξ ζ) by
    rw [this]
    exact hf' _ ⟨dist_nonneg, hd⟩
  refine Subset.antisymm (fun _ ha => hm ha) ?_
  intro a ha
  refine ⟨(mem_closedBall.mp ha).trans hd, (mem_ofPred.mp hξ.2).trans ?_⟩
  rw [kernel_formula hr, kernel_formula hr]
  have hp := hr.1
  have := sub_pos.mpr hr.2
  have := sub_nonneg.mpr (pow_le_one₀ hp.le hr.2.le (n := 2))
  gcongr
  exact ha

/-- At a Lebesgue point the Poisson mass times distance tends to zero in L¹. -/
lemma kernel_vanishes {X : Type*} [MetricSpace X] {b : Circle → X}
    (hζ : LebPoint b ζ) (hf : Integrable (fun ξ => dist (b ξ) (b ζ)) m) :
    Tendsto (fun r : ℝ => ∫ ξ, kernel (r * (ζ:ℂ)) ξ * dist (b ξ) (b ζ) ∂m)
      topEdge (𝓝 0) := by
  let f ξ := dist (b ξ) (b ζ)
  apply tendsto_order.2
  refine ⟨fun d hd => climbs.mono fun r hr => hd.trans_le
    (integral_nonneg fun _ => mul_nonneg (kernel_nonneg (rim hr ζ) _) dist_nonneg), ?_⟩
  intro d hd
  obtain ⟨ε, he, hed⟩ := exists_between hd
  obtain ⟨δ, hδ, hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hζ (Iio_mem_nhds he))
  have hd' := mem_Ioi.mp hδ
  have small : ∀ t ∈ Icc 0 δ, ∫ ξ in closedBall ζ t, (f ξ - ε) ∂m ≤ 0 := by
    rintro t ⟨ht, ht'⟩
    rcases ht.eq_or_lt with ht | ht
    · subst t
      exact setIntegral_nonpos measurableSet_closedBall (by simp [f, he.le])
    rw [integral_sub hf.integrableOn (integrable_const _), setIntegral_const,
      ← measure_smul_setAverage _ (measure_ne_top _ _)]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (le_of_lt (hh ⟨ht, ht'⟩)) measureReal_nonneg)
  -- On a small ball f - ε contributes nonpositively; outside, kernel ≤ w.
  let w (r : ℝ) := (1 - r^2) / (r * δ^2)
  have tend : Tendsto (fun r => w r * ∫ ξ, f ξ ∂m) topEdge (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := 1)).sub (tendsto_topEdge.pow 2)).div
      (tendsto_topEdge.mul_const (δ^2)) (by positivity)).mul_const (∫ ξ, f ξ ∂m)
  let g := (closedBall ζ δ).indicator (fun ξ => f ξ - ε)
  filter_upwards [climbs, tend.eventually (gt_mem_nhds (sub_pos.mpr hed))] with r hr wh
  have hz := rim hr ζ
  have hk := kernel_small (hf.sub (integrable_const _)) small hr
  let K := kernel (r * (ζ:ℂ))
  have gi : Integrable g m := (hf.sub (integrable_const _)).indicator measurableSet_closedBall
  calc
    _ ≤ ∫ ξ, (K ξ * g ξ + K ξ * ε + w r * f ξ) ∂m := by
      refine integral_mono (kernel_int hz hf)
        (((kernel_int hz gi).add (kernel_int hz (integrable_const _))).add (hf.const_mul _)) ?_
      intro ξ
      change K ξ * f ξ ≤ _
      have := hr.1
      have := sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le (n := 2))
      dsimp only [g]
      by_cases h : ξ ∈ closedBall ζ δ
      · rw [indicator_of_mem h, mul_sub, sub_add_cancel]
        exact le_add_of_nonneg_right (mul_nonneg (by unfold w; positivity) dist_nonneg)
      have kd : K ξ ≤ w r := by
        unfold K w
        rw [kernel_formula hr]
        have := (not_le.mp (mt mem_closedBall.mpr h)).le
        gcongr
        exact (by gcongr : r * δ^2 ≤ r * dist ξ ζ ^ 2).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      rw [indicator_of_notMem h, mul_zero, zero_add]
      exact (mul_le_mul_of_nonneg_right kd dist_nonneg).trans
        (le_add_of_nonneg_left (mul_nonneg (kernel_nonneg hz ξ) he.le))
    _ < d := by
      unfold K
      rw [integral_add, integral_add (kernel_int hz gi) (kernel_int hz (integrable_const ε)),
        integral_const_mul, integral_mul_const, kernel_one hz, one_mul]
      · exact (add_lt_add_of_le_of_lt (add_le_add_left hk ε) wh).trans_eq (by ring)
      · exact (kernel_int hz gi).add (kernel_int hz (integrable_const _))
      · exact hf.const_mul _

end Cake

lemma ae_lebPoint {b : Circle → ℝ} (hb : Integrable b m) : ∀ᵐ ζ ∂m, LebPoint b ζ := by
  have : HasBesicovitchCovering Circle := by
    obtain ⟨N, t, ht, h⟩ := HasBesicovitchCovering.no_satelliteConfig (α := ℂ)
    exact ⟨N, t, ht, ⟨fun c => h.false ⟨_, c.r, c.rpos, c.h, c.hlast, c.inter⟩⟩⟩
  filter_upwards [(Besicovitch.vitaliFamily m).ae_tendsto_average_norm_sub hb.locallyIntegrable]
      with ζ h
  simp only [LebPoint, dist_eq_norm]
  exact h.comp (Besicovitch.tendsto_filterAt m ζ)

lemma radial_kernel {b : Circle → ℝ} (hb : Integrable b m) (hζ : LebPoint b ζ)
    {u : ℂ → ℝ} (hu : ∀ z ∈ 𝔻, u z = ∫ ξ, kernel z ξ * b ξ ∂m) :
    Radial u ζ (b ζ) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (kernel_vanishes hζ (by simp only [dist_eq_norm]; exact (hb.sub (integrable_const _)).norm))
  filter_upwards [climbs] with r hr
  have hz := rim hr ζ
  rw [hu _ hz, dist_eq_norm]
  nth_rw 1 [show b ζ = ∫ ξ, kernel (r * (ζ:ℂ)) ξ * b ζ ∂m by
    rw [integral_mul_const, kernel_one hz, one_mul]]
  rw [← integral_sub (kernel_int hz hb) (kernel_int hz (integrable_const _))]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [← mul_sub, norm_mul, Real.norm_of_nonneg (kernel_nonneg hz _), dist_eq_norm]

lemma subharmonic_ring {u : ℂ → ℝ} (hu : OAI.Analysis.Harmonic.Subharmonic u 𝔻) (hr : r ∈ R) (hz : z ∈ 𝔻) :
    u (r*z) ≤ ∫ ζ, kernel z ζ * u (r * (ζ:ℂ)) ∂m := by
  have h := (hu.comp (by fun_prop) (fun _ _ => by fun_prop) (rings hr)).le_poisson zero_lt_one
    z (ball_subset_closedBall hz)
  rwa [poisson_int hz] at h

lemma radial_meas {X : Type*} [MetricSpace X] {u : ℂ → X} {b : Circle → X}
    (hu : ContinuousOn u 𝔻) (h : ∀ᵐ ζ ∂m, Radial u ζ (b ζ)) : AEStronglyMeasurable b m := by
  obtain ⟨p, hp, hp'⟩ := exists_seq_forall_of_frequently climbs.frequently
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (on_ring hu (hp' n)).aestronglyMeasurable)
    (h.mono fun _ hh => (show Tendsto _ _ _ from hh).comp hp)

lemma Radial.mem {X : Type*} [MetricSpace X] {u : ℂ → X} {x : X} (h : Radial u ζ x)
    {s : Set X} (hs : IsClosed s) (hm : MapsTo u 𝔻 s) : x ∈ s :=
  hs.mem_of_tendsto h (climbs.mono fun _ hr => hm (rim hr ζ))

lemma Trace.integrable {E : Type*} [NormedAddCommGroup E] {u : ℂ → E} {b}
    (h : Trace u b) (hu : ContinuousOn u 𝔻) : Integrable b m := by
  obtain ⟨C, hc⟩ := h.bounded.exists_norm_le
  exact Integrable.of_bound (radial_meas hu h.radial) C (h.radial.mono fun _ hj =>
    hj.mem (isClosed_le continuous_norm continuous_const)
      (fun _ hz => hc _ (mem_image_of_mem _ hz)))

private lemma approach_left {X : Type*} [TopologicalSpace X] {u : ℂ → X}
    (hu : ContinuousOn u 𝔻) (hz : z ∈ 𝔻) :
    Tendsto (fun r : ℝ => u (r*z)) topEdge (𝓝 (u z)) :=
  (hu.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp
    (by simpa using tendsto_topEdge.ofReal.mul_const z)

/-- Passing bounded subharmonic comparison to the boundary. For the more general
usc convention use the defining property of subharmonic functions of Poisson
comparison on each closed subdisk (we use just those centered at zero). -/
lemma horizon {u : ℂ → ℝ} {b : Circle → ℝ}
    (hb : Bornology.IsBounded (u '' 𝔻))
    (hi : ∀ r ∈ R, Integrable (fun ζ : Circle => u (r * (ζ:ℂ))) m)
    (h : ∀ r ∈ R, ∀ w ∈ 𝔻, u (r * w) ≤ ∫ ζ, kernel w ζ * u (r * (ζ:ℂ)) ∂m)
    (bi : Integrable b m)
    (hb' : ∀ᵐ ζ ∂m, ∀ d, b ζ < d → ∀ᶠ r : ℝ in topEdge, u (r * (ζ:ℂ)) < d)
    (z) (hz : z ∈ 𝔻) :
    u z ≤ ∫ ζ, kernel z ζ * b ζ ∂m := by
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  let w (r : ℝ) := z / r
  have tw : Tendsto w topEdge (𝓝 z) := by
    simpa using! (tendsto_const_nhds (x := z)).div tendsto_topEdge.ofReal (by simp)
  obtain ⟨K, ck, nk, sk⟩ := exists_compact_subset isOpen_ball hz
  obtain ⟨C, cp, hc⟩ := kernel_bound ck sk
  let g (r : ℝ) (ζ : Circle) := max (u (r * (ζ:ℂ))) (b ζ)
  -- Pass majorization with data relaxed to g; these data converge a.e.
  have gi {r} (hr : r ∈ R) : Integrable (g r) m := (hi r hr).sup bi
  have ek := climbs.and (tw.eventually (mem_interior_iff_mem_nhds.mp nk))
  suffices Tendsto (fun r => ∫ ζ, kernel (w r) ζ * g r ζ ∂m)
      topEdge (𝓝 (∫ ζ, kernel z ζ * b ζ ∂m)) by
    refine ge_of_tendsto this ?_
    filter_upwards [ek] with r ⟨hr, hk⟩
    have h0 := h r hr _ (sk hk)
    rw [show (r:ℂ) * w r = z from mul_div_cancel₀ _ (by exact_mod_cast hr.1.ne')] at h0
    exact h0.trans (integral_mono (kernel_int (sk hk) (hi r hr)) (kernel_int (sk hk) (gi hr))
      fun ζ => mul_le_mul_of_nonneg_left (le_max_left ..) (kernel_nonneg (sk hk) ζ))
  refine tendsto_integral_filter_of_dominated_convergence (fun ζ => C * max B ‖b ζ‖)
    (ek.mono fun _ hh => (kernel_int (sk hh.2) (gi hh.1)).1) ?_
    (((integrable_const _).sup bi.norm).const_mul _) ?_
  · filter_upwards [ek] with r ⟨hr, hk⟩
    apply Eventually.of_forall
    intro ζ
    rw [norm_mul, Real.norm_of_nonneg (kernel_nonneg (sk hk) _)]
    refine mul_le_mul (hc _ hk ζ) ?_ (norm_nonneg _) cp
    unfold g
    rcases max_choice (u (r * (ζ:ℂ))) (b ζ) with h|h <;> rw [h]
    · exact le_max_of_le_left (hB _ (mem_image_of_mem _ (rim hr ζ)))
    · exact le_max_right ..
  · filter_upwards [hb'] with ζ hj
    have kc : ContinuousAt (Function.uncurry kernel) (z, ζ) :=
      kernel_cont.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)
    exact (kc.tendsto.comp (tw.prodMk_nhds tendsto_const_nhds)).mul (tendsto_order.2
      ⟨fun _ hd => .of_forall fun _ => hd.trans_le (le_max_right ..),
        fun _ hd => (hj _ hd).mono fun _ hh => max_lt hh hd⟩)

lemma Trace.poisson {u : ℂ → ℝ} {b} (h : Trace u b) (hu : OAI.Analysis.Harmonic.Subharmonic u 𝔻)
    (z) (hz : z ∈ 𝔻) :
    u z ≤ ∫ ζ, kernel z ζ * b ζ ∂m :=
  horizon h.bounded (fun _ hr => ci (on_ring hu.1 hr))
    (fun _ hr _ hz => subharmonic_ring hu hr hz) (h.integrable hu.1)
    (h.radial.mono fun _ hj _ hd => hj (Iio_mem_nhds hd)) z hz

lemma Trace.mean {u : ℂ → ℝ} {b} (h : Trace u b) (hu : OAI.Analysis.Harmonic.Subharmonic u 𝔻) :
    u 0 ≤ ∫ ζ, b ζ ∂m := by simpa using h.poisson hu 0 (mem_ball_self zero_lt_one)

section Fatou

open scoped RealInnerProductSpace

private lemma weak_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (U : Ultrafilter ι) {x : ι → E} {C : ℝ}
    (hb : ∀ᶠ i in U, ‖x i‖ ≤ C) :
    ∃ b : E, ‖b‖ ≤ C ∧ ∀ k : E, Tendsto (fun i => ⟪x i, k⟫) U (𝓝 ⟪b,k⟫) := by
  let dual (i) : WeakDual ℝ E := StrongDual.toWeakDual (toDual ℝ E (x i))
  obtain ⟨l, hl, ht⟩ := (WeakDual.isCompact_closedBall 0 C).ultrafilter_le_nhds'
    (U.map dual) (show ∀ᶠ i in U, toDual ℝ E (x i) ∈ closedBall 0 C from hb.mono
      fun i hi => by simpa using hi)
  refine ⟨(toDual ℝ E).symm (WeakDual.toStrongDual l), ?_, fun k => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp hl
  · rw [toDual_symm_apply]
    exact (WeakDual.eval_continuous k).continuousAt.tendsto.comp
      (show Tendsto dual U (𝓝 l) from ht)

private lemma norm_energy (x : Lp ℝ 2 m) : ‖x‖^2 = ∫ ζ, x ζ ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [sq]

private lemma weak_circle (U : Ultrafilter ℕ) (x : ℕ → Circle → ℝ)
    (hc : ∀ n, Continuous (x n)) {C : ℝ} (hb : ∀ n, (∫ ζ, x n ζ ^ 2 ∂m) ≤ C) :
    ∃ b : Circle → ℝ, Integrable b m ∧ Integrable (fun ζ => b ζ ^ 2) m ∧
      (∫ ζ, b ζ ^ 2 ∂m) ≤ C ∧ ∀ k : Circle → ℝ, Continuous k →
        Tendsto (fun n => ∫ ζ, k ζ * x n ζ ∂m) U (𝓝 (∫ ζ, k ζ * b ζ ∂m)) := by
  have mem {f : Circle → ℝ} (h : Continuous f) : MemLp f 2 m :=
    h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pos : 0 ≤ C := (integral_nonneg (fun _ => sq_nonneg _)).trans (hb 0)
  let y n := (mem (hc n)).toLp (x n)
  have ye (n) : (y n : Circle → ℝ) =ᵐ[m] x n := (mem (hc n)).coeFn_toLp
  have bound n : ‖y n‖ ≤ Real.sqrt C :=
    Real.le_sqrt_of_sq_le ((norm_energy _).trans_le
      ((integral_congr_ae ((ye n).pow_const 2)).trans_le (hb n)))
  obtain ⟨b, bn, bt⟩ := weak_hilbert U (.of_forall bound)
  refine ⟨b, (Lp.memLp b).integrable (by norm_num), (Lp.memLp b).integrable_sq,
    (norm_energy b).symm.trans_le ((Real.le_sqrt (norm_nonneg _) pos).mp bn), ?_⟩
  intro k hk
  have test (a : Lp ℝ 2 m) : ⟪a, (mem hk).toLp k⟫ = ∫ ζ, k ζ * a ζ ∂m := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(mem hk).coeFn_toLp] with ζ e
    simp [e]
  rw [← test]
  refine (bt _).congr (fun n => ?_)
  rw [test]
  exact integral_congr_ae (EventuallyEq.rfl.mul (ye n))

lemma harmonic_ring {u : ℂ → ℝ} (hu : HarmonicOnNhd u 𝔻) (hr : r ∈ R) (hz : z ∈ 𝔻) :
    u (r*z) = ∫ ζ, kernel z ζ * u (r * (ζ:ℂ)) ∂m := by
  apply (subharmonic_ring (OAI.Analysis.Harmonic.Subharmonic.harmonicOnNhd hu) hr hz).antisymm
  simpa [integral_neg] using subharmonic_ring (OAI.Analysis.Harmonic.Subharmonic.harmonicOnNhd hu.neg) hr hz

/-- Weak limit of ring data represents u by harmonic reproduction. -/
lemma fatou_real {u : ℂ → ℝ} (hu : HarmonicOnNhd u 𝔻)
    {C : ℝ} (hb : ∀ r ∈ R, (∫ ζ, u (r * ((ζ:Circle):ℂ)) ^ 2 ∂m) ≤ C) :
    ∃ b : Circle → ℝ, Integrable (fun ζ => b ζ ^ 2) m ∧
      (∫ ζ, b ζ ^ 2 ∂m) ≤ C ∧ ∀ᵐ ζ ∂m, Radial u ζ (b ζ) := by
  obtain ⟨p, hp, hp'⟩ := exists_seq_forall_of_frequently climbs.frequently
  have hc := (OAI.Analysis.Harmonic.Subharmonic.harmonicOnNhd hu).1
  obtain ⟨b, bi, bi', be, bt⟩ := weak_circle (Ultrafilter.of atTop) _
    (fun n => on_ring hc (hp' n)) (fun n => hb _ (hp' n))
  refine ⟨b, bi', be, (ae_lebPoint bi).mono fun _ hj => radial_kernel bi hj ?_⟩
  intro z hz
  exact tendsto_nhds_unique
    (((approach_left hc hz).comp (hp.mono_left (Ultrafilter.of_le _))).congr
      fun n => harmonic_ring hu (hp' n) hz)
    (bt _ (kernel_cont_right hz))

/-- Hardy square bound implies radial limits (with a slack factor in energy). -/
lemma fatou {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u 𝔻)
    {C : ℝ} (hb : ∀ r ∈ R, (∫ ζ, ‖u (r * ((ζ:Circle):ℂ))‖ ^ 2 ∂m) ≤ C) :
    ∃ b : Circle → ℂ, Integrable (fun ζ => ‖b ζ‖ ^ 2) m ∧
      (∫ ζ, ‖b ζ‖ ^ 2 ∂m) ≤ 2*C ∧ ∀ᵐ ζ ∂m, Radial u ζ (b ζ) := by
  have ha := hu.analyticOnNhd isOpen_ball
  have aux (q : ℂ → ℝ) (hq : HarmonicOnNhd (q ∘ u) 𝔻) (le : ∀ x, |q x| ≤ ‖x‖) :=
    fatou_real hq fun r hr => (integral_mono
      (ci ((on_ring (OAI.Analysis.Harmonic.Subharmonic.harmonicOnNhd hq).1 hr).pow _))
      (ci ((on_ring hu.continuousOn hr).norm.pow _))
      (fun ζ => sq_le_sq.mpr ((le _).trans (le_abs_self _)))).trans (hb r hr)
  obtain ⟨a, ai, ae, ar⟩ :=
    aux Complex.re (fun z hz => (ha z hz).harmonicAt_re) Complex.abs_re_le_norm
  obtain ⟨b, bi, be, br⟩ :=
    aux Complex.im (fun z hz => (ha z hz).harmonicAt_im) Complex.abs_im_le_norm
  refine ⟨fun ζ => ⟨a ζ, b ζ⟩, ?_, ?_, ?_⟩
  · simp only [Complex.sq_norm, Complex.normSq_apply, ← sq]
    exact ai.add bi
  · simp only [Complex.sq_norm, Complex.normSq_apply, ← sq, integral_add ai bi, two_mul]
    exact add_le_add ae be
  · filter_upwards [ar, br] with ζ h₁ h₂
    exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto).comp
      ((show Tendsto _ _ _ from h₁).prodMk_nhds h₂)

lemma fatou_bounded {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u 𝔻)
    (hb : Bornology.IsBounded (u '' 𝔻)) :
    ∃ b, Trace u b := by
  obtain ⟨C, h⟩ := hb.exists_norm_le
  obtain ⟨b, -, -, h'⟩ := fatou hu (C := C^2) (by
    intro r hr
    exact (integral_mono (ci ((on_ring hu.continuousOn hr).norm.pow _))
      (integrable_const (C^2)) (fun ζ =>
        pow_le_pow_left₀ (norm_nonneg _) (h _ (mem_image_of_mem _ (rim hr ζ))) _)).trans
          (by simp))
  exact ⟨b, hb, h'⟩

lemma fatou_pi {ι : Type*} [Fintype ι] {u : ℂ → ι → ℂ} (hu : DifferentiableOn ℂ u 𝔻)
    (hb : Bornology.IsBounded (u '' 𝔻)) :
    ∃ b, Trace u b := by
  have bi (i : ι) : Bornology.IsBounded ((fun z => u z i) '' 𝔻) := by
    simpa only [image_image] using (LipschitzWith.eval i).isBounded_image hb
  choose b h using fun i => fatou_bounded (differentiableOn_pi.mp hu i) (bi i)
  refine ⟨fun ζ i => b i ζ, hb, ?_⟩
  exact (ae_all_iff.mpr fun i => (h i).radial).mono fun _ hj => tendsto_pi_nhds.mpr hj

end Fatou

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
