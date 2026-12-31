module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import OAI.NumberTheory.Langlands.Tensor.Support
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Approximating with triangle support functions

Support functions on the sphere. `approx_triangle`: triangle support
functions span a dense subspace.
-/

noncomputable section

section

/-! ## Support functions on the sphere -/

public section

open scoped RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.Tensor.Width

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[expose] def supC (s : Finset E) : C(Sphere E, ℝ) where
  toFun u := suppFun s u
  continuous_toFun := (continuous_suppFun _).comp continuous_subtype_val

variable {s t : Finset E}

lemma sup_le_iff : supC s ≤ supC t ↔ ∀ u, suppFun s u ≤ suppFun t u := by
  constructor
  · intro h u
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    let x := ‖u‖⁻¹ • u
    have hx : x ∈ Sphere E := by simp [Sphere, x, norm_smul, hu]
    rw [← smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u,
      suppFun_smul s (norm_nonneg _), suppFun_smul t (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h ⟨x,hx⟩) (norm_nonneg _)
  · intro h u; exact h _

lemma supC_add [DecidableEq E] (hs : s.Nonempty) (ht : t.Nonempty) :
    supC (s + t) = supC s + supC t :=
  ContinuousMap.ext fun _ => suppFun_add hs ht _

lemma supC_smul [DecidableEq E] (s : Finset E) {r : ℝ} (hr : 0 ≤ r) :
    supC (s.image (r • ·)) = r • supC s :=
  ContinuousMap.ext fun _ => suppFun_image_smul s hr _

variable [FiniteDimensional ℝ E]

lemma sphere_cover :
    ∃ s : Finset E, ∀ u : Sphere E, ∃ x ∈ s, 1 < ⟪(u : E), x⟫ := by
  let U (x : E) := {u : E | 1 < ⟪u,x⟫}
  have hu (x : E) : IsOpen (U x) := isOpen_lt continuous_const (by fun_prop)
  have all : Sphere E ⊆ ⋃ x, U x := by
    intro u hu
    have h : ‖u‖ = 1 := by simpa [Sphere] using hu
    refine Set.mem_iUnion.mpr ⟨u+u, ?_⟩
    show 1 < ⟪u,u+u⟫
    rw [inner_add_right, real_inner_self_eq_norm_sq, h]
    norm_num
  obtain ⟨s,hs⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover U hu all
  exact ⟨s, fun u => by simpa [U] using hs u.2⟩

lemma exists_ball : ∃ s : Finset E, s.Nonempty ∧ 1 ≤ supC s := by
  classical
  obtain ⟨s,h⟩ := sphere_cover (E := E)
  refine ⟨insert 0 s, Finset.insert_nonempty .., fun u => ?_⟩
  obtain ⟨x,hx,hux⟩ := h u
  exact hux.le.trans (le_suppFun (Finset.mem_insert_of_mem hx) _)

end OAI.NumberTheory.Langlands.Tensor.Width

end
end

section

/-!
## Uniform density by determining positive measures

A Hahn–Banach and Riesz–Markov tool. Separate a cone in a product
space to directly get positive functionals.
-/

open MeasureTheory
open scoped CompactlySupported

namespace OAI.NumberTheory.Langlands.Tensor.Width

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem represent (L : C(X, ℝ) →ₗ[ℝ] ℝ) (h : ∀ f, 0 ≤ f → 0 ≤ L f) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f, (∫ x, f x ∂μ) = L f := by
  let i : C_c(X, ℝ) →ₗ[ℝ] C(X, ℝ) := ⟨⟨(↑), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let L' := PositiveLinearMap.mk₀ (L.comp i) (fun f hf => h (i f) hf)
  refine ⟨RealRMK.rieszMeasure L', inferInstance, fun f => ?_⟩
  exact RealRMK.integral_rieszMeasure L' ⟨f, HasCompactSupport.of_compactSpace _⟩

theorem approx_dense (S : Submodule ℝ C(X, ℝ))
    (h : ∀ μ ν : Measure X, [IsFiniteMeasure μ] → [IsFiniteMeasure ν] →
      (∀ f ∈ S, (∫ x, f x ∂μ) = ∫ x, f x ∂ν) →
      (∀ f : C(X, ℝ), (∫ x, f x ∂μ) = ∫ x, f x ∂ν))
    (f : C(X, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ g ∈ S, ∀ x, |f x - g x| ≤ ε := by
  let K := {p : C(X, ℝ) × C(X, ℝ) | ∃ g ∈ S, (g, -g) ≤ p}
  suffices hn : ¬Disjoint (Metric.ball (f,-f) ε) K by
    obtain ⟨⟨u,v⟩, h0, g, hg, h1, h2⟩ := Set.not_disjoint_iff.mp hn
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at h0
    refine ⟨g, hg, fun x => ?_⟩
    have a : dist (u x) (f x) ≤ ε := (ContinuousMap.dist_apply_le_dist x).trans h0.1.le
    have b : dist (v x) ((-f) x) ≤ ε := (ContinuousMap.dist_apply_le_dist x).trans h0.2.le
    rw [ContinuousMap.neg_apply] at b
    rw [Real.dist_eq, abs_le] at a b
    have c : g x ≤ u x := h1 x
    have d : -g x ≤ v x := h2 x
    rw [abs_le]; constructor <;> linarith only [a,b,c,d]
  have pos {p} (hp : 0 ≤ p) : p ∈ K := ⟨0, S.zero_mem, by rw [neg_zero]; exact hp⟩
  have add : ∀ p ∈ K, ∀ q ∈ K, p + q ∈ K := by
    rintro _ ⟨g,hg,hp⟩ _ ⟨g', hg', hq⟩
    refine ⟨_, S.add_mem hg hg', ?_⟩
    rw [neg_add]
    exact ⟨fun x => add_le_add (hp.1 x) (hq.1 x), fun x => add_le_add (hp.2 x) (hq.2 x)⟩
  have scale : ∀ p ∈ K, ∀ {r : ℝ}, 0 ≤ r → r • p ∈ K := by
    rintro _ ⟨g,hg,hp⟩ r hr
    refine ⟨_, S.smul_mem r hg, ?_⟩
    rw [← smul_neg]
    exact ⟨fun x => mul_le_mul_of_nonneg_left (hp.1 x) hr,
      fun x => mul_le_mul_of_nonneg_left (hp.2 x) hr⟩
  have cv : Convex ℝ K := fun _ hp _ hq _ _ ha hb _ =>
    add _ (scale _ hp ha) _ (scale _ hq hb)
  intro hd
  obtain ⟨L,r,lo,hi⟩ := geometric_hahn_banach_open
    (convex_ball _ _) Metric.isOpen_ball cv hd
  have hr : r ≤ 0 := by simpa using hi 0 (pos le_rfl)
  have hL (p) (hp : p ∈ K) : 0 ≤ L p := by
    by_contra! hn
    obtain ⟨n,hn'⟩ := exists_nat_gt (r / L p)
    have b := hi _ (scale p hp (Nat.cast_nonneg (α := ℝ) n))
    rw [map_smul, smul_eq_mul] at b
    exact not_lt_of_ge b ((div_lt_iff_of_neg hn).mp hn')
  obtain ⟨μ, mμ, Lμ⟩ := represent (L.toLinearMap.comp (LinearMap.inl _ _ _))
    (fun g hg => hL (g,0) (pos ⟨hg, le_rfl⟩))
  obtain ⟨ν, mν, Lν⟩ := represent (L.toLinearMap.comp (LinearMap.inr _ _ _))
    (fun g hg => hL (0,g) (pos ⟨le_rfl, hg⟩))
  have eq (g) : ((∫ x, g x ∂μ) = ∫ x, g x ∂ν) ↔ L (g,-g) = 0 := by
    rw [Lμ,Lν]
    change L (g,0) = L (0,g) ↔ _
    rw [← sub_eq_zero, ← map_sub]
    simp
  have heq := h μ ν (fun g hg => (eq g).mpr (by
    refine le_antisymm ?_ (hL _ ⟨g,hg,le_rfl⟩)
    rw [← neg_nonneg, ← map_neg]
    exact hL _ ⟨-g, S.neg_mem hg, le_rfl⟩)) f
  exact (lt_of_lt_of_le (lo _ (Metric.mem_ball_self he)) hr).ne ((eq f).mp heq)

end OAI.NumberTheory.Langlands.Tensor.Width

end

section

/-!
## Density of triangle support functions

For the width result cited in Paper I. See Schneider's triangle theorem;
compare OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*
(Nov 24 2026), Lemma on approximation by triangle support functions.

As there, use Hahn–Banach and Riesz–Markov, and test against triangle
support functions in a difference quotient limit. Simplification:
these tests determine half-space masses with a positive-part weight.
These in turn determine 1-D marginals in an affine chart, which suffice
by uniqueness of characteristic functions.
-/

open scoped RealInnerProductSpace NNReal ENNReal Topology
open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.Tensor.Width

open MeasureTheory.Langlands

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def wt (e : E) (u : Sphere E) : ℝ≥0 := ⟪(u:E),e⟫.toNNReal
private def proj (e : E) (u : Sphere E) : E := ⟪(u:E),e⟫⁻¹ • (u:E)

private lemma cw (e : E) : Continuous (wt e) := by unfold wt; fun_prop

private lemma cw' (e : E) : Continuous fun u => (wt e u : ℝ) := by unfold wt; fun_prop

variable [FiniteDimensional ℝ E]

section Measures

variable [MeasurableSpace E] [BorelSpace E]

private lemma mp (e : E) : Measurable (proj e) := by unfold proj; fun_prop

private def chart (e : E) (μ : Measure (Sphere E)) : Measure E :=
  mapOrZero (proj e) (μ.withDensity (fun u => wt e u))

variable {μ ν : Measure (Sphere E)}

private lemma int [IsFiniteMeasure μ] {f : Sphere E → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private instance (e : E) [IsFiniteMeasure μ] : IsFiniteMeasure (chart e μ) := by
  have h := (int (μ := μ) (cw' e)).2
  have : IsFiniteMeasure (μ.withDensity fun u => wt e u) :=
    isFiniteMeasure_withDensity (by simpa [HasFiniteIntegral] using h.ne)
  unfold chart
  infer_instance

private lemma chart_int {f : E → ℝ} (e : E) (hf : Measurable f) :
    (∫ x, f x ∂(chart e μ)) = ∫ u, (wt e u : ℝ) * f (proj e u) ∂μ := by
  rw [chart, mapOrZero_eq_map (mp e).aemeasurable, integral_map (mp e).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (cw e).measurable]
  rfl

private lemma pull (e : E) (he : chart e μ = chart e ν)
    {f : Sphere E → ℝ} (hf : Measurable f) :
    (∫ u, (wt e u : ℝ) * f u ∂μ) = ∫ u, (wt e u : ℝ) * f u ∂ν := by
  have hsp : MeasurableSet (Sphere E) := Metric.isClosed_sphere.measurableSet
  obtain ⟨g,hg,heq⟩ := (MeasurableEmbedding.subtype_coe hsp).exists_measurable_extend hf
    (fun _ => inferInstance)
  have hg' : Measurable fun x => g (‖x‖⁻¹ • x) := by fun_prop
  have lift (u : Sphere E) :
      (wt e u : ℝ) * f u = wt e u * g (‖proj e u‖⁻¹ • proj e u) := by
    rcases le_or_gt ⟪(u:E),e⟫ 0 with h|h
    · simp [wt, Real.toNNReal_of_nonpos h]
    have hu : ‖(u:E)‖ = 1 := by simp [Sphere]
    rw [proj, norm_smul, hu, mul_one, norm_inv, inv_inv, Real.norm_eq_abs, abs_of_pos h,
      smul_inv_smul₀ h.ne', ← heq]
    rfl
  simp_rw [lift]
  rw [← chart_int e hg', ← chart_int e hg', he]

private lemma from_chart [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ e, chart e μ = chart e ν)
    (f : C(Sphere E, ℝ)) :
    (∫ u, f u ∂μ) = ∫ u, f u ∂ν := by
  obtain ⟨s,hs⟩ := sphere_cover (E := E)
  let d (u : Sphere E) := ∑ e ∈ s, (wt e u : ℝ)
  have hd (u) : 0 < d u := by
    obtain ⟨e,he,hue⟩ := hs u
    refine Finset.sum_pos' (fun _ _ => NNReal.coe_nonneg _) ⟨e,he,?_⟩
    exact NNReal.coe_pos.mpr (Real.toNNReal_pos.mpr (zero_lt_one.trans hue))
  let g (u) := f u / d u
  have hg : Continuous g := f.continuous.div
    (continuous_finsetSum _ (fun e _ => (cw' e)))
    (fun u => (hd u).ne')
  have eq : (f : Sphere E → ℝ) = fun u => ∑ e ∈ s, (wt e u : ℝ) * g u := by
    ext u
    rw [← Finset.sum_mul]
    exact (mul_div_cancel₀ _ (hd u).ne').symm
  rw [eq, integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun e _ => pull e (he _) hg.measurable
  all_goals exact fun e _ => int ((cw' e).mul hg)

variable [DecidableEq E]

private def diff (e z : E) : C(Sphere E, ℝ) :=
  supC {e,0,z} - supC {0,z}

section Limits
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma diff_eq (e z : E) (u : Sphere E) :
    diff e z u =
      max ⟪(u:E),e⟫ (max 0 ⟪(u:E),z⟫) - max 0 ⟪(u:E),z⟫ := by
  change suppFun {_,_,_} _ - suppFun {_,_} _ = _
  rw [suppFun_insert (Finset.insert_nonempty ..), suppFun_pair, inner_zero_right]

private lemma diff_bd (e z : E) (u : Sphere E) :
    ‖diff e z u‖ ≤ (wt e u : ℝ) := by
  rw [diff_eq, Real.norm_eq_abs, wt, Real.coe_toNNReal']
  grind

private lemma diff_lim (e v : E) (r : ℝ) (u : Sphere E) :
    ∀ᶠ n : ℕ in atTop,
      diff e ((n:ℝ) • (v - r • e)) u =
        (wt e u : ℝ) * (Set.Iic r).indicator 1 ⟪proj e u, v⟫ := by
  rcases le_or_gt ⟪(u:E),e⟫ 0 with hu|hu
  · filter_upwards with n
    rw [diff_eq, max_eq_right (hu.trans (le_max_left _ _)), sub_self, wt,
      Real.toNNReal_of_nonpos hu, NNReal.coe_zero, zero_mul]
  let b := ⟪(u:E),v - r • e⟫
  have h : ⟪proj e u, v⟫ ∈ Set.Iic r ↔ b ≤ 0 := by
    unfold b proj
    rw [Set.mem_Iic, real_inner_smul_left, inv_mul_le_iff₀ hu, mul_comm, inner_sub_right,
      real_inner_smul_right, sub_nonpos]
  rcases le_or_gt b 0 with hb|hb
  · filter_upwards with n
    have h0 : (n : ℝ) * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hb
    rw [diff_eq, real_inner_smul_right, max_eq_left h0, max_eq_left hu.le, sub_zero,
      Set.indicator_of_mem (h.mpr hb), Pi.one_apply, mul_one, wt, Real.coe_toNNReal _ hu.le]
  · have h1 := tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_mul_const hb
    filter_upwards [h1.eventually (eventually_ge_atTop ⟪(u:E),e⟫)] with n hn
    have h0 : ⟪(u:E),e⟫ ≤ max 0 ((n : ℝ) * b) := le_max_of_le_right hn
    rw [diff_eq, real_inner_smul_right, max_eq_right h0, sub_self,
      Set.indicator_of_notMem (h.not.mpr (not_le_of_gt hb)), mul_zero]

end Limits

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma cdf (e v : E) (r : ℝ) :
    Tendsto (fun n : ℕ => ∫ u, diff e ((n:ℝ) • (v - r • e)) u ∂μ) atTop
      (𝓝 (((chart e μ).map (fun x => ⟪x,v⟫)).real (Set.Iic r))) := by
  have hm : Measurable ((Set.Iic r).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have hm' : Measurable fun x => (Set.Iic r).indicator (1 : ℝ → ℝ) ⟪x,v⟫ :=
    hm.comp (by fun_prop)
  rw [← integral_indicator_one measurableSet_Iic, integral_map (by fun_prop)
    hm.aestronglyMeasurable, chart_int e hm']
  apply tendsto_integral_of_dominated_convergence (fun u => (wt e u : ℝ))
  · exact fun n => (diff e _).continuous.aestronglyMeasurable
  · exact int (cw' e)
  · exact fun _ => Eventually.of_forall (diff_bd e _)
  · exact Eventually.of_forall fun u =>
      tendsto_const_nhds.congr' ((diff_lim e v r u).mono fun _ h => h.symm)

private lemma trichart
    (h : ∀ e z : E, (∫ u, diff e z u ∂μ) = ∫ u, diff e z u ∂ν)
    (e : E) : chart e μ = chart e ν := by
  apply Measure.ext_of_charFun
  funext v
  have marg : (chart e μ).map (fun x => ⟪x,v⟫) = (chart e ν).map (fun x => ⟪x,v⟫) := by
    apply Measure.ext_of_Iic
    intro r
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    refine tendsto_nhds_unique (cdf (μ := μ) e v r) ?_
    simp_rw [h]
    exact cdf e v r
  have char (σ : Measure E) : charFun σ v =
      ∫ t : ℝ, Complex.exp (t * Complex.I) ∂(σ.map (fun x => ⟪x,v⟫)) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  rw [char, char, marg]

end Measures

/-- Triangle support functions (including degenerate triangles) span a
uniformly dense subspace of continuous functions on the unit sphere. -/
public theorem approx_triangle [DecidableEq E] (S : Submodule ℝ C(Sphere E, ℝ))
    (h : ∀ x y z : E, supC {x,y,z} ∈ S)
    (f : C(Sphere E, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ g ∈ S, ∀ u, |f u - g u| ≤ ε := by
  borelize E
  refine approx_dense S ?_ f he
  intro μ ν _ _ hS
  apply from_chart
  apply trichart
  exact fun e z => hS _ (S.sub_mem (h ..) (by simpa using h 0 0 z))

end OAI.NumberTheory.Langlands.Tensor.Width

end
