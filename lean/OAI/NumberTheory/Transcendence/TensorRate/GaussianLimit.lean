module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Bounds
import all OAI.NumberTheory.Transcendence.TensorRate.MeanWidth
public import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth

/-
Includes material adapted from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
* OAI/LinearAlgebra/SpectralBooks/GaussianTies.lean (`regular`)
* OAI/LinearAlgebra/SpectralBooks/Width.lean via `MeanWidth` (pole limit)
-/

-- Reuse tendsto_max_sub_mul.

/-!
# Two representations of W, and pole limits

Scaling and projecting the Gaussian gives the angular normalization
on the sphere in any positive dimension. Cf. existing more explicit density /
change-of-variables treatment in `OAI/LinearAlgebra/SpectralBooks/AngularWidth.lean`.

In both representations we give an asymptotic increment formula,
generalizing the existing mean width marginal (`MeanWidth`).
See also the existing pole method and DCT in
`OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Boundary.Geometry` (plane/circle).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Pole

open DiagonalPrice
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Width represented as an integral of the support function. -/
structure Represents (μ : Measure E) (c : ℝ) : Prop where
  int : Integrable (fun g => g) μ
  eqn : ∀ S (h : Finset.Nonempty S), W S = c * ∫ g, support S h g ∂μ

variable [BorelSpace E]

theorem gaussian : Represents (stdGaussian E) (Real.sqrt (2 * Real.pi)) :=
  ⟨IsGaussian.integrable_fun_id, fun _ h => W_eq h⟩

theorem regular {x : E} (hx : x ≠ 0) : ∀ᵐ g ∂stdGaussian E, ⟪x, g⟫ ≠ 0 := by
  let L : StrongDual ℝ E := innerSL ℝ x
  have : NullSingletonClass ((stdGaussian E).map L) := by
    rw [IsGaussian.map_eq_gaussianReal]
    apply nullSingletonClass_gaussianReal
    rw [variance_dual_stdGaussian, ne_eq, Real.toNNReal_eq_zero, not_le]
    simpa only [L, innerSL_apply_norm] using sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hzero := measure_singleton (μ := (stdGaussian E).map L) (0 : ℝ)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hzero
  simp only [ae_iff, not_not]
  exact hzero

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_support (s : Finset E) (h : s.Nonempty) : Continuous (support s h) := by
  unfold support; fun_prop

theorem assemblyStepAngular : Copy.AngularLaw := by
  constructor
  intro E _ _ _ _ _ _
  let c := Real.sqrt (2 * Real.pi)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  let w (g : E) := ENNReal.ofReal (c * ‖g‖)
  have hw : Measurable w := by unfold w; fun_prop
  let p : E → E := NormedSpace.normalize
  have hp : Measurable p := by unfold p NormedSpace.normalize; fun_prop
  let μ := stdGaussian E
  have hn : ∀ᵐ g ∂μ, g ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0:E)
    filter_upwards [regular hx] with g hg using by rintro rfl; simp at hg
  let σ := μ.withDensity w
  have lift {P : E → Prop} (hP : MeasurableSet {g | P g}) (h : ∀ᵐ g ∂μ, P (p g)) :
      ∀ᵐ g ∂σ.map p, P g :=
    (ae_map_iff hp.aemeasurable hP).2 (h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le)
  have : IsFiniteMeasure σ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (IsGaussian.integrable_fun_id.norm.const_mul c).lintegral_lt_top
  refine ⟨σ.map p, inferInstance, ?_, ?_, ?_, ?_⟩
  · apply lift (measurableSet_eq_fun (by fun_prop) measurable_const)
    filter_upwards [hn] with g hg using NormedSpace.norm_normalize hg
  · intro x hx
    apply lift (measurableSet_eq_fun (by fun_prop) measurable_const).compl
    filter_upwards [hn, regular hx] with g hg hn
    simpa [p, NormedSpace.normalize, real_inner_smul_right, hg] using hn
  · intro f
    have mf := f.continuous.measurable
    have hs : σ.map f = σ := by
      ext s ms
      rw [Measure.map_apply mf ms, withDensity_apply _ (mf ms), withDensity_apply _ ms]
      have e := setLIntegral_map (μ := stdGaussian E) ms hw mf
      simpa only [stdGaussian_map, w, f.norm_map] using e.symm
    have square : f ∘ p = p ∘ f := by funext g; simp [p, NormedSpace.normalize]
    rw [Measure.map_map mf hp, square, ← Measure.map_map hp mf, hs]
  · intro s h
    simp_rw [show (fun g => s.sup' h (fun x => ⟪x, g⟫)) = support s h from by
      funext g; simp only [support, real_inner_comm _ g]]
    rw [integral_map hp.aemeasurable (continuous_support ..).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw (.of_forall fun _ => ENNReal.ofReal_lt_top),
      gaussian.eqn s h, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    dsimp only [w, p]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg hc (norm_nonneg g)), mul_assoc,
      ← support_smul_direction _ _ _ (norm_nonneg g), NormedSpace.norm_smul_normalize]

theorem angular {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (a : Copy.Angular E μ) : Represents μ 1 where
  int := by
    have := a.finite
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [a.unit] with _ h using h.le
  eqn s h := by
    rw [one_mul, ← a.width s h]
    congr 1
    funext g
    simp only [support, real_inner_comm _ g]

variable {μ : Measure E} {c : ℝ}

/-! ### Adding a batch of sites at one pole -/

omit [BorelSpace E] in
-- As in MeanWidth.integrable_support.
theorem Represents.int_support (h : Represents μ c) (S : Finset E) (hS : S.Nonempty) :
    Integrable (support S hS) μ := by
  rw [show support S hS = S.sup' hS (fun x u => ⟪u, x⟫) from by
    funext u; rw [Finset.sup'_apply]; rfl]
  exact Finset.sup'_induction hS _ (p := fun f : E → ℝ => Integrable f μ)
    (fun _ hf _ hg => hf.sup hg) fun x _ => h.int.inner_const x

variable {V Q : Finset E} {v : E}

/-- Limiting integrand for adding sites Q at pole v,
by the support formula. -/
def gain (hV : V.Nonempty) (hQ : Q.Nonempty) (p v g : E) : ℝ :=
  if support V hV g = ⟪g, v⟫ then max (⟪g, v⟫ - ⟪g, p⟫ + support Q hQ g) 0 else 0

theorem Represents.int_gain (h : Represents μ c)
    (hV : V.Nonempty) (hQ : Q.Nonempty) (p v : E) :
    Integrable (gain hV hQ p v) μ := by
  have m := measurableSet_eq_fun (continuous_support V hV).measurable
    (show Measurable (fun g => ⟪g, v⟫) from by fun_prop)
  exact ((((h.int.inner_const v).sub (h.int.inner_const p)).add
    (h.int_support Q hQ)).sup (integrable_zero _ _ _)).indicator m

omit [BorelSpace E] in
theorem Represents.limit [DecidableEq E] (h : Represents μ c)
    (hv : v ∈ V) (hQ : Q.Nonempty) (p : E) :
    Tendsto (fun t : ℝ =>
      W (V.image (fun x => p + t • x) ∪ Q.image (fun y => (t + 1) • v + y))
        - W (V.image (fun x => p + t • x))) atTop
      (𝓝 (c * ∫ g, gain ⟨v, hv⟩ hQ p v g ∂μ)) := by
  have ne := show V.Nonempty from ⟨v, hv⟩
  let s g := support V ne g - ⟪g, v⟫
  let b g := ⟪g, v⟫ - ⟪g, p⟫ + support Q hQ g
  have si := (h.int_support V ne).sub (h.int.inner_const v)
  have bi := ((h.int.inner_const v).sub (h.int.inner_const p)).add (h.int_support Q hQ)
  have hs (g) : 0 ≤ s g := sub_nonneg.mpr (Finset.le_sup' (fun x => ⟪g, x⟫) hv)
  have z : Integrable (fun _ => (0:ℝ)) μ := integrable_zero ..
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (fun g => max (b g) 0)
      (F := fun (t : ℝ) g => max (b g - t * s g) 0) ?_ ?_ (bi.sup z) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have l := ne.image (fun x => p + t • x)
    have r := hQ.image (fun y => (t + 1) • v + y)
    rw [h.eqn _ (l.mono Finset.subset_union_left), h.eqn _ l, ← mul_sub,
      ← integral_sub (h.int_support ..) (h.int_support ..)]
    congr 1
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [support, Finset.sup'_union l r, Finset.sup'_image, Function.comp_def,
      inner_add_right, real_inner_smul_right, ← Finset.add_sup', ← Finset.mul₀_sup' ht, b, s]
    rw [max_comm (_ + t * _), ← max_sub_sub_right, sub_self]
    congr 1
    ring
  · exact .of_forall fun t =>
      ((bi.sub (si.const_mul t)).sup z).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine .of_forall fun g => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (mul_nonneg ht (hs g))) le_rfl
  · refine .of_forall fun g => ?_
    simpa only [s, sub_eq_zero, b, gain] using tendsto_max_sub_mul (b g) (hs g)

/-! ### Flux cancellation

This calculation will be used in both directions, to gather and to
distribute the digits. Related: existing `OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Boundary.Geometry`.
-/

/-- Limiting fee. -/
def fee (μ : Measure E) (c : ℝ) (hV : V.Nonempty) (hQ : Q.Nonempty) (p v : E) : ℝ :=
  c * ∫ g, gain hV hQ p v g ∂μ

theorem Represents.flux (h : Represents μ c)
    {U J : Type*} [Fintype U] [Fintype J]
    (hV : V.Nonempty) (pole : U → E)
    (x : J → E) (q : U → J → Finset E) (hq : ∀ u j, (q u j).Nonempty)
    (weight : U → J → ℝ) (a : ℝ) (f : E → ℝ)
    (hs : ∀ᵐ g ∂μ, ∃ u,
      (∀ v, support V hV g = ⟪g, pole v⟫ ↔ v = u) ∧
      (∑ j, weight u j) = a ∧
      (∀ j, ⟪g, x j⟫ - support _ (hq u j) g ≤ support V hV g) ∧
      f g = ∑ j, weight u j * (⟪g, x j⟫ - support _ (hq u j) g)) :
    Integrable f μ ∧
    (∑ u, ∑ j, weight u j * fee μ c hV (hq u j) (x j) (pole u)) =
      a * W V - c * ∫ g, f g ∂μ := by
  let p u j g := weight u j * gain hV (hq u j) (x j) (pole u) g
  have pi u j : Integrable (p u j) μ := (h.int_gain ..).const_mul _
  have ae : ∀ᵐ g ∂μ, a * support V hV g - (∑ u, ∑ j, p u j g) = f g := by
    filter_upwards [hs] with g hg
    obtain ⟨u, uniq, ea, le, ef⟩ := hg
    rw [Finset.sum_eq_single u, ← ea, Finset.sum_mul, ← Finset.sum_sub_distrib, ef]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [p]
      have e := (uniq u).mpr rfl
      rw [gain, ite_eq_left e, ← e, max_eq_left (by linarith only [le j])]
      ring
    · intro v _ hv
      simp [p, gain, uniq, hv]
    · simp
  have si := (h.int_support V hV).const_mul a
  have pj (u) : Integrable (fun g => ∑ j, p u j g) μ :=
    integrable_finsetSum _ (fun j _ => pi u j)
  have pu := integrable_finsetSum Finset.univ (fun u _ => pj u)
  refine ⟨(si.sub pu).congr ae, ?_⟩
  rw [h.eqn V hV, ← integral_congr_ae ae, integral_sub si pu, integral_const_mul,
    mul_left_comm a c, mul_sub, sub_sub_cancel,
    integral_finsetSum _ (fun u _ => pj u), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ (fun j _ => pi u j), Finset.mul_sum]
  simp only [p, fee, integral_const_mul, mul_left_comm c]

/-! ### Zonotope pole family
Same idea as in `OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Boundary.Geometry`.
-/

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (s : Finset E)

/-- Pole tags (all sign vectors). -/
abbrev Tag := s → Bool

def tip (t : Tag s) : E :=
  ∑ i : s, if t i then i.1 else -i.1

def win (g : E) : Tag s := fun i => decide (0 < ⟪g, i.1⟫)

def tips : Finset E := Finset.univ.image (tip s)

omit [InnerProductSpace ℝ E] in
theorem tip_mem (t) : tip s t ∈ tips s := Finset.mem_image_of_mem _ (Finset.mem_univ _)

omit [InnerProductSpace ℝ E] in
theorem tips_ne : (tips s).Nonempty := ⟨_, tip_mem s default⟩

private theorem le_term (t : Tag s) (g : E) (i : s) :
    ⟪g, if t i then i.1 else -i.1⟫ ≤ |⟪g, i.1⟫| := by
  split
  · exact le_abs_self _
  · rw [inner_neg_right]
    exact neg_le_abs _

private theorem eq_total (g : E) :
    ⟪g, tip s (win s g)⟫ = ∑ i : s, |⟪g, i.1⟫| := by
  rw [tip, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_ge 0 ⟪g, i.1⟫ with h|h
  · simp [win, h, abs_of_pos h]
  · simp [win, h.not_gt, abs_of_nonpos h]

theorem support_tips (g : E) :
    support _ (tips_ne s) g = ∑ i : s, |⟪g, i.1⟫| := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x hx => ?_
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    rw [tip, inner_sum]
    exact Finset.sum_le_sum fun i _ => le_term s t g i
  · rw [← eq_total]
    exact Finset.le_sup' (fun x => ⟪g, x⟫) (tip_mem ..)

theorem abs_le_tips {x : E} (hx : x ≠ 0 → x ∈ s) (g : E) :
    |⟪g, x⟫| ≤ support _ (tips_ne s) g := by
  rw [support_tips]
  by_cases h : x = 0
  · simp only [h, inner_zero_right, abs_zero]
    positivity
  · exact Finset.single_le_sum (f := fun i : s => |⟪g, i.1⟫|)
      (by intros; positivity) (Finset.mem_univ ⟨x, hx h⟩)

theorem uniq_tips (g : E) (hg : ∀ i ∈ s, ⟪g, i⟫ ≠ 0) (t) :
    support _ (tips_ne s) g = ⟪g, tip s t⟫ ↔ t = win s g := by
  rw [support_tips]
  refine ⟨?_, by rintro rfl; rw [eq_total]⟩
  rw [tip, inner_sum]
  intro e
  funext i
  have k := (Finset.sum_eq_sum_iff_of_le (fun j _ => le_term s t g j)).mp e.symm i (Finset.mem_univ _)
  simp only [win]
  rcases (hg i i.2).lt_or_gt with h|h
  · rw [decide_eq_false h.not_gt]
    by_contra! ht
    rw [ite_eq_left (by simpa using ht), abs_of_neg h] at k
    linarith only [h, k]
  · rw [decide_eq_true h]
    by_contra ht
    rw [ite_eq_right ht, inner_neg_right, abs_of_pos h] at k
    linarith only [h, k]

end

end OAI.NumberTheory.Transcendence.TensorRate.Pole
